module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando Argentieri, "Diophantine sets in
   general are Cantor sets", arXiv:2012.13998, https://arxiv.org/abs/2012.13998. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.IrrationalityType
public import PaperLib.NumberTheory.DiophantineApproximation.MinimalTypeIndex
public import Papers.arxiv_2012_13998.Defs

import Mathlib.Analysis.PSeries

/-!
# Section 2.2 Remarks, Exponent Bridges, and Symmetry

Formalizes Remarks (b), (c), (g), (h), (i), (j), (k), (m), (n), and (o) of Section 2.2 of
Argentieri (`arXiv:2012.13998`), together with bridges to `TauCeti` / `PaperLib` Diophantine
exponents, the $1 - \alpha$ convergent shift (`den_convergent_one_sub_eq` and
`num_convergent_one_sub_eq`) of Section 3, and positive-measure non-vacuity of
$D_{\gamma, \tau}$ for small $\gamma > 0$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology GenContFract
open GenContFract (of)
open scoped ENNReal

namespace Papers.arxiv_2012_13998

/-! ### Shared floor / fractional-part / continued-fraction helpers -/
private lemma floor_eq_zero_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : ⌊x⌋ = 0 :=
  Int.floor_eq_iff.mpr ⟨by norm_num; exact hx.1.le, by norm_num; exact hx.2⟩
private lemma round_of_mem_Ioo_half_one {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) : round x = 1 :=
  round_eq x ▸ Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hx.1], by norm_num; linarith [hx.2]⟩
private lemma distInt_of_mem_Ioo_half_one {x : ℝ} (hx : x ∈ Ioo (1 / 2 : ℝ) 1) :
    Real.distInt x = 1 - x := by
  rw [Real.distInt_def, round_of_mem_Ioo_half_one hx, Int.cast_one,
    abs_of_nonpos (by linarith [hx.2])]; ring
private lemma fract_eq_self_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : Int.fract x = x := by
  rw [Int.fract, floor_eq_zero_of_mem_Ioo hx, Int.cast_zero, sub_zero]
private lemma stream_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    IntFractPair.stream x 1 = some (IntFractPair.of x⁻¹) := by
  have hfr0 : (IntFractPair.of x).fr = x := fract_eq_self_of_mem_Ioo hx
  simpa [hfr0] using IntFractPair.stream_succ_of_some
    (rfl : IntFractPair.stream x 0 = some (IntFractPair.of x)) (by rw [hfr0]; exact hx.1.ne')
private lemma partialQuotient_succ_of_stream {x : ℝ} (hx : Irrational x) (k : ℕ)
    {ifp : IntFractPair ℝ} (hs : IntFractPair.stream x (k + 1) = some ifp) :
    partialQuotient x (k + 1) = ifp.b := by
  obtain ⟨ifp', hs', _, _, hpq, _, _⟩ := exists_stream_completeQuotient hx (k + 1)
  rw [hpq, Option.some.inj (hs'.symm.trans hs)]
private lemma completeQuotient_succ_of_stream {x : ℝ} (hx : Irrational x) (k : ℕ)
    {ifp : IntFractPair ℝ} (hs : IntFractPair.stream x k = some ifp) :
    completeQuotient x (k + 1) = ifp.fr⁻¹ := by
  obtain ⟨ifp', hs', _, _, _, hcq, _⟩ := exists_stream_completeQuotient hx k
  rw [hcq, Option.some.inj (hs'.symm.trans hs)]
private lemma partialQuotient_one_of_mem_Ioo {x : ℝ} (hx : Irrational x)
    (hxIoo : x ∈ Ioo (0 : ℝ) 1) : partialQuotient x 1 = ⌊x⁻¹⌋ :=
  partialQuotient_succ_of_stream hx 0 (stream_one_of_mem_Ioo hxIoo)
private lemma den_convergent_one_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ((x.convergent 1).den : ℝ) = (⌊x⁻¹⌋ : ℝ) := by
  have hfr : Int.fract x = x := fract_eq_self_of_mem_Ioo hx
  rw [Real.den_convergent, first_den_eq (of_s_head (by rw [hfr]; exact hx.1.ne')), hfr]
private lemma num_convergent_one_of_mem_Ioo {x : ℝ} (hirr : Irrational x)
    (hx : x ∈ Ioo (0 : ℝ) 1) : (x.convergent 1).num = 1 := by
  have hdet := Real.num_convergent_mul_den_sub (hirr.not_of_terminatedAt 0)
  simp only [zero_add, Real.convergent_zero, floor_eq_zero_of_mem_Ioo hx, Rat.num_intCast,
    Rat.den_intCast, Nat.cast_one, zero_mul, one_mul, zero_sub] at hdet; omega
private lemma convergent_den_pos (x : ℝ) (k : ℕ) : (0 : ℝ) < (x.convergent k).den :=
  Nat.cast_pos.mpr (x.convergent k).pos
private lemma one_le_convergent_den (x : ℝ) (k : ℕ) : (1 : ℝ) ≤ (x.convergent k).den :=
  Nat.one_le_cast.mpr (x.convergent k).pos
private lemma neg_one_pow_eq_one_of_mod_two_eq_zero {n : ℕ} (hn : n % 2 = 0) :
    (-1 : ℝ) ^ n = 1 := by rw [← Nat.div_add_mod n 2, hn, add_zero, pow_mul]; norm_num
private lemma neg_one_pow_eq_neg_one_of_mod_two_eq_one {n : ℕ} (hn : n % 2 = 1) :
    (-1 : ℝ) ^ n = -1 := by rw [← Nat.div_add_mod n 2, hn, pow_add, pow_mul]; norm_num
private lemma distInt_natCast_mul_pos_of_irrational {α : ℝ} (hα : Irrational α) {q : ℕ}
    (hq : 1 ≤ q) : 0 < Real.distInt ((q : ℝ) * α) :=
  (Real.distInt_nonneg _).lt_of_ne' fun h0 ↦
    let ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
    (hα.natCast_mul (by omega : q ≠ 0)).ne_int m hm
private lemma gammaConv_pos_of_irrational {α : ℝ} (hα : Irrational α) (τ : ℝ) (k : ℕ) :
    0 < gammaConv α τ k :=
  gammaConv_def α τ k ▸ mul_pos (Real.rpow_pos_of_pos (convergent_den_pos α k) _)
    (distInt_natCast_mul_pos_of_irrational hα (α.convergent k).pos)
private lemma exists_attain_nat_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ∃ n₀ : ℕ, f n₀ = ⨅ n : ℕ, f n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf.eventually_ge_atTop (f 0 + 1))
  let S : Finset ℝ := (Finset.range (N + 1)).image f
  have hS_ne : S.Nonempty := ⟨f 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  obtain ⟨n₀, _, hmin_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
  refine ⟨n₀, le_antisymm ?_ (ciInf_le ?_ n₀)⟩
  · rw [hmin_eq]; refine le_ciInf fun n ↦ ?_; by_cases hnN : n ≤ N
    · exact Finset.min'_le S _ (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩)
    · have hm0 := Finset.min'_le S _
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩); linarith [hN n (by omega)]
  · obtain ⟨M, hM⟩ := eventually_atTop.mp (hf.eventually_ge_atTop 0)
    let T : Finset ℝ := insert 0 ((Finset.range (M + 1)).image f)
    refine ⟨T.min' (Finset.insert_nonempty _ _), ?_⟩; rintro _ ⟨n, rfl⟩; by_cases hnM : n ≤ M
    · exact Finset.min'_le T _ (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩))
    · exact (Finset.min'_le T 0 (Finset.mem_insert_self _ _)).trans (hM n (by omega))

/-! ### Remarks (b) and (c): upper bounds on $\gamma(\alpha, \tau)$ -/
/-- **Remark (b)**: for $\alpha \in [0, 1]$ and $\tau \in \mathbb{R}$,
$\gamma(\alpha, \tau) \le \min\{\alpha, 1 - \alpha\}$. -/
theorem gammaVal_le_min_self_one_sub {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    gammaVal α τ ≤ min α (1 - α) := by
  refine ((by simpa using gammaVal_le α τ le_rfl : gammaVal α τ ≤ Real.distInt α)).trans
    (le_min ?_ ?_)
  · simpa [abs_of_nonneg hα.1] using Real.distInt_le_abs_sub_int α 0
  · have h := Real.distInt_le_abs_sub_int α 1
    rw [Int.cast_one, abs_of_nonpos (sub_nonpos.mpr hα.2)] at h; linarith
/-- **Remark (c)**: for $\tau \ge 1$ and $\alpha \in D_\tau$,
$\gamma(\alpha, \tau) \in (0, 1/2)$. -/
theorem gammaVal_mem_Ioo_of_mem_diophantineSetTau {τ α : ℝ} (_hτ : 1 ≤ τ)
    (hα : α ∈ diophantineSetTau τ) : gammaVal α τ ∈ Ioo (0 : ℝ) (1 / 2) := by
  obtain ⟨hIoo, hpos⟩ := mem_diophantineSetTau_iff_gammaVal_pos.mp hα
  refine ⟨hpos, (gammaVal_le_min_self_one_sub (Ioo_subset_Icc_self hIoo) τ).trans_lt ?_⟩
  have hne : α ≠ (1 / 2 : ℝ) := fun h ↦
    (irrational_of_mem_diophantineSetTau hα).ne_rat (1 / 2) (by push_cast; exact h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact min_lt_of_left_lt hlt
  · exact min_lt_of_right_lt (by linarith)
/-! ### Remarks (g) and (h): critical exponent dichotomy and exact-exponent set -/
/-- **Remark (g)** (subcritical): if $\alpha \in D$ and $1 \le \tau < \tau(\alpha)$, then
$\gamma(\alpha, \tau) = 0$. -/
theorem gammaVal_eq_zero_of_lt_tauVal {α τ : ℝ} (_hα : α ∈ diophantineNumbers) (hτ1 : 1 ≤ τ)
    (hlt : τ < tauVal α) : gammaVal α τ = 0 :=
  le_antisymm (by by_contra! hpos; exact hlt.not_ge (tauVal_le_of_gammaVal_pos hτ1 hpos))
    (gammaVal_nonneg α τ)
/-- **Remark (g)** (supercritical): if $\alpha \in D$ and $\tau(\alpha) < \tau$, then
$\gamma(\alpha, \tau) > 0$. -/
theorem gammaVal_pos_of_tauVal_lt {α τ : ℝ} (hα : α ∈ diophantineNumbers)
    (hlt : tauVal α < τ) : 0 < gammaVal α τ := by
  obtain ⟨τ₀, hτ₀1, hmem₀⟩ := mem_diophantineNumbers.mp hα; rw [tauVal_def] at hlt
  obtain ⟨t, ht, ht_lt⟩ := exists_lt_of_csInf_lt
    ⟨τ₀, Set.mem_ofPred_eq.mpr ⟨hτ₀1, (mem_diophantineSetTau_iff_gammaVal_pos.mp hmem₀).2⟩⟩ hlt
  exact ht.2.trans_le (gammaVal_mono α ht_lt.le)
/-- For $\alpha \in D$ and $\tau(\alpha) < \tau$, $\gamma_n(\alpha, \tau) \to +\infty$. -/
theorem tendsto_gammaConv_atTop_of_tauVal_lt {α τ : ℝ} (hα : α ∈ diophantineNumbers)
    (hlt : tauVal α < τ) : Tendsto (gammaConv α τ) atTop atTop := by
  have hirr : Irrational α := irrational_of_mem_diophantineNumbers hα
  let τ₀ : ℝ := (tauVal α + τ) / 2
  have hc_pos : 0 < gammaVal α τ₀ := gammaVal_pos_of_tauVal_lt hα (by dsimp [τ₀]; linarith)
  have hdiff : 0 < τ - τ₀ := (by dsimp [τ₀]; linarith)
  refine tendsto_atTop_mono (fun n ↦ ?_) (Tendsto.const_mul_atTop hc_pos
    (((tendsto_rpow_atTop hdiff).comp tendsto_natCast_atTop_atTop).comp
      (Real.tendsto_den_convergent hirr)))
  have hqn_pos := convergent_den_pos α n
  have hsplit : ((α.convergent n).den : ℝ) ^ τ =
      ((α.convergent n).den : ℝ) ^ (τ - τ₀) * ((α.convergent n).den : ℝ) ^ τ₀ :=
    (by rw [← Real.rpow_add hqn_pos, sub_add_cancel])
  calc gammaVal α τ₀ * ((α.convergent n).den : ℝ) ^ (τ - τ₀)
      ≤ gammaConv α τ₀ n * ((α.convergent n).den : ℝ) ^ (τ - τ₀) :=
        mul_le_mul_of_nonneg_right (gammaVal_le α τ₀ (α.convergent n).pos)
          (Real.rpow_nonneg hqn_pos.le _)
    _ = gammaConv α τ n := by rw [gammaConv_def, gammaConv_def, hsplit]; ring
/-- **Remark (g)** (infimum attainment): if $\alpha \in D$ and $\tau(\alpha) < \tau$, then
$\gamma(\alpha, \tau) = \gamma_n(\alpha, \tau)$ for some $n \in \mathbb{N}_0$. -/
theorem exists_gammaConv_eq_gammaVal_of_tauVal_lt {α τ : ℝ} (hα : α ∈ diophantineNumbers)
    (hlt : tauVal α < τ) : ∃ n : ℕ, gammaConv α τ n = gammaVal α τ := by
  obtain ⟨n₀, hn₀⟩ :=
    exists_attain_nat_of_tendsto_atTop (tendsto_gammaConv_atTop_of_tauVal_lt hα hlt)
  exact ⟨n₀, hn₀.trans (gammaVal_eq_iInf_gammaConv
    (irrational_of_mem_diophantineNumbers hα) (by linarith [one_le_tauVal hα])).symm⟩
/-- **Remark (h)**: for $\tau \ge 1$,
$\alpha \in \mathcal{D}_\tau \iff \alpha \in (0, 1) \land \tau(\alpha) = \tau \land
\gamma(\alpha, \tau) > 0$. -/
theorem mem_exactDiophantineSet_iff_tauVal_eq_and_gammaVal_pos {τ α : ℝ} (_hτ : 1 ≤ τ) :
    α ∈ exactDiophantineSet τ ↔ α ∈ Ioo (0 : ℝ) 1 ∧ tauVal α = τ ∧ 0 < gammaVal α τ := by
  rw [mem_exactDiophantineSet, mem_diophantineSetTau_iff_gammaVal_pos]; tauto
/-! ### Remark (i) and Erratum 1: first-type isolated points and golden-ratio witness -/
private lemma sign_convergent_err_of_mem_Ioo {α : ℝ} (hα : Irrational α)
    (_hIoo : α ∈ Ioo (0 : ℝ) 1) (n : ℕ) :
    (-1 : ℝ) ^ n * (((α.convergent n).den : ℝ) * α - (α.convergent n).num) =
      |((α.convergent n).den : ℝ) * α - (α.convergent n).num| ∧
      0 < |((α.convergent n).den : ℝ) * α - (α.convergent n).num| := by
  obtain ⟨ifp, hs, hfr_pos, _, _, _, _⟩ := exists_stream_completeQuotient hα n
  have hsub := sub_convs_eq hs; simp only [hfr_pos.ne', ↓reduceIte] at hsub
  have hden_pos := convergent_den_pos α n
  have hB : ((of α).contsAux (n + 1)).b = ((α.convergent n).den : ℝ) :=
    (by rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, Real.den_convergent])
  have hpB : 0 ≤ ((of α).contsAux n).b := zero_le_of_contsAux_b
  have hlin : ((α.convergent n).den : ℝ) * α - (α.convergent n).num =
      ((α.convergent n).den : ℝ) * (α - (of α).convs n) :=
    (by rw [Real.convs_eq_convergent, Rat.cast_def, mul_sub, mul_div_cancel₀ _ hden_pos.ne'])
  set c : ℝ := ((α.convergent n).den : ℝ) /
    (((of α).contsAux (n + 1)).b * (ifp.fr⁻¹ * ((of α).contsAux (n + 1)).b + ((of α).contsAux n).b))
  have hc_pos : 0 < c := div_pos hden_pos (by rw [hB]; positivity)
  have herr : ((α.convergent n).den : ℝ) * α - (α.convergent n).num = (-1 : ℝ) ^ n * c :=
    (by rw [hlin, hsub]; simp only [c]; ring)
  have habs : |((α.convergent n).den : ℝ) * α - (α.convergent n).num| = c :=
    (by rw [herr, abs_mul, abs_neg_one_pow, one_mul, abs_of_pos hc_pos])
  refine ⟨?_, habs ▸ hc_pos⟩
  rw [habs, herr, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
private lemma not_mem_diophantineSet_of_parity_err_eq {γ τ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) (k : ℕ) (hk_valid : 1 ≤ k ∨ α < 1 / 2)
    (heq : gammaConv α τ k = γ) :
    ∃ δ > (0 : ℝ), ∀ x ∈ diophantineSet γ τ,
      |x - α| < δ → (k % 2 = 0 → α ≤ x) ∧ (k % 2 = 1 → x ≤ α) := by
  have hirr := irrational_of_mem_diophantineSet hγ hα; have hq_pos := convergent_den_pos α k
  have hqτ_pos : 0 < ((α.convergent k).den : ℝ) ^ τ := Real.rpow_pos_of_pos hq_pos _
  have habs_eq : |((α.convergent k).den : ℝ) * α - (α.convergent k).num| =
      γ / ((α.convergent k).den : ℝ) ^ τ := by
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · have h0 := gammaConv_zero_eq_of_mem_Ioo ⟨hα.1.1, hk_valid.resolve_left (by omega)⟩ τ
      rw [heq] at h0; rw [eq_div_iff hqτ_pos.ne', mul_comm, ← h0]
    · have hk := gammaConv_eq_rpow_mul_abs_sub hirr τ hk1
      rw [heq] at hk; rw [eq_div_iff hqτ_pos.ne', mul_comm, ← hk]
  have hsign := (sign_convergent_err_of_mem_Ioo hirr hα.1 k).1
  refine ⟨γ / (((α.convergent k).den : ℝ) * ((α.convergent k).den : ℝ) ^ τ), by positivity, ?_⟩
  intro x hx hclose
  have hx_bound : γ / ((α.convergent k).den : ℝ) ^ τ ≤
      |((α.convergent k).den : ℝ) * x - (α.convergent k).num| :=
    (hx.2 (α.convergent k).den (α.convergent k).pos).trans
      (Real.distInt_le_abs_sub_int _ (α.convergent k).num)
  have hq_diff : ((α.convergent k).den : ℝ) * |x - α| < γ / ((α.convergent k).den : ℝ) ^ τ := by
    rw [lt_div_iff₀ (mul_pos hq_pos hqτ_pos)] at hclose; rw [lt_div_iff₀ hqτ_pos]; linarith
  refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
  · rw [neg_one_pow_eq_one_of_mod_two_eq_zero heven, one_mul, habs_eq] at hsign
    by_contra! hlt; rw [abs_of_neg (sub_neg.mpr hlt)] at hq_diff
    rw [abs_of_pos (by nlinarith : 0 < ((α.convergent k).den : ℝ) * x - (α.convergent k).num)]
      at hx_bound; nlinarith
  · rw [neg_one_pow_eq_neg_one_of_mod_two_eq_one hodd, neg_one_mul,
      neg_eq_iff_eq_neg, habs_eq] at hsign
    by_contra! hlt; rw [abs_of_pos (sub_pos.mpr hlt)] at hq_diff
    rw [abs_of_neg (by nlinarith : ((α.convergent k).den : ℝ) * x - (α.convergent k).num < 0)]
      at hx_bound; nlinarith

/-- If $\alpha \in D_{\gamma, \tau}$ ($\gamma > 0$) attains $\gamma_n(\alpha, \tau) =
\gamma_m(\alpha, \tau) = \gamma$ at opposite parities ($n, m \ge 1$ or $\alpha < 1/2$), then
$\alpha \in \mathcal{I}^1_{\gamma, \tau}$. -/
theorem mem_isolatedType1_of_gammaConv_eq {γ τ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineSet γ τ) {n m : ℕ} (hpar : n % 2 ≠ m % 2)
    (hvalid : (1 ≤ n ∧ 1 ≤ m) ∨ α < 1 / 2)
    (hn : gammaConv α τ n = γ) (hm : gammaConv α τ m = γ) :
    α ∈ isolatedType1 γ τ := by
  refine ⟨mem_isolatedPoints_iff_exists_ball.mpr ⟨hα, ?_⟩, n, m, hpar, hn, hm⟩
  obtain ⟨δ₁, hδ₁, h1⟩ := not_mem_diophantineSet_of_parity_err_eq hγ hα n
    (hvalid.imp_left And.left) hn
  obtain ⟨δ₂, hδ₂, h2⟩ := not_mem_diophantineSet_of_parity_err_eq hγ hα m
    (hvalid.imp_left And.right) hm
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, Subset.antisymm ?_
    (singleton_subset_iff.mpr ⟨Metric.mem_ball_self (lt_min hδ₁ hδ₂), hα⟩)⟩
  rintro x ⟨hxB, hxD⟩; rw [Metric.mem_ball, Real.dist_eq] at hxB
  have hc1 := h1 x hxD (hxB.trans_le (min_le_left _ _))
  have hc2 := h2 x hxD (hxB.trans_le (min_le_right _ _))
  rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1 <;>
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
  · exact absurd (hn0.trans hm0.symm) hpar
  · exact mem_singleton_iff.mpr (le_antisymm (hc2.2 hm1) (hc1.1 hn0))
  · exact mem_singleton_iff.mpr (le_antisymm (hc1.2 hn1) (hc2.1 hm0))
  · exact absurd (hn1.trans hm1.symm) hpar

/-- **Remark (i)**: every point in $\mathcal{I}^1_{\gamma, \tau}$ ($\gamma > 0$) is an isolated
point of $D_{\gamma, \tau}$. -/
theorem mem_isolatedPoints_of_mem_isolatedType1 {γ τ α : ℝ} (_hγ : 0 < γ)
    (hα : α ∈ isolatedType1 γ τ) : α ∈ isolatedPoints (diophantineSet γ τ) := hα.1
private lemma stream_add_eq_of_fr_eq {x y : ℝ} (hx_irr : Irrational x)
    {n m : ℕ} {ifp₁ ifp₂ : IntFractPair ℝ}
    (hx : IntFractPair.stream x n = some ifp₁) (hy : IntFractPair.stream y m = some ifp₂)
    (hfr : ifp₁.fr = ifp₂.fr) :
    ∀ k : ℕ, 1 ≤ k → IntFractPair.stream x (n + k) = IntFractPair.stream y (m + k) := by
  have hfr_ne : ∀ (p : ℕ) (ifp : IntFractPair ℝ),
      IntFractPair.stream x p = some ifp → ifp.fr ≠ 0 := by
    intro p ifp hp
    have hne := (not_congr of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none).mp
      (hx_irr.not_of_terminatedAt p)
    obtain ⟨_, h1⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨_, h0', hfr', _⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp h1
    exact (Option.some.inj (hp.symm.trans h0')) ▸ hfr'
  intro k hk; induction k, hk using Nat.le_induction with
  | base => rw [IntFractPair.stream_succ_of_some hx (hfr_ne n ifp₁ hx),
      IntFractPair.stream_succ_of_some hy (hfr ▸ hfr_ne n ifp₁ hx), hfr]
  | succ j _ ih =>
    obtain ⟨ifp, hxj, _, _, _, _, _⟩ := exists_stream_completeQuotient hx_irr (n + j)
    rw [show n + (j + 1) = (n + j) + 1 by omega, show m + (j + 1) = (m + j) + 1 by omega,
      IntFractPair.stream_succ_of_some hxj (hfr_ne (n + j) ifp hxj),
      IntFractPair.stream_succ_of_some (ih.symm.trans hxj) (hfr_ne (n + j) ifp hxj)]
private lemma partialQuotient_of_stream_one {y x : ℝ} {b : ℤ} (hy : Irrational y)
    (hx : Irrational x) (hxIoo : x ∈ Ioo (0 : ℝ) 1)
    (hs1 : IntFractPair.stream y 1 = some { fr := x, b := b }) :
    partialQuotient y 1 = b ∧ ∀ j : ℕ, partialQuotient y (j + 2) = partialQuotient x (j + 1) := by
  refine ⟨partialQuotient_succ_of_stream hy 0 hs1, fun j ↦ ?_⟩
  have heq := stream_add_eq_of_fr_eq hy hs1 (rfl : IntFractPair.stream x 0 = some _)
    (fract_eq_self_of_mem_Ioo hxIoo).symm (j + 1) (by omega)
  obtain ⟨ifp, hsx, _, _, hpqx, _, _⟩ := exists_stream_completeQuotient hx (j + 1)
  rw [show 1 + (j + 1) = (j + 1) + 1 by omega, Nat.zero_add] at heq
  rw [show j + 2 = (j + 1) + 1 by omega,
    partialQuotient_succ_of_stream hy (j + 1) (heq.trans hsx), hpqx]
private noncomputable def invGolden : ℝ := (Real.sqrt 5 - 1) / 2
private lemma invGolden_sq_add_self : invGolden ^ 2 + invGolden = 1 := by
  dsimp [invGolden]; have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * h5
private lemma invGolden_bounds : 1 / 2 < invGolden ∧ invGolden < 3 / 4 := by
  have h2 : (2 : ℝ) < Real.sqrt 5 :=
    (Real.sqrt_sq zero_le_two).symm.trans_lt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have h52 : Real.sqrt 5 < 5 / 2 :=
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num)).trans_eq (Real.sqrt_sq (by norm_num))
  dsimp [invGolden]; exact ⟨by linarith, by linarith⟩
private lemma invGolden_mem_Ioo : invGolden ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [invGolden_bounds.1], by linarith [invGolden_bounds.2]⟩
private lemma irrational_invGolden : Irrational invGolden := by
  have hirr5 : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
  simpa [invGolden] using (hirr5.sub_ratCast 1).div_ratCast (by norm_num : (2 : ℚ) ≠ 0)
private lemma invGolden_inv_eq : invGolden⁻¹ = 1 + invGolden := by
  have hsq := invGolden_sq_add_self; field_simp [invGolden_mem_Ioo.1.ne']; linarith
private lemma floor_one_add_invGolden : ⌊1 + invGolden⌋ = 1 := Int.floor_eq_iff.mpr
  ⟨by norm_num; linarith [invGolden_bounds.1], by norm_num; linarith [invGolden_bounds.2]⟩
private lemma stream_invGolden_succ (k : ℕ) :
    IntFractPair.stream invGolden (k + 1) = some { fr := invGolden, b := 1 } := by
  have h1 : IntFractPair.stream invGolden 1 = some { fr := invGolden, b := 1 } := by
    rw [stream_one_of_mem_Ioo invGolden_mem_Ioo, invGolden_inv_eq]
    simp [IntFractPair.of, Int.fract, floor_one_add_invGolden]
  cases k with
  | zero => exact h1
  | succ j =>
    have heq := stream_add_eq_of_fr_eq irrational_invGolden h1
      (rfl : IntFractPair.stream invGolden 0 = some _)
      (fract_eq_self_of_mem_Ioo invGolden_mem_Ioo).symm (j + 1) (by omega)
    rw [show 1 + (j + 1) = j + 1 + 1 by omega, Nat.zero_add] at heq
    rw [heq]; exact stream_invGolden_succ j
private lemma partialQuotient_invGolden_succ (k : ℕ) : partialQuotient invGolden (k + 1) = 1 :=
  partialQuotient_succ_of_stream irrational_invGolden k (stream_invGolden_succ k)
private lemma completeQuotient_invGolden_succ (k : ℕ) :
    completeQuotient invGolden (k + 1) = 1 + invGolden := by
  cases k with
  | zero =>
    rw [completeQuotient_succ_of_stream irrational_invGolden 0
      (rfl : IntFractPair.stream invGolden 0 = some _)]
    simp [IntFractPair.of, fract_eq_self_of_mem_Ioo invGolden_mem_Ioo, invGolden_inv_eq]
  | succ j =>
    rw [completeQuotient_succ_of_stream irrational_invGolden (j + 1) (stream_invGolden_succ j),
      invGolden_inv_eq]
private lemma den_convergent_invGolden_one : (invGolden.convergent 1).den = 1 := by
  have h1 := den_convergent_one_of_mem_Ioo invGolden_mem_Ioo
  rw [invGolden_inv_eq, floor_one_add_invGolden, Int.cast_one] at h1
  exact Nat.cast_injective (h1.trans Nat.cast_one.symm)
private lemma gammaVal_invGolden_two :
    gammaVal invGolden 2 = 1 - invGolden ∧
      gammaConv invGolden 2 0 = 1 - invGolden ∧ gammaConv invGolden 2 1 = 1 - invGolden := by
  have hirr := irrational_invGolden; have h01 := invGolden_bounds
  have hdist_phi : Real.distInt invGolden = 1 - invGolden :=
    distInt_of_mem_Ioo_half_one ⟨h01.1, by linarith [h01.2]⟩
  have hg0 : gammaConv invGolden 2 0 = 1 - invGolden := (by rw [gammaConv_zero, hdist_phi])
  have hg1 : gammaConv invGolden 2 1 = 1 - invGolden := by
    rw [gammaConv_def, den_convergent_invGolden_one]; simp [hdist_phi]
  refine ⟨?_, hg0, hg1⟩; rw [gammaVal_eq_iInf_gammaConv hirr (by norm_num)]
  refine le_antisymm
    ((ciInf_le ⟨0, forall_mem_range.mpr (gammaConv_nonneg invGolden 2)⟩ 0).trans_eq hg0)
    (le_ciInf fun n ↦ ?_)
  rcases n with _ | _ | k
  · exact hg0.ge
  · exact hg1.ge
  · have hq_pos := convergent_den_pos invGolden (k + 2)
    have hpos_conv := gammaConv_pos_of_irrational hirr 2 (k + 2)
    have hrec : ∀ m : ℕ, (invGolden.convergent (m + 2)).den =
        (invGolden.convergent (m + 1)).den + (invGolden.convergent m).den := fun m ↦ by
      have h := den_convergent_succ_succ_nat hirr m
      rw [partialQuotient_invGolden_succ (m + 1)] at h; simpa using h
    have hqR2 : (2 : ℝ) ≤ (invGolden.convergent (k + 2)).den := by
      have h2 : (invGolden.convergent 2).den = 2 := by
        rw [hrec 0, den_convergent_invGolden_one]; simp [Real.convergent_zero]
      have hmono := Real.monotone_den_convergent invGolden (by omega : 2 ≤ k + 2)
      exact_mod_cast le_trans (le_of_eq h2.symm) hmono
    have hqR_le : ((invGolden.convergent (k + 3)).den : ℝ) ≤
        2 * ((invGolden.convergent (k + 2)).den : ℝ) := by
      have hle : (invGolden.convergent (k + 3)).den ≤ 2 * (invGolden.convergent (k + 2)).den := by
        rw [show k + 3 = (k + 1) + 2 by omega, hrec (k + 1)]
        have hmono := Real.monotone_den_convergent invGolden (by omega : k + 1 ≤ k + 2)
        change (invGolden.convergent (k + 1)).den ≤ (invGolden.convergent (k + 1 + 1)).den at hmono
        rw [show k + 1 + 1 = k + 2 by omega] at hmono ⊢; omega
      exact_mod_cast hle
    have hinv := inv_gammaConv_eq hirr 2 (Or.inl (by omega : 1 ≤ k + 2))
    rw [completeQuotient_invGolden_succ (k + 3), ← invGolden_inv_eq] at hinv
    have hinv_le : (gammaConv invGolden 2 (k + 2))⁻¹ ≤ (2 + invGolden) / 2 := by
      rw [hinv, show k + 2 + 1 = k + 3 by omega]
      have hterm1 : ((invGolden.convergent (k + 3)).den : ℝ) /
          ((invGolden.convergent (k + 2)).den : ℝ) ^ (2 : ℝ) ≤
          2 / ((invGolden.convergent (k + 2)).den : ℝ) := by
        rw [Real.rpow_two, div_le_div_iff₀ (sq_pos_of_pos hq_pos) hq_pos]
        nlinarith only [hqR_le, hq_pos]
      have hterm2 : 1 / (invGolden⁻¹ * ((invGolden.convergent (k + 2)).den : ℝ) ^ ((2 : ℝ) - 1)) =
          invGolden / ((invGolden.convergent (k + 2)).den : ℝ) := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        field_simp [invGolden_mem_Ioo.1.ne', hq_pos.ne']
      have hdiv2 := div_le_div_of_nonneg_left (by linarith [h01.1] : 0 ≤ 2 + invGolden)
        zero_lt_two hqR2
      rw [hterm2]; rw [add_div] at hdiv2; linarith
    have h1sub_pos : 0 < 1 - invGolden := (by linarith [h01.2])
    have hinv_1sub : (1 - invGolden)⁻¹ = 2 + invGolden := by
      have hsq := invGolden_sq_add_self; field_simp [h1sub_pos.ne']; linarith
    exact le_of_lt ((inv_lt_inv₀ hpos_conv h1sub_pos).mp (by rw [hinv_1sub]; linarith [h01.1]))
private noncomputable def gaussOne (x : ℝ) : ℝ := 1 / (1 + x)
private lemma gaussOne_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    gaussOne x ∈ Ioo (1 / 2 : ℝ) 1 := by
  dsimp [gaussOne]
  exact ⟨(div_lt_div_iff₀ zero_lt_two (by linarith [hx.1])).mpr (by linarith [hx.2]),
    (div_lt_one (by linarith [hx.1])).mpr (by linarith [hx.1])⟩
private lemma gaussOne_iter_mem_Ioo (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    gaussOne^[n] x ∈ Ioo (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']; have h := gaussOne_mem_Ioo ih; exact ⟨by linarith [h.1], h.2⟩
private lemma gaussOne_iter_succ_mem_Ioo (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    gaussOne^[n + 1] x ∈ Ioo (1 / 2 : ℝ) 1 := by
  rw [Function.iterate_succ_apply']; exact gaussOne_mem_Ioo (gaussOne_iter_mem_Ioo n hx)
private lemma gaussOne_iter_invGolden (n : ℕ) : gaussOne^[n] invGolden = invGolden := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; dsimp [gaussOne]
    rw [div_eq_iff (show 1 + invGolden ≠ 0 by linarith [invGolden_bounds.1])]
    linarith [invGolden_sq_add_self]
private lemma gaussOne_iter_ne_of_ne {n : ℕ} {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hne : x ≠ y) : gaussOne^[n] x ≠ gaussOne^[n] y := by
  induction n with
  | zero => exact hne
  | succ n ih =>
    rw [Function.iterate_succ_apply' gaussOne n x, Function.iterate_succ_apply' gaussOne n y]
    have hx_n := (gaussOne_iter_mem_Ioo n hx).1; have hy_n := (gaussOne_iter_mem_Ioo n hy).1
    dsimp [gaussOne]; intro heq
    have hcross := (div_eq_div_iff (by linarith) (by linarith)).mp heq; exact ih (by linarith)
private lemma dist_gaussOne_iter_le (n : ℕ) {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    |gaussOne^[n + 1] x - gaussOne^[n + 1] y| ≤ (4 / 9 : ℝ) ^ n * |x - y| := by
  have hstep : ∀ u v : ℝ, 0 < 1 + u → 0 < 1 + v →
      |gaussOne u - gaussOne v| = |u - v| / ((1 + u) * (1 + v)) := by
    intro u v hu hv; dsimp [gaussOne]
    rw [show 1 / (1 + u) - 1 / (1 + v) = (v - u) / ((1 + u) * (1 + v)) by
      field_simp [hu.ne', hv.ne']; ring, abs_div, abs_of_pos (mul_pos hu hv), abs_sub_comm]
  induction n with
  | zero =>
    simp only [zero_add, Function.iterate_one, pow_zero, one_mul]
    rw [hstep x y (by linarith [hx.1]) (by linarith [hy.1])]
    exact div_le_self (abs_nonneg _) (by nlinarith only [hx.1, hy.1])
  | succ n ih =>
    have hu := gaussOne_iter_succ_mem_Ioo n hx; have hv := gaussOne_iter_succ_mem_Ioo n hy
    set u := gaussOne^[n + 1] x; set v := gaussOne^[n + 1] y
    rw [Function.iterate_succ_apply' gaussOne (n + 1) x,
      Function.iterate_succ_apply' gaussOne (n + 1) y,
      hstep u v (by linarith [hu.1]) (by linarith [hv.1]), pow_succ']
    calc |u - v| / ((1 + u) * (1 + v))
        ≤ |u - v| / (9 / 4 : ℝ) := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
          (by nlinarith only [hu.1, hv.1])
      _ ≤ (4 / 9 : ℝ) * ((4 / 9 : ℝ) ^ n * |x - y|) := by linarith
      _ = (4 / 9 : ℝ) * (4 / 9 : ℝ) ^ n * |x - y| := by ring
private lemma partialQuotient_gaussOne_le_two {x : ℝ} (hx : Irrational x)
    (hxIoo : x ∈ Ioo (0 : ℝ) 1) (hbnd : ∀ m : ℕ, 1 ≤ partialQuotient x (m + 1) ∧
      partialQuotient x (m + 1) ≤ 2) :
    ∀ m : ℕ, 1 ≤ partialQuotient (gaussOne x) (m + 1) ∧
      partialQuotient (gaussOne x) (m + 1) ≤ 2 := by
  have hirr_g : Irrational (gaussOne x) := by
    have h1 := hx.ratCast_add 1; rw [Rat.cast_one] at h1; simpa [gaussOne, one_div] using h1.inv
  have hyIoo := gaussOne_mem_Ioo hxIoo
  have hs1 : IntFractPair.stream (gaussOne x) 1 = some { fr := x, b := 1 } := by
    rw [stream_one_of_mem_Ioo ⟨by linarith [hyIoo.1], hyIoo.2⟩]
    have hinv : (gaussOne x)⁻¹ = 1 + x := by
      dsimp [gaussOne]; field_simp [show 1 + x ≠ 0 by linarith [hxIoo.1]]
    have hfl1 : ⌊1 + x⌋ = 1 := Int.floor_eq_iff.mpr ⟨by simp [hxIoo.1.le], by simp [hxIoo.2]⟩
    rw [hinv]; simp [IntFractPair.of, Int.fract, hfl1]
  obtain ⟨hp1, hp_shift⟩ := partialQuotient_of_stream_one hirr_g hx hxIoo hs1
  rintro (_ | j)
  · rw [zero_add, hp1]; omega
  · rw [hp_shift j]; exact hbnd j
private lemma mem_diophantineSet_of_partialQuotient_le_two {y : ℝ} (hy : Irrational y)
    (hyIoo : y ∈ Ioo (1 / 2 : ℝ) (3 / 4))
    (hbnd : ∀ m : ℕ, 1 ≤ partialQuotient y (m + 1) ∧ partialQuotient y (m + 1) ≤ 2) :
    y ∈ diophantineSet (1 / 100) 2 := by
  refine mem_diophantineSet_iff_le_gammaVal.mpr ⟨⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩, ?_⟩
  rw [gammaVal_eq_iInf_gammaConv hy (by norm_num)]; refine le_ciInf fun n ↦ ?_
  cases n with
  | zero =>
    rw [gammaConv_zero, distInt_of_mem_Ioo_half_one ⟨hyIoo.1, by linarith [hyIoo.2]⟩]
    linarith [hyIoo.2]
  | succ k =>
    have hq_pos := convergent_den_pos y (k + 1); have hq1 := one_le_convergent_den y (k + 1)
    have hpos := gammaConv_pos_of_irrational hy 2 (k + 1)
    have hq_succ_le : ((y.convergent (k + 2)).den : ℝ) ≤ 3 * ((y.convergent (k + 1)).den : ℝ) := by
      have hrec := den_convergent_succ_succ_nat hy k
      have ha2 : (partialQuotient y (k + 2)).toNat ≤ 2 := by
        rw [show k + 2 = k + 1 + 1 by omega]; have := (hbnd (k + 1)).2; omega
      have hmono := Real.monotone_den_convergent y (Nat.le_succ k)
      exact_mod_cast (by nlinarith only [hrec, ha2, hmono] :
        (y.convergent (k + 2)).den ≤ 3 * (y.convergent (k + 1)).den)
    have hinv := inv_gammaConv_eq hy 2 (Or.inl (by omega : 1 ≤ k + 1))
    obtain ⟨_, _, _, _, _, _, hcq_gt1⟩ := exists_stream_completeQuotient hy (k + 1 + 1)
    have hprod_ge1 : 1 ≤ completeQuotient y (k + 1 + 2) * ((y.convergent (k + 1)).den : ℝ) :=
      one_le_mul_of_one_le_of_one_le hcq_gt1.le hq1
    have hinv_le : (gammaConv y 2 (k + 1))⁻¹ ≤ 4 := by
      rw [hinv]
      have hterm1 : ((y.convergent (k + 1 + 1)).den : ℝ) /
          ((y.convergent (k + 1)).den : ℝ) ^ (2 : ℝ) ≤ 3 := by
        rw [Real.rpow_two, div_le_iff₀ (sq_pos_of_pos hq_pos)]; nlinarith only [hq_succ_le, hq1]
      have hterm2 : 1 / (completeQuotient y (k + 1 + 2) *
          ((y.convergent (k + 1)).den : ℝ) ^ ((2 : ℝ) - 1)) ≤ 1 := by
        rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
        exact div_le_one_of_le₀ hprod_ge1 (zero_le_one.trans hprod_ge1)
      linarith
    calc (1 / 100 : ℝ) ≤ (4 : ℝ)⁻¹ := by norm_num
      _ ≤ gammaConv y 2 (k + 1) := (inv_le_comm₀ (by norm_num : (0 : ℝ) < 4) hpos).mpr hinv_le

/-- **Erratum 1 witness (Remark (i))**: for $\alpha = (\sqrt{5} - 1)/2$, $\tau = 2$, and
$\gamma = 1/100$, we have $\alpha \in \mathcal{I}^{1,\mathrm{raw}}_{\gamma, \tau}$ (since
$\gamma_0(\alpha, 2) = \gamma_1(\alpha, 2) = \gamma(\alpha, 2) = 1 - \alpha$), yet
$\alpha \notin \mathcal{I}(D_{\gamma, \tau})$. -/
theorem not_mem_isolatedPoints_goldenRatio_of_rawIsolatedType1 :
    let α : ℝ := (Real.sqrt 5 - 1) / 2
    α ∈ rawIsolatedType1 (1 / 100) 2 ∧ α ∉ isolatedPoints (diophantineSet (1 / 100) 2) := by
  change invGolden ∈ rawIsolatedType1 (1 / 100) 2 ∧
    invGolden ∉ isolatedPoints (diophantineSet (1 / 100) 2)
  obtain ⟨hgval, hg0, hg1⟩ := gammaVal_invGolden_two
  have hmem : invGolden ∈ diophantineSet (1 / 100) 2 :=
    mem_diophantineSet_iff_le_gammaVal.mpr
      ⟨invGolden_mem_Ioo, by rw [hgval]; linarith [invGolden_bounds.2]⟩
  refine ⟨⟨hmem, 0, 1, by norm_num, hg0.trans hgval.symm, hg1.trans hgval.symm⟩, ?_⟩
  rw [mem_isolatedPoints_iff_exists_ball, not_and]; rintro _ ⟨δ, hδ, hball⟩
  let x₀ : ℝ := 1 / (2 + invGolden); have hx₀Ioo : x₀ ∈ Ioo (0 : ℝ) 1 := by
    dsimp [x₀]; exact ⟨div_pos zero_lt_one (by linarith [invGolden_bounds.1]),
      (div_lt_one (by linarith [invGolden_bounds.1])).mpr (by linarith [invGolden_bounds.1])⟩
  have hirrx₀ : Irrational x₀ := by
    have h2 := irrational_invGolden.ratCast_add 2; rw [Rat.cast_ofNat] at h2
    simpa [x₀, one_div] using h2.inv
  have hpq_x₀ : ∀ m : ℕ, 1 ≤ partialQuotient x₀ (m + 1) ∧ partialQuotient x₀ (m + 1) ≤ 2 := by
    have hs1 : IntFractPair.stream x₀ 1 = some { fr := invGolden, b := 2 } := by
      rw [stream_one_of_mem_Ioo hx₀Ioo]; have hinv : x₀⁻¹ = 2 + invGolden := by
        dsimp [x₀]; field_simp [show 2 + invGolden ≠ 0 by linarith [invGolden_bounds.1]]
      have hfl2 : ⌊2 + invGolden⌋ = 2 := Int.floor_eq_iff.mpr
        ⟨by norm_num; linarith [invGolden_bounds.1], by norm_num; linarith [invGolden_bounds.2]⟩
      rw [hinv]; simp [IntFractPair.of, Int.fract, hfl2]
    obtain ⟨hp1, hp_shift⟩ :=
      partialQuotient_of_stream_one hirrx₀ irrational_invGolden invGolden_mem_Ioo hs1
    rintro (_ | j)
    · rw [zero_add, hp1]; omega
    · rw [hp_shift j, partialQuotient_invGolden_succ j]; omega
  have ht : Tendsto (fun n : ℕ ↦ (4 / 9 : ℝ) ^ n * |x₀ - invGolden|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const
      |x₀ - invGolden|
  obtain ⟨k, hk⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  have hiter : ∀ n : ℕ, Irrational (gaussOne^[n] x₀) ∧
      (∀ m : ℕ, 1 ≤ partialQuotient (gaussOne^[n] x₀) (m + 1) ∧
        partialQuotient (gaussOne^[n] x₀) (m + 1) ≤ 2) := by
    intro n; induction n with
    | zero => exact ⟨hirrx₀, hpq_x₀⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']; have h1 := ih.1.ratCast_add 1; rw [Rat.cast_one] at h1
      exact ⟨by simpa [gaussOne, one_div] using h1.inv,
        partialQuotient_gaussOne_le_two ih.1 (gaussOne_iter_mem_Ioo n hx₀Ioo) ih.2⟩
  let y : ℝ := gaussOne^[k + 2] x₀; have hy_ne : y ≠ invGolden := by
    have hx₀_ne : x₀ ≠ invGolden := by
      dsimp [x₀]; have : 1 / (2 + invGolden) < 1 / 2 :=
        (div_lt_div_iff₀ (by linarith [invGolden_bounds.1]) zero_lt_two).mpr
          (by linarith [invGolden_bounds.1]); linarith [invGolden_bounds.1]
    simpa [y, gaussOne_iter_invGolden] using
      gaussOne_iter_ne_of_ne hx₀Ioo invGolden_mem_Ioo hx₀_ne (n := k + 2)
  have hy_dist : |y - invGolden| < δ := by
    have hdist := dist_gaussOne_iter_le (k + 1) hx₀Ioo invGolden_mem_Ioo
    rw [gaussOne_iter_invGolden] at hdist
    exact hdist.trans_lt ((mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (abs_nonneg _)).trans_lt
      (hk k le_rfl))
  have hyIoo34 : y ∈ Ioo (1 / 2 : ℝ) (3 / 4) := by
    have hz := gaussOne_iter_succ_mem_Ioo k hx₀Ioo
    refine ⟨(gaussOne_iter_succ_mem_Ioo (k + 1) hx₀Ioo).1, ?_⟩
    change gaussOne^[k + 2] x₀ < 3 / 4; rw [Function.iterate_succ_apply' gaussOne (k + 1) x₀]
    change 1 / (1 + gaussOne^[k + 1] x₀) < 3 / 4
    rw [div_lt_div_iff₀ (by linarith [hz.1]) (by norm_num)]; linarith [hz.1]
  have hy_in_ball : y ∈ Metric.ball invGolden δ ∩ diophantineSet (1 / 100) 2 :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hy_dist,
     mem_diophantineSet_of_partialQuotient_le_two (hiter (k + 2)).1 hyIoo34 (hiter (k + 2)).2⟩
  rw [hball] at hy_in_ball; exact hy_ne hy_in_ball

/-! ### Remark (j): countability of $\mathcal{I}^1_\tau$ -/

private lemma strict_mono_contradiction_of_equal_conv (τ a b : ℝ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hirra : Irrational a) (hirrb : Irrational b)
    (i j : ℕ) (hi_even : i % 2 = 0) (hj_odd : j % 2 = 1) (hi_valid : 1 ≤ i ∨ b < 1 / 2)
    (hrai : a.convergent i = b.convergent i) (hraj : a.convergent j = b.convergent j)
    (hga : gammaConv a τ i = gammaConv a τ j) (hgb : gammaConv b τ i = gammaConv b τ j) :
    ¬a < b := by
  intro hab; have hsai := (sign_convergent_err_of_mem_Ioo hirra ha i).1
  have hsbi := (sign_convergent_err_of_mem_Ioo hirrb hb i).1
  have hsaj := (sign_convergent_err_of_mem_Ioo hirra ha j).1
  have hsbj := (sign_convergent_err_of_mem_Ioo hirrb hb j).1
  rw [neg_one_pow_eq_one_of_mod_two_eq_zero hi_even, one_mul] at hsai hsbi
  rw [neg_one_pow_eq_neg_one_of_mod_two_eq_one hj_odd, neg_one_mul] at hsaj hsbj
  have hconv_lt : ∀ {k : ℕ} {x y : ℝ}, Irrational y → 1 ≤ k → x.convergent k = y.convergent k →
      |((y.convergent k).den : ℝ) * x - (y.convergent k).num| <
        |((y.convergent k).den : ℝ) * y - (y.convergent k).num| →
      gammaConv x τ k < gammaConv y τ k := by
    intro k x y hirry hk1 hrk hlt_err
    have hqτ : 0 < ((y.convergent k).den : ℝ) ^ τ :=
      Real.rpow_pos_of_pos (convergent_den_pos y k) _
    have hdy := gammaConv_eq_rpow_mul_abs_sub hirry τ hk1; rw [gammaConv_def] at hdy
    rw [gammaConv_def, gammaConv_def, congrArg Rat.den hrk]
    exact mul_lt_mul_of_pos_left ((Real.distInt_le_abs_sub_int _ _).trans_lt
      (hlt_err.trans_le (le_of_eq (mul_left_cancel₀ hqτ.ne' hdy).symm))) hqτ
  have hqj_pos := convergent_den_pos a j
  rw [congrArg Rat.den hraj.symm, congrArg Rat.num hraj.symm] at hsbj
  have hlt_j : gammaConv b τ j < gammaConv a τ j :=
    hconv_lt hirra (by omega) hraj.symm (by nlinarith only [hsaj, hsbj, hab, hqj_pos])
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · have hb_half : b < 1 / 2 := hi_valid.resolve_left (by omega)
    have hga0 : gammaConv a τ 0 = a := by
      simpa [Real.convergent_zero, floor_eq_zero_of_mem_Ioo ha, abs_of_pos ha.1] using
        gammaConv_zero_eq_of_mem_Ioo ⟨ha.1, hab.trans hb_half⟩ τ
    have hgb0 : gammaConv b τ 0 = b := by
      simpa [Real.convergent_zero, floor_eq_zero_of_mem_Ioo hb, abs_of_pos hb.1] using
        gammaConv_zero_eq_of_mem_Ioo ⟨hb.1, hb_half⟩ τ
    linarith
  · have hqi_pos := convergent_den_pos b i
    rw [congrArg Rat.den hrai, congrArg Rat.num hrai] at hsai
    have hlt_i : gammaConv a τ i < gammaConv b τ i :=
      hconv_lt hirrb hi1 hrai (by nlinarith only [hsai, hsbi, hab, hqi_pos])
    linarith
private lemma countable_equalParityConvPosSet (τ : ℝ) :
    {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
      ∃ n m : ℕ, (1 ≤ n ∧ 1 ≤ m ∨ α < 1 / 2) ∧
        n % 2 ≠ m % 2 ∧ gammaConv α τ n = gammaConv α τ m}.Countable := by
  set S := {α ∈ Ioo (0 : ℝ) 1 | Irrational α ∧
    ∃ n m : ℕ, (1 ≤ n ∧ 1 ≤ m ∨ α < 1 / 2) ∧ n % 2 ≠ m % 2 ∧ gammaConv α τ n = gammaConv α τ m}
  let witness : S → ℕ × ℕ × ℚ × ℚ := fun x ↦
    (Classical.choose x.2.2.2, Classical.choose (Classical.choose_spec x.2.2.2),
      (x : ℝ).convergent (Classical.choose x.2.2.2),
      (x : ℝ).convergent (Classical.choose (Classical.choose_spec x.2.2.2)))
  have hinj : Function.Injective witness := by
    have hnot_lt : ∀ x y : S, witness x = witness y → ¬x.1 < y.1 := by
      rintro ⟨α, hα⟩ ⟨β, hβ⟩ heq hab; simp only [witness, Prod.mk.injEq] at heq
      obtain ⟨hn_eq, hm_eq, hrn_eq, hrm_eq⟩ := heq; let nα := Classical.choose hα.2.2
      let mα := Classical.choose (Classical.choose_spec hα.2.2)
      have hspecα := Classical.choose_spec (Classical.choose_spec hα.2.2)
      have hspecβ := Classical.choose_spec (Classical.choose_spec hβ.2.2)
      change nα = Classical.choose hβ.2.2 at hn_eq
      change mα = Classical.choose (Classical.choose_spec hβ.2.2) at hm_eq
      have hrn : α.convergent nα = β.convergent nα := (by rwa [← hn_eq] at hrn_eq)
      have hrm : α.convergent mα = β.convergent mα := (by rwa [← hm_eq] at hrm_eq)
      have hγβ_eq : gammaConv β τ nα = gammaConv β τ mα := (by rw [hn_eq, hm_eq]; exact hspecβ.2.2)
      have hvalβ1 : 1 ≤ nα ∨ β < 1 / 2 := hspecβ.1.imp_left fun h ↦ hn_eq ▸ h.1
      have hvalβ2 : 1 ≤ mα ∨ β < 1 / 2 := hspecβ.1.imp_left fun h ↦ hm_eq ▸ h.2
      rcases Nat.mod_two_eq_zero_or_one nα with hn0 | hn1 <;>
        rcases Nat.mod_two_eq_zero_or_one mα with hm0 | hm1
      · have := hspecα.2.1; omega
      · exact strict_mono_contradiction_of_equal_conv τ α β hα.1 hβ.1 hα.2.1 hβ.2.1
          nα mα hn0 hm1 hvalβ1 hrn hrm hspecα.2.2 hγβ_eq hab
      · exact strict_mono_contradiction_of_equal_conv τ α β hα.1 hβ.1 hα.2.1 hβ.2.1
          mα nα hm0 hn1 hvalβ2 hrm hrn hspecα.2.2.symm hγβ_eq.symm hab
      · have := hspecα.2.1; omega
    intro x y heq; ext; rcases lt_trichotomy x.1 y.1 with hab | hxy | hba
    · exact absurd hab (hnot_lt x y heq)
    · exact hxy
    · exact absurd hba (hnot_lt y x heq.symm)
  exact hinj.countable
private lemma countable_rightHalf_zero_eq_odd_ge_three {τ : ℝ} (hτ : 0 < τ) :
    {α ∈ Ioo (1 / 2 : ℝ) 1 | Irrational α ∧
      ∃ m : ℕ, 3 ≤ m ∧ m % 2 = 1 ∧ gammaConv α τ 0 = gammaConv α τ m}.Countable := by
  set S := {α ∈ Ioo (1 / 2 : ℝ) 1 | Irrational α ∧
    ∃ m : ℕ, 3 ≤ m ∧ m % 2 = 1 ∧ gammaConv α τ 0 = gammaConv α τ m}
  let witness : S → ℕ × ℚ := fun x ↦
    (Classical.choose x.2.2.2, (x : ℝ).convergent (Classical.choose x.2.2.2))
  have hinj : Function.Injective witness := by
    rintro ⟨α, hα⟩ ⟨β, hβ⟩ heq; simp only [witness, Prod.mk.injEq] at heq
    obtain ⟨hm_eq, hrm_eq⟩ := heq; let m := Classical.choose hα.2.2
    have hspecα := Classical.choose_spec hα.2.2; have hspecβ := Classical.choose_spec hβ.2.2
    change m = Classical.choose hβ.2.2 at hm_eq
    have hrm : α.convergent m = β.convergent m := (by rwa [← hm_eq] at hrm_eq)
    have hgβ : gammaConv β τ 0 = gammaConv β τ m := (by rw [hm_eq]; exact hspecβ.2.2)
    have hq_ge2 : (2 : ℝ) ≤ (α.convergent m).den := by
      have h2_ge : 2 ≤ (α.convergent 2).den := by
        have hrec := den_convergent_succ_succ_nat hα.2.1 0
        have ha2 : 1 ≤ (partialQuotient α 2).toNat := by
          have h := (partialQuotient_succ_eq_floor hα.2.1 1).2
          simp only [Nat.reduceAdd] at h; omega
        have h1_pos := (α.convergent 1).pos
        have h0_den : (α.convergent 0).den = 1 := (by simp [Real.convergent_zero]); nlinarith
      have hmono := Real.monotone_den_convergent α (show 2 ≤ m by omega)
      exact_mod_cast le_trans h2_ge hmono
    have hqτ1_gt1 : 1 < ((α.convergent m).den : ℝ) ^ (τ + 1) :=
      Real.one_lt_rpow (by linarith) (by linarith)
    have hlin : ∀ (x : ℝ) (hx : x ∈ Ioo (1 / 2 : ℝ) 1) (hirrx : Irrational x)
        (hrx : x.convergent m = α.convergent m) (hgx : gammaConv x τ 0 = gammaConv x τ m),
        1 - x = ((α.convergent m).den : ℝ) ^ τ *
          (((α.convergent m).num : ℝ) - ((α.convergent m).den : ℝ) * x) := by
      intro x hx hirrx hrx hgx
      have hs := (sign_convergent_err_of_mem_Ioo hirrx ⟨by linarith [hx.1], hx.2⟩ m).1
      rw [neg_one_pow_eq_neg_one_of_mod_two_eq_one hspecα.2.1, neg_one_mul, hrx] at hs
      have hgm := gammaConv_eq_rpow_mul_abs_sub hirrx τ (by omega : 1 ≤ m); rw [hrx, ← hs] at hgm
      rw [gammaConv_zero, distInt_of_mem_Ioo_half_one hx, hgm] at hgx; linarith
    have heqα := hlin α hα.1 hα.2.1 rfl hspecα.2.2; have heqβ := hlin β hβ.1 hβ.2.1 hrm.symm hgβ
    have hsplit : ((α.convergent m).den : ℝ) ^ (τ + 1) =
        ((α.convergent m).den : ℝ) ^ τ * ((α.convergent m).den : ℝ) :=
      Real.rpow_add_one (by linarith : (0 : ℝ) < (α.convergent m).den).ne' τ
    ext; have hdiff : (((α.convergent m).den : ℝ) ^ (τ + 1) - 1) * (α - β) = 0 :=
      (by rw [hsplit]; linear_combination heqα - heqβ)
    rcases mul_eq_zero.mp hdiff with h0 | h0 <;> linarith
  exact hinj.countable
private lemma countable_rightHalf_isolated_self (τ : ℝ) :
    {α ∈ Ioo (1 / 2 : ℝ) 1 | α ∈ isolatedPoints (diophantineSet (1 - α) τ)}.Countable := by
  set E := {α ∈ Ioo (1 / 2 : ℝ) 1 | α ∈ isolatedPoints (diophantineSet (1 - α) τ)}
  have hwit : ∀ x : E, ∃ r : ℚ, (r : ℝ) < x.1 ∧ ∀ y ∈ E, (r : ℝ) < y → ¬y < x.1 := by
    rintro ⟨α, hIoo, hiso⟩; obtain ⟨_, δ, hδ, hball⟩ := mem_isolatedPoints_iff_exists_ball.mp hiso
    let lo : ℝ := max (1 / 2 : ℝ) (α - min δ 1)
    obtain ⟨r, hr_lo, hr_α⟩ :=
      exists_rat_btwn (max_lt hIoo.1 (by linarith [lt_min hδ zero_lt_one]) : lo < α)
    refine ⟨r, hr_α, fun β hβ hrβ hβα ↦ ?_⟩
    have hle_gv : 1 - α ≤ gammaVal β τ := (by linarith : 1 - α ≤ 1 - β).trans
      (mem_diophantineSet_iff_le_gammaVal.mp (mem_isolatedPoints_iff_exists_ball.mp hβ.2).1).2
    have hβ_in : β ∈ Metric.ball α δ ∩ diophantineSet (1 - α) τ := by
      refine ⟨?_, mem_diophantineSet_iff_le_gammaVal.mpr ⟨⟨by linarith [hβ.1.1], hβ.1.2⟩, hle_gv⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hβα)]
      have h1 : α - min δ 1 ≤ lo := le_max_right _ _; linarith [min_le_left δ 1]
    rw [hball] at hβ_in; exact hβα.ne hβ_in
  let f : E → ℚ := fun x ↦ Classical.choose (hwit x); have hinj : Function.Injective f := by
    rintro ⟨α, hα⟩ ⟨β, hβ⟩ heq; have hspecα := Classical.choose_spec (hwit ⟨α, hα⟩)
    have hspecβ := Classical.choose_spec (hwit ⟨β, hβ⟩); dsimp [f] at heq; ext
    rcases lt_trichotomy α β with hab | rfl | hba
    · exact absurd hab (hspecβ.2 α hα (by rw [← heq]; exact hspecα.1))
    · rfl
    · exact absurd hba (hspecα.2 β hβ (by rw [heq]; exact hspecβ.1))
  exact hinj.countable

/-- **Remark (j)**: for every $\tau > 0$, $\mathcal{I}^1_\tau = \bigcup_{\gamma > 0}
\mathcal{I}^1_{\gamma, \tau}$ is at most countable. -/
theorem countable_isolatedType1Tau {τ : ℝ} (hτ : 0 < τ) : (isolatedType1Tau τ).Countable := by
  refine (((countable_equalParityConvPosSet τ).union
    (countable_rightHalf_zero_eq_odd_ge_three hτ)).union
    (countable_rightHalf_isolated_self τ)).mono ?_
  intro α hα; obtain ⟨γ, hγ⟩ := mem_iUnion.mp hα
  obtain ⟨hγ, hαI, n, m, hpar, hn, hm⟩ := mem_iUnion.mp hγ
  have hirr : Irrational α := irrational_of_mem_diophantineSet hγ hαI.1
  have hne_half : α ≠ 1 / 2 := fun h ↦ hirr.ne_rat (1 / 2) (by push_cast; exact h)
  rcases lt_or_gt_of_ne hne_half with hlt_half | hgt_half
  · exact Or.inl (Or.inl ⟨hαI.1.1, hirr, n, m, Or.inr hlt_half, hpar, hn.trans hm.symm⟩)
  · by_cases hge1 : 1 ≤ n ∧ 1 ≤ m
    · exact Or.inl (Or.inl ⟨hαI.1.1, hirr, n, m, Or.inl hge1, hpar, hn.trans hm.symm⟩)
    · have h0_case (k : ℕ) (hk_odd : k % 2 = 1) (hk0 : gammaConv α τ 0 = gammaConv α τ k)
          (h0γ : gammaConv α τ 0 = γ) :
          α ∈ ({x ∈ Ioo (0 : ℝ) 1 | Irrational x ∧
              ∃ n m : ℕ, (1 ≤ n ∧ 1 ≤ m ∨ x < 1 / 2) ∧
                n % 2 ≠ m % 2 ∧ gammaConv x τ n = gammaConv x τ m} ∪
            {x ∈ Ioo (1 / 2 : ℝ) 1 | Irrational x ∧
              ∃ m : ℕ, 3 ≤ m ∧ m % 2 = 1 ∧ gammaConv x τ 0 = gammaConv x τ m}) ∪
            {x ∈ Ioo (1 / 2 : ℝ) 1 | x ∈ isolatedPoints (diophantineSet (1 - x) τ)} := by
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · omega
        · by_cases hk1_eq : k = 1
          · subst hk1_eq
            have hγ_eq : γ = 1 - α :=
              (by rw [← h0γ, gammaConv_zero, distInt_of_mem_Ioo_half_one ⟨hgt_half, hαI.1.1.2⟩])
            exact Or.inr ⟨⟨hgt_half, hαI.1.1.2⟩, hγ_eq ▸ hαI⟩
          · exact Or.inl (Or.inr ⟨⟨hgt_half, hαI.1.1.2⟩, hirr, k, by omega, hk_odd, hk0⟩)
      rcases Nat.eq_zero_or_pos n with rfl | hn1
      · rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · omega
        · exact h0_case m hm1 (hn.trans hm.symm) hn
      · have hm0 : m = 0 := (by omega); subst hm0
        rcases Nat.mod_two_eq_zero_or_one n with hn0 | hn1'
        · omega
        · exact h0_case n hn1' (hm.trans hn.symm) hm

/-- Countability of the left-half raw first-type union
$\bigcup_{\gamma > 0} (\mathcal{I}^{1,\mathrm{raw}}_{\gamma, \tau} \cap (0, 1/2))$. -/
theorem countable_rawIsolatedType1_union {τ : ℝ} (_hτ : 0 < τ) :
    (⋃ γ > (0 : ℝ), rawIsolatedType1 γ τ ∩ Ioo (0 : ℝ) (1 / 2)).Countable := by
  refine (countable_equalParityConvPosSet τ).mono ?_
  intro α hα; simp only [mem_iUnion, mem_inter_iff, exists_prop] at hα
  obtain ⟨γ, hγ, ⟨hαD, n, m, hpar, hn, hm⟩, hhalf⟩ := hα
  exact ⟨hαD.1, irrational_of_mem_diophantineSet hγ hαD, n, m, Or.inr hhalf.2, hpar,
    hn.trans hm.symm⟩

/-! ### Remark (k): Lebesgue measure zero of $\mathcal{D}_\tau$ -/
private abbrev cfCylState := ℕ × ℕ × ℕ × ℕ
private def cfCylInit : cfCylState := (1, 0, 0, 1)
private def cfCylStep (a : ℕ) (s : cfCylState) : cfCylState :=
  (s.2.2.1, s.2.2.2, a * s.2.2.1 + s.1, a * s.2.2.2 + s.2.1)
private noncomputable def cfCylInterval (s : cfCylState) : Set ℝ :=
  if (s.2.2.1 : ℝ) / s.2.2.2 < ((s.2.2.1 + s.1 : ℕ) : ℝ) / (s.2.2.2 + s.2.1 : ℕ) then
    Ioo ((s.2.2.1 : ℝ) / s.2.2.2) (((s.2.2.1 + s.1 : ℕ) : ℝ) / (s.2.2.2 + s.2.1 : ℕ))
  else Ioo (((s.2.2.1 + s.1 : ℕ) : ℝ) / (s.2.2.2 + s.2.1 : ℕ)) ((s.2.2.1 : ℝ) / s.2.2.2)
private noncomputable def cfCylLen (s : cfCylState) : ℝ :=
  1 / ((s.2.2.2 : ℝ) * ((s.2.2.2 : ℝ) + (s.2.1 : ℝ)))
private def cfCylList (M : ℕ) : ℕ → List cfCylState
  | 0 => [cfCylInit]
  | k + 1 => (cfCylList M k).flatMap fun s ↦ (List.range M).map fun a ↦ cfCylStep (a + 1) s
private lemma cfCyl_invariant_of_mem {M k : ℕ} {s : cfCylState} (hs : s ∈ cfCylList M k) :
    s.2.1 ≤ s.2.2.2 ∧ 1 ≤ s.2.2.2 ∧
      |(s.1 : ℤ) * (s.2.2.2 : ℤ) - (s.2.1 : ℤ) * (s.2.2.1 : ℤ)| = 1 := by
  induction k generalizing s with
  | zero => simp only [cfCylList, List.mem_singleton] at hs; subst hs; simp [cfCylInit]
  | succ k ih =>
    simp only [cfCylList, List.mem_flatMap, List.mem_map, List.mem_range] at hs
    obtain ⟨s₀, hs₀, a, _, rfl⟩ := hs; rcases ih hs₀ with ⟨hq_le, hq1, hdet⟩
    dsimp [cfCylStep]; refine ⟨by nlinarith, by nlinarith, ?_⟩
    have hrew : (s₀.2.2.1 : ℤ) * (((a : ℤ) + 1) * (s₀.2.2.2 : ℤ) + (s₀.2.1 : ℤ)) -
          (s₀.2.2.2 : ℤ) * (((a : ℤ) + 1) * (s₀.2.2.1 : ℤ) + (s₀.1 : ℤ)) =
        -((s₀.1 : ℤ) * (s₀.2.2.2 : ℤ) - (s₀.2.1 : ℤ) * (s₀.2.2.1 : ℤ)) := by ring
    rw [hrew, abs_neg]; exact hdet
private lemma volume_cfCylInterval {s : cfCylState} (hq1 : 1 ≤ s.2.2.2)
    (hdet : |(s.1 : ℤ) * (s.2.2.2 : ℤ) - (s.2.1 : ℤ) * (s.2.2.1 : ℤ)| = 1) :
    volume (cfCylInterval s) = ENNReal.ofReal (cfCylLen s) := by
  have hq_pos : (0 : ℝ) < s.2.2.2 := (by exact_mod_cast hq1)
  have hq'_pos : (0 : ℝ) < (s.2.2.2 : ℝ) + (s.2.1 : ℝ) := by positivity
  have hdetR : |(s.1 : ℝ) * (s.2.2.2 : ℝ) - (s.2.1 : ℝ) * (s.2.2.1 : ℝ)| = 1 :=
    (by exact_mod_cast hdet)
  have hdiff : (((s.2.2.1 + s.1 : ℕ) : ℝ) / (s.2.2.2 + s.2.1 : ℕ)) - ((s.2.2.1 : ℝ) / s.2.2.2) =
      ((s.1 : ℝ) * (s.2.2.2 : ℝ) - (s.2.1 : ℝ) * (s.2.2.1 : ℝ)) /
        ((s.2.2.2 : ℝ) * ((s.2.2.2 : ℝ) + (s.2.1 : ℝ))) := by
    push_cast; field_simp [hq_pos.ne', hq'_pos.ne']; ring
  have habs_diff : |(((s.2.2.1 + s.1 : ℕ) : ℝ) / (s.2.2.2 + s.2.1 : ℕ)) -
      ((s.2.2.1 : ℝ) / s.2.2.2)| = cfCylLen s := by
    rw [hdiff, abs_div, abs_of_pos (mul_pos hq_pos hq'_pos), hdetR]; rfl
  dsimp [cfCylInterval]; split_ifs with hlt
  · rw [Real.volume_Ioo, ← abs_of_pos (sub_pos.mpr hlt), habs_diff]
  · rw [Real.volume_Ioo, ← neg_sub, ← abs_of_nonpos (sub_nonpos.mpr (not_lt.mp hlt)), habs_diff]
private lemma sum_cfCylLen_step_le {s : cfCylState} (hq_le : s.2.1 ≤ s.2.2.2)
    (hq1 : 1 ≤ s.2.2.2) (M : ℕ) :
    ((List.range M).map fun a ↦ cfCylLen (cfCylStep (a + 1) s)).sum ≤
      cfCylLen s * (1 - 1 / ((M : ℝ) + 2)) := by
  have hq_pos : (0 : ℝ) < s.2.2.2 := (by exact_mod_cast hq1)
  have hq0_nonneg : (0 : ℝ) ≤ s.2.1 := Nat.cast_nonneg _
  have hq0_le : (s.2.1 : ℝ) ≤ s.2.2.2 := (by exact_mod_cast hq_le)
  let g : ℕ → ℝ := fun a ↦ 1 / ((a : ℝ) * (s.2.2.2 : ℝ) + (s.2.1 : ℝ))
  have htele : ((List.range M).map fun a ↦ cfCylLen (cfCylStep (a + 1) s)).sum =
      (1 / (s.2.2.2 : ℝ)) * (g 1 - g (M + 1)) := by
    induction M with
    | zero => simp [g]
    | succ N ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton]
      have hterm : cfCylLen (cfCylStep (N + 1) s) =
          (1 / (s.2.2.2 : ℝ)) * (g (N + 1) - g (N + 2)) := by
        dsimp [cfCylLen, cfCylStep, g]; push_cast; field_simp [hq_pos.ne',
          show ((N : ℝ) + 1) * (s.2.2.2 : ℝ) + (s.2.1 : ℝ) ≠ 0 by positivity,
          show ((N : ℝ) + 2) * (s.2.2.2 : ℝ) + (s.2.1 : ℝ) ≠ 0 by positivity]; ring
      rw [hterm]; ring
  rw [htele]; dsimp [g]; simp only [Nat.cast_one, one_mul]
  have hratio : 1 / ((M : ℝ) + 2) ≤
      ((s.2.2.2 : ℝ) + (s.2.1 : ℝ)) / (((M + 1 : ℕ) : ℝ) * (s.2.2.2 : ℝ) + (s.2.1 : ℝ)) := by
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hq0_nonneg, hq0_le]
  have hid : (1 / (s.2.2.2 : ℝ)) * (1 / ((s.2.2.2 : ℝ) + (s.2.1 : ℝ)) -
        1 / (((M + 1 : ℕ) : ℝ) * (s.2.2.2 : ℝ) + (s.2.1 : ℝ))) =
      cfCylLen s * (1 - ((s.2.2.2 : ℝ) + (s.2.1 : ℝ)) /
        (((M + 1 : ℕ) : ℝ) * (s.2.2.2 : ℝ) + (s.2.1 : ℝ))) := by
    dsimp [cfCylLen]; field_simp [hq_pos.ne', show (s.2.2.2 : ℝ) + (s.2.1 : ℝ) ≠ 0 by positivity,
      show ((M + 1 : ℕ) : ℝ) * (s.2.2.2 : ℝ) + (s.2.1 : ℝ) ≠ 0 by positivity]
  rw [hid]; exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [cfCylLen]; positivity)
private lemma sum_cfCylLen_cfCylList_le (M k : ℕ) :
    ((cfCylList M k).map cfCylLen).sum ≤ (1 - 1 / ((M : ℝ) + 2)) ^ k := by
  let r : ℝ := 1 - 1 / ((M : ℝ) + 2)
  have hr_nonneg : 0 ≤ r := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity))
  have hflat : ∀ (j : ℕ) (L : List cfCylState), (∀ s ∈ L, s ∈ cfCylList M j) →
      ((L.flatMap fun s ↦ (List.range M).map fun a ↦ cfCylStep (a + 1) s).map cfCylLen).sum ≤
        (L.map cfCylLen).sum * r := by
    intro j L; induction L with
    | nil => simp
    | cons s L ih =>
      intro hL; have hinv := cfCyl_invariant_of_mem (hL s List.mem_cons_self)
      have hstep := sum_cfCylLen_step_le hinv.1 hinv.2.1 M
      have htail := ih fun s' hs' ↦ hL s' (List.mem_cons_of_mem _ hs')
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
        Function.comp_def, List.map_cons, List.sum_cons] at hstep htail ⊢; linarith
  induction k with
  | zero => simp [cfCylList, cfCylInit, cfCylLen]
  | succ k ih =>
    calc ((cfCylList M (k + 1)).map cfCylLen).sum
        ≤ ((cfCylList M k).map cfCylLen).sum * r := hflat k (cfCylList M k) fun _ h ↦ h
      _ ≤ r ^ k * r := mul_le_mul_of_nonneg_right ih hr_nonneg
      _ = r ^ (k + 1) := (pow_succ r k).symm
private lemma num_convergent_nonneg_of_mem_Ioo {α : ℝ} (hirr : Irrational α)
    (hIoo : α ∈ Ioo (0 : ℝ) 1) (m : ℕ) : 0 ≤ (α.convergent m).num := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | j
    · simp [Real.convergent_zero, floor_eq_zero_of_mem_Ioo hIoo]
    · rw [num_convergent_one_of_mem_Ioo hirr hIoo]; exact zero_le_one
    · have hrec := num_convergent_succ_succ hirr j
      have ha : 1 ≤ partialQuotient α (j + 2) := (partialQuotient_succ_eq_floor hirr (j + 1)).2
      have h1 := ih j (by omega); have h2 := ih (j + 1) (by omega)
      nlinarith only [hrec, ha, h1, h2]
private lemma exists_mem_cfCylList_of_digits {α : ℝ} (hirr : Irrational α)
    (hIoo : α ∈ Ioo (0 : ℝ) 1) {M : ℕ} (hM : ∀ m : ℕ, partialQuotient α (m + 1) ≤ M) (k : ℕ) :
    (if k = 0 then 1 else (α.convergent (k - 1)).num.toNat,
     if k = 0 then 0 else (α.convergent (k - 1)).den,
     (α.convergent k).num.toNat, (α.convergent k).den) ∈ cfCylList M k := by
  induction k with
  | zero => simp [cfCylList, cfCylInit, Real.convergent_zero, floor_eq_zero_of_mem_Ioo hIoo]
  | succ m ih =>
    simp only [cfCylList, List.mem_flatMap, List.mem_map, List.mem_range]
    have ha1 : 1 ≤ partialQuotient α (m + 1) := (partialQuotient_succ_eq_floor hirr m).2
    have haM := hM m; refine ⟨_, ih, (partialQuotient α (m + 1)).toNat - 1, by omega, ?_⟩
    rw [show (partialQuotient α (m + 1)).toNat - 1 + 1 = (partialQuotient α (m + 1)).toNat by omega]
    simp only [cfCylStep, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    cases m with
    | zero =>
      simp only [↓reduceIte, Nat.zero_add, add_zero]
      have hden1 : (α.convergent 1).den = (partialQuotient α 1).toNat := by
        have hd := den_convergent_one_of_mem_Ioo hIoo
        rw [← partialQuotient_one_of_mem_Ioo hirr hIoo] at hd
        exact Nat.cast_injective
          (hd.trans (by exact_mod_cast (Int.toNat_of_nonneg (by linarith)).symm))
      rw [num_convergent_one_of_mem_Ioo hirr hIoo, hden1]
      simp [Real.convergent_zero, floor_eq_zero_of_mem_Ioo hIoo]
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hnum_j := Int.toNat_of_nonneg (num_convergent_nonneg_of_mem_Ioo hirr hIoo j)
      have hnum_j1 := Int.toNat_of_nonneg (num_convergent_nonneg_of_mem_Ioo hirr hIoo (j + 1))
      have hnum_j2 := Int.toNat_of_nonneg (num_convergent_nonneg_of_mem_Ioo hirr hIoo (j + 2))
      have hnum_nat : (α.convergent (j + 2)).num.toNat =
          (partialQuotient α (j + 2)).toNat * (α.convergent (j + 1)).num.toNat +
            (α.convergent j).num.toNat := by
        have ha1' : 1 ≤ partialQuotient α (j + 2) := (partialQuotient_succ_eq_floor hirr (j + 1)).2
        have ha_cast : ((partialQuotient α (j + 2)).toNat : ℤ) = partialQuotient α (j + 2) :=
          Int.toNat_of_nonneg (by linarith)
        exact (Nat.cast_injective (R := ℤ)) (by
          push_cast; rw [hnum_j, hnum_j1, hnum_j2, ha_cast]; exact num_convergent_succ_succ hirr j)
      rw [den_convergent_succ_succ_nat hirr j, hnum_nat]
private lemma mem_ite_Ioo_of_between {x a b : ℝ} (h : (a < x ∧ x < b) ∨ (b < x ∧ x < a)) :
    x ∈ if a < b then Ioo a b else Ioo b a := by
  rcases h with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (ha.trans hb) h]; exact ⟨ha, hb⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hb.trans ha) (not_lt.mpr h.le)]; exact ⟨hb, ha⟩
private lemma mem_cfCylInterval_convergent {α : ℝ} (hirr : Irrational α)
    (hIoo : α ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    α ∈ cfCylInterval
      (if k = 0 then 1 else (α.convergent (k - 1)).num.toNat,
       if k = 0 then 0 else (α.convergent (k - 1)).den,
       (α.convergent k).num.toNat, (α.convergent k).den) := by
  cases k with
  | zero =>
    simp [cfCylInterval, Real.convergent_zero, floor_eq_zero_of_mem_Ioo hIoo, hIoo.1, hIoo.2]
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hnum_j : (((α.convergent j).num.toNat : ℕ) : ℝ) = ((α.convergent j).num : ℝ) :=
      (by exact_mod_cast Int.toNat_of_nonneg (num_convergent_nonneg_of_mem_Ioo hirr hIoo j))
    have hnum_j1 : (((α.convergent (j + 1)).num.toNat : ℕ) : ℝ) =
        ((α.convergent (j + 1)).num : ℝ) :=
      (by exact_mod_cast Int.toNat_of_nonneg (num_convergent_nonneg_of_mem_Ioo hirr hIoo (j + 1)))
    have hq1_pos := convergent_den_pos α (j + 1)
    have hs_j := sign_convergent_err_of_mem_Ioo hirr hIoo j
    have hs_j1 := sign_convergent_err_of_mem_Ioo hirr hIoo (j + 1)
    have herr_lt := Real.abs_den_convergent_succ_mul_sub_num_lt (hirr.not_of_terminatedAt j)
    rw [cfCylInterval]; simp only [Nat.cast_add]; rw [hnum_j, hnum_j1]
    refine mem_ite_Ioo_of_between ?_
    rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
    · rw [neg_one_pow_eq_one_of_mod_two_eq_zero hj0, one_mul] at hs_j
      rw [neg_one_pow_eq_neg_one_of_mod_two_eq_one (by omega), neg_one_mul] at hs_j1
      exact Or.inr ⟨(div_lt_iff₀ (by positivity)).mpr (by linarith [hs_j.1, hs_j1.1, herr_lt]),
        (lt_div_iff₀ hq1_pos).mpr (by linarith [hs_j1.1, hs_j1.2])⟩
    · rw [neg_one_pow_eq_neg_one_of_mod_two_eq_one hj1, neg_one_mul] at hs_j
      rw [neg_one_pow_eq_one_of_mod_two_eq_zero (by omega), one_mul] at hs_j1
      exact Or.inl ⟨(div_lt_iff₀ hq1_pos).mpr (by linarith [hs_j1.1, hs_j1.2]),
        (lt_div_iff₀ (by positivity)).mpr (by linarith [hs_j.1, hs_j1.1, herr_lt])⟩
/-- **Remark (k)**: for every $\tau \ge 1$, $\mathcal{D}_\tau$ has Lebesgue measure zero. -/
theorem volume_exactDiophantineSet_eq_zero {τ : ℝ} (hτ : 1 ≤ τ) :
    volume (exactDiophantineSet τ) = 0 := by
  rcases eq_or_lt_of_le hτ with rfl | hgt
  · have hsub : exactDiophantineSet 1 ⊆
        ⋃ M : ℕ, ⋂ k : ℕ, ⋃ s ∈ cfCylList M k, cfCylInterval s := by
      intro α hα; have hα1 := (mem_exactDiophantineSet.mp hα).1
      have hirr := irrational_of_mem_diophantineSetTau hα1
      have hIoo := (mem_diophantineSetTau_iff_gammaVal_pos.mp hα1).1
      obtain ⟨γ, hγ, hαD⟩ := mem_diophantineSetTau.mp hα1; let M : ℕ := ⌊1 / γ⌋.toNat + 1
      have hM : ∀ m : ℕ, partialQuotient α (m + 1) ≤ (M : ℤ) := by
        intro m; have ha_le_inv : (partialQuotient α (m + 1) : ℝ) ≤ 1 / γ := by
          rcases m with _ | j
          · simp only [zero_add]; have hb := hαD.2 1 le_rfl
            simp only [Nat.cast_one, Real.one_rpow, div_one, one_mul] at hb
            have hdist_le : Real.distInt α ≤ α :=
              (by simpa [abs_of_pos hIoo.1] using Real.distInt_le_abs_sub_int α 0)
            have ha_pos : (0 : ℝ) < partialQuotient α 1 := by
              have : (1 : ℝ) ≤ partialQuotient α 1 :=
                (by exact_mod_cast (partialQuotient_succ_eq_floor hirr 0).2); linarith
            have ha_le : (partialQuotient α 1 : ℝ) ≤ α⁻¹ :=
              (by rw [partialQuotient_one_of_mem_Ioo hirr hIoo]; exact Int.floor_le _)
            have h3 : α * (partialQuotient α 1 : ℝ) ≤ 1 := by
              rw [← le_div_iff₀ ha_pos]
              simpa [one_div] using (le_inv_comm₀ hIoo.1 ha_pos).mpr ha_le
            rw [le_div_iff₀ hγ]; nlinarith only [hb, hdist_le, ha_pos, h3]
          · have hqm_pos := convergent_den_pos α (j + 1)
            have hconv := gammaConv_eq_rpow_div hirr 1 (Or.inl (by omega : 1 ≤ j + 1))
            have hle_g := (mem_diophantineSet_iff_le_gammaVal.mp hαD).2.trans
              (gammaVal_le α 1 (α.convergent (j + 1)).pos)
            rw [← gammaConv_def, hconv, Real.rpow_one] at hle_g
            have hpB : 0 ≤ ((of α).contsAux (j + 1)).b := zero_le_of_contsAux_b
            obtain ⟨_, _, _, _, _, _, hcq_gt1⟩ := exists_stream_completeQuotient hirr (j + 1)
            rw [le_div_iff₀ (by positivity), show j + 1 + 1 = j + 2 by omega] at hle_g
            have ha_le_cq : (partialQuotient α (j + 2) : ℝ) < completeQuotient α (j + 2) := by
              rw [completeQuotient_eq_add_inv hirr (j + 2)]
              obtain ⟨_, _, _, _, _, _, hcq3⟩ := exists_stream_completeQuotient hirr (j + 2)
              linarith [inv_pos.mpr (zero_lt_one.trans hcq3)]
            have hdiff_pos : 0 < γ * ((completeQuotient α (j + 2) - partialQuotient α (j + 2)) *
                ((α.convergent (j + 1)).den : ℝ)) :=
              mul_pos hγ (mul_pos (sub_pos.mpr ha_le_cq) hqm_pos)
            rw [show j + 1 + 1 = j + 2 by omega, le_div_iff₀ hγ]
            by_contra! ha_gt; have := mul_lt_mul_of_pos_right ha_gt hqm_pos
            have hb_nn : 0 ≤ γ * ((of α).contsAux (j + 1)).b := mul_nonneg hγ.le hpB
            ring_nf at hle_g this hdiff_pos hb_nn; linarith
        have hfl := Int.le_floor.mpr ha_le_inv; have htoNat := Int.self_le_toNat ⌊1 / γ⌋
        dsimp [M]; omega
      exact mem_iUnion.mpr ⟨M, mem_iInter.mpr fun k ↦ mem_iUnion.mpr ⟨_, mem_iUnion.mpr
        ⟨exists_mem_cfCylList_of_digits hirr hIoo hM k, mem_cfCylInterval_convergent hirr hIoo k⟩⟩⟩
    refine measure_mono_null hsub (measure_iUnion_null fun M ↦ ?_)
    let r : ℝ := 1 - 1 / ((M : ℝ) + 2)
    have hlist_vol : ∀ (k : ℕ) (L : List cfCylState), (∀ s ∈ L, s ∈ cfCylList M k) →
        volume (⋃ s ∈ L, cfCylInterval s) ≤ ENNReal.ofReal (L.map cfCylLen).sum := by
      intro k L; induction L with
      | nil => simp
      | cons s L ih =>
        intro hL; have hinv := cfCyl_invariant_of_mem (hL s List.mem_cons_self)
        have hL' : ∀ s' ∈ L, s' ∈ cfCylList M k := fun s' hs' ↦ hL s' (List.mem_cons_of_mem _ hs')
        rw [show (⋃ s' ∈ (s :: L), cfCylInterval s') =
              cfCylInterval s ∪ ⋃ s' ∈ L, cfCylInterval s' by simp,
            List.map_cons, List.sum_cons, ENNReal.ofReal_add (by dsimp [cfCylLen]; positivity)
              (List.sum_nonneg fun x hx ↦ by
                obtain ⟨s', _, rfl⟩ := List.mem_map.mp hx; dsimp [cfCylLen]; positivity)]
        exact (measure_union_le _ _).trans
          (add_le_add ((volume_cfCylInterval hinv.2.1 hinv.2.2).le) (ih hL'))
    have hvol_le : ∀ k : ℕ,
        volume (⋂ j : ℕ, ⋃ s ∈ cfCylList M j, cfCylInterval s) ≤ ENNReal.ofReal (r ^ k) :=
      fun k ↦ (measure_mono (iInter_subset _ k)).trans ((hlist_vol k _ fun _ h ↦ h).trans
        (ENNReal.ofReal_le_ofReal (sum_cfCylLen_cfCylList_le M k)))
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (r ^ k)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by positivity)))
          (sub_lt_self 1 (by positivity)))
    exact le_antisymm (ge_of_tendsto' htend hvol_le) bot_le
  · refine measure_mono_null (s := exactDiophantineSet τ)
      (t := {α : ℝ | TauCeti.minimalTypeIndex α ≠ 0}) (fun α hα h0 ↦ ?_)
      TauCeti.ae_minimalTypeIndex_eq_zero
    rw [mem_exactDiophantineSet] at hα
    have hIoo : α ∈ Ioo (0 : ℝ) 1 := (mem_diophantineSetTau_iff_gammaVal_pos.mp hα.1).1
    have hle : ENNReal.ofReal ((τ - 1) / 2) ≤ TauCeti.minimalTypeIndex α := by
      rw [TauCeti.le_minimalTypeIndex_iff]; intro ν hDT
      refine ENNReal.ofReal_le_ofReal ?_; by_contra! hlt
      have hDT' := hDT.mono hlt.le
      have hmem : α ∈ diophantineSetTau ((τ - 1) / 2 + 1) := by
        rw [mem_diophantineSetTau, TauCeti.diophantineType_iff_exists_int_mul_sub_ge] at *
        obtain ⟨K, hK, hb⟩ := hDT'; refine ⟨K, hK, hIoo, fun q hq ↦ ?_⟩
        have h1 := hb (round ((q : ℝ) * α)) (q : ℤ) (Int.natCast_ne_zero.mpr (by omega))
        rw [Int.cast_natCast, abs_of_pos (Nat.cast_pos.mpr (by omega)), ← Real.distInt_def] at h1
        exact (by congr 2; ring :
          K / (q : ℝ) ^ ((τ - 1) / 2 + 1) = K / (q : ℝ) ^ (1 + (τ - 1) / 2)).trans_le h1
      have hle_τ := tauVal_le_of_gammaVal_pos (by linarith)
        (mem_diophantineSetTau_iff_gammaVal_pos.mp hmem).2; linarith [hα.2]
    rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hle; linarith

/-! ### Remarks (m), (n), and (o) -/
private lemma distInt_natCast_mul_le (k : ℕ) (y : ℝ) :
    Real.distInt ((k : ℝ) * y) ≤ (k : ℝ) * Real.distInt y := by
  conv_rhs => rw [Real.distInt_def]
  calc Real.distInt ((k : ℝ) * y)
      ≤ |(k : ℝ) * y - ((k : ℤ) * round y : ℤ)| := Real.distInt_le_abs_sub_int _ _
    _ = (k : ℝ) * |y - round y| := by
        rw [Int.cast_mul, Int.cast_natCast, ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]

/-- **Remark (m)** (first part): for $\tau \ge 1$, $\alpha \in (0, 1)$, and $r \in \mathbb{Q}$,
$\alpha \in D_\tau \iff \{\alpha + r\} \in D_\tau$. -/
theorem mem_diophantineSetTau_fract_add_rat_iff {τ α : ℝ} (_hτ : 1 ≤ τ)
    (hα : α ∈ Ioo (0 : ℝ) 1) (r : ℚ) :
    Int.fract (α + (r : ℝ)) ∈ diophantineSetTau τ ↔ α ∈ diophantineSetTau τ := by
  have hdir : ∀ (x : ℝ) (s : ℚ), x ∈ diophantineSetTau τ →
      Int.fract (x + (s : ℝ)) ∈ diophantineSetTau τ := by
    intro x s hx; have hirr_xs := (irrational_of_mem_diophantineSetTau hx).add_ratCast s
    have hfr_pos : 0 < Int.fract (x + (s : ℝ)) :=
      (Int.fract_nonneg _).lt_of_ne' fun h0 ↦ hirr_xs.ne_int ⌊x + (s : ℝ)⌋ (sub_eq_zero.mp h0)
    obtain ⟨γ, hγ, hxD⟩ := mem_diophantineSetTau.mp hx
    have hq₀_pos : (0 : ℝ) < s.den := Nat.cast_pos.mpr s.den_pos
    refine mem_diophantineSetTau.mpr ⟨γ / (s.den : ℝ) ^ (τ + 1),
      div_pos hγ (Real.rpow_pos_of_pos hq₀_pos _), ⟨hfr_pos, Int.fract_lt_one _⟩, fun q hq ↦ ?_⟩
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq; set m : ℤ := ⌊x + (s : ℝ)⌋
    have hheq : (s.den : ℝ) * ((q : ℝ) * Int.fract (x + (s : ℝ))) =
        ((q * s.den : ℕ) : ℝ) * x + ((q : ℤ) * s.num - (q : ℤ) * (s.den : ℤ) * m : ℤ) := by
      have hfr : Int.fract (x + (s : ℝ)) = x + (s.num : ℝ) / (s.den : ℝ) - (m : ℝ) := by
        dsimp [m]; rw [Int.fract, Rat.cast_def]
      rw [hfr]; push_cast; field_simp [hq₀_pos.ne']; ring
    have hdist_le : Real.distInt (((q * s.den : ℕ) : ℝ) * x) ≤
        (s.den : ℝ) * Real.distInt ((q : ℝ) * Int.fract (x + (s : ℝ))) := by
      have h1 := distInt_natCast_mul_le s.den ((q : ℝ) * Int.fract (x + (s : ℝ)))
      rwa [hheq, Real.distInt_add_intCast] at h1
    have hb := hxD.2 (q * s.den) (Nat.mul_pos hq s.den_pos); push_cast at hdist_le hb
    rw [Real.mul_rpow hq_pos.le hq₀_pos.le] at hb
    rw [Real.rpow_add_one hq₀_pos.ne' τ, div_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hb
    nlinarith only [hb, hdist_le, mul_nonneg (Real.rpow_nonneg hq_pos.le τ)
      (Real.rpow_nonneg hq₀_pos.le τ), hq₀_pos]
  refine ⟨fun h ↦ ?_, hdir α r⟩
  have hback := hdir (Int.fract (α + (r : ℝ))) (-r) h
  have heq : Int.fract (Int.fract (α + (r : ℝ)) + ((-r : ℚ) : ℝ)) = α := by
    have hsub : Int.fract (α + (r : ℝ)) + ((-r : ℚ) : ℝ) = α + ((-⌊α + (r : ℝ)⌋ : ℤ) : ℝ) := by
      rw [Int.fract, Rat.cast_neg]; push_cast; ring
    rw [hsub, Int.fract_add_intCast, fract_eq_self_of_mem_Ioo hα]
  rwa [heq] at hback

/-- **Remark (m)** (second part): for $\tau \ge 1$, $\alpha \in (0, 1)$, and $r \in \mathbb{Q}$,
$\alpha \in \mathcal{D}_\tau \iff \{\alpha + r\} \in \mathcal{D}_\tau$. -/
theorem mem_exactDiophantineSet_fract_add_rat_iff {τ α : ℝ} (hτ : 1 ≤ τ)
    (hα : α ∈ Ioo (0 : ℝ) 1) (r : ℚ) :
    Int.fract (α + (r : ℝ)) ∈ exactDiophantineSet τ ↔ α ∈ exactDiophantineSet τ := by
  have htau_eq : tauVal (Int.fract (α + (r : ℝ))) = tauVal α := by
    rw [tauVal_def, tauVal_def]; congr 1; ext t; simp only [mem_ofPred_eq]
    refine and_congr_right fun ht1 ↦ ?_; by_cases hirr : Irrational α
    · have hfr_mem : Int.fract (α + (r : ℝ)) ∈ Ioo (0 : ℝ) 1 :=
        ⟨(Int.fract_nonneg _).lt_of_ne' fun h0 ↦
          (hirr.add_ratCast r).ne_int ⌊α + (r : ℝ)⌋ (sub_eq_zero.mp h0), Int.fract_lt_one _⟩
      have hmem_iff := mem_diophantineSetTau_fract_add_rat_iff ht1 hα r
      rw [mem_diophantineSetTau_iff_gammaVal_pos,
        mem_diophantineSetTau_iff_gammaVal_pos] at hmem_iff
      simpa [hα, hfr_mem] using hmem_iff
    · obtain ⟨q, rfl⟩ := not_not.mp hirr
      have h0_right : ¬0 < gammaVal (q : ℝ) t := fun hpos ↦ q.not_irrational
        (irrational_of_mem_diophantineSetTau
          (mem_diophantineSetTau_iff_gammaVal_pos.mpr ⟨hα, hpos⟩))
      have h0_left : ¬0 < gammaVal (Int.fract ((q : ℝ) + (r : ℝ))) t := by
        have hrat : (q : ℝ) + (r : ℝ) = ((q + r : ℚ) : ℝ) := (by push_cast; rfl); rw [hrat]
        intro hpos; by_cases hfr0 : Int.fract (((q + r : ℚ) : ℝ)) = 0
        · rw [hfr0] at hpos; have hg0 : gammaVal 0 t ≤ 0 := (by simpa using gammaVal_le 0 t le_rfl)
          linarith
        · have hmem := mem_diophantineSetTau_iff_gammaVal_pos.mpr
            ⟨⟨(Int.fract_nonneg _).lt_of_ne' hfr0, Int.fract_lt_one _⟩, hpos⟩
          have hrat_fr : (((q + r - ⌊(((q + r : ℚ) : ℝ))⌋ : ℚ) : ℝ)) =
              Int.fract (((q + r : ℚ) : ℝ)) := by rw [Int.fract]; push_cast; ring
          exact (irrational_of_mem_diophantineSetTau hmem).ne_rat _ hrat_fr.symm
      exact iff_of_false h0_left h0_right
  rw [mem_exactDiophantineSet, mem_exactDiophantineSet,
    mem_diophantineSetTau_fract_add_rat_iff hτ hα r, htau_eq]
/-- **Remark (n)**: if $\alpha \in D$ with $\alpha < 1/2$, $\tau(\alpha) < \tau$, and
$\gamma_-(\alpha, \tau) = \gamma_+(\alpha, \tau)$, then $\alpha \in \mathcal{I}^1_\tau$. -/
theorem mem_isolatedType1Tau_of_gammaEven_eq_gammaOdd {α τ : ℝ} (hα : α ∈ diophantineNumbers)
    (hα_half : α < 1 / 2) (hlt : tauVal α < τ) (heq : gammaEven α τ = gammaOdd α τ) :
    α ∈ isolatedType1Tau τ := by
  have hIoo : α ∈ Ioo (0 : ℝ) 1 :=
    let ⟨_, _, hmem₀⟩ := mem_diophantineNumbers.mp hα
    (mem_diophantineSetTau_iff_gammaVal_pos.mp hmem₀).1
  have hpos := gammaVal_pos_of_tauVal_lt hα hlt
  have hαD : α ∈ diophantineSet (gammaVal α τ) τ :=
    mem_diophantineSet_iff_le_gammaVal.mpr ⟨hIoo, le_rfl⟩
  have hmin := gammaVal_eq_min_gammaEven_gammaOdd (irrational_of_mem_diophantineNumbers hα)
    (τ := τ) (by linarith [one_le_tauVal hα])
  rw [heq, min_self] at hmin; have htend := tendsto_gammaConv_atTop_of_tauVal_lt hα hlt
  obtain ⟨k₁, hk₁⟩ := exists_attain_nat_of_tendsto_atTop
    (htend.comp (StrictMono.tendsto_atTop (φ := fun m : ℕ ↦ 2 * m) fun _ _ h ↦ by dsimp; omega))
  obtain ⟨k₂, hk₂⟩ := exists_attain_nat_of_tendsto_atTop
    (htend.comp (StrictMono.tendsto_atTop (φ := fun m : ℕ ↦ 2 * m + 1) fun _ _ h ↦ by dsimp; omega))
  have hk₁' : gammaConv α τ (2 * k₁) = gammaVal α τ :=
    (hk₁ : gammaConv α τ (2 * k₁) = gammaEven α τ).trans (hmin.trans heq.symm).symm
  have hk₂' : gammaConv α τ (2 * k₂ + 1) = gammaVal α τ :=
    (hk₂ : gammaConv α τ (2 * k₂ + 1) = gammaOdd α τ).trans hmin.symm
  exact mem_iUnion.mpr ⟨gammaVal α τ, mem_iUnion.mpr ⟨hpos,
    mem_isolatedType1_of_gammaConv_eq hpos hαD (by omega) (Or.inr hα_half) hk₁' hk₂'⟩⟩
/-- **Remark (o)**: for $\tau \ge 1$ and irrational $\alpha \in (0, 1)$,
$\alpha \in D_\tau \iff q_{n+1} = O(q_n^\tau)$. -/
theorem mem_diophantineSetTau_iff_den_convergent_bigO {τ α : ℝ} (hτ : 1 ≤ τ)
    (hIoo : α ∈ Ioo (0 : ℝ) 1) (hirr : Irrational α) :
    α ∈ diophantineSetTau τ ↔
      ∃ C > (0 : ℝ), ∀ n : ℕ,
        ((α.convergent (n + 1)).den : ℝ) ≤ C * ((α.convergent n).den : ℝ) ^ τ := by
  rw [mem_diophantineSetTau_iff_gammaVal_pos, gammaVal_eq_iInf_gammaConv hirr (by linarith)]
  constructor
  · rintro ⟨_, hpos⟩; set g := ⨅ n : ℕ, gammaConv α τ n
    let C : ℝ := max g⁻¹ ((α.convergent 1).den : ℝ)
    refine ⟨C, lt_of_lt_of_le (inv_pos.mpr hpos) (le_max_left _ _), fun n ↦ ?_⟩
    cases n with
    | zero => simp only [zero_add, Real.convergent_zero, Rat.den_intCast, Nat.cast_one,
        Real.one_rpow, mul_one]; exact le_max_right _ _
    | succ m =>
      have hgn : g ≤ gammaConv α τ (m + 1) :=
        ciInf_le ⟨0, forall_mem_range.mpr (gammaConv_nonneg α τ)⟩ (m + 1)
      have hinv := inv_gammaConv_eq hirr τ (Or.inl (by omega : 1 ≤ m + 1))
      have hqτ_pos : 0 < ((α.convergent (m + 1)).den : ℝ) ^ τ :=
        Real.rpow_pos_of_pos (convergent_den_pos α (m + 1)) _
      obtain ⟨_, _, _, _, _, _, hcq_pos⟩ := exists_stream_completeQuotient hirr (m + 2)
      have hterm2_nonneg : 0 ≤ 1 / (completeQuotient α (m + 3) *
          ((α.convergent (m + 1)).den : ℝ) ^ (τ - 1)) := by positivity
      have hdiv_le : ((α.convergent (m + 2)).den : ℝ) / ((α.convergent (m + 1)).den : ℝ) ^ τ ≤ C :=
        (by linarith [inv_anti₀ hpos hgn] :
          ((α.convergent (m + 2)).den : ℝ) / ((α.convergent (m + 1)).den : ℝ) ^ τ ≤ g⁻¹).trans
          (le_max_left _ _)
      rwa [div_le_iff₀ hqτ_pos] at hdiv_le
  · rintro ⟨C, hC, hbig⟩; have hg0_pos := gammaConv_pos_of_irrational hirr τ 0
    have hC1_pos : (0 : ℝ) < C + 1 := by linarith
    refine ⟨hIoo, lt_of_lt_of_le (lt_min hg0_pos (inv_pos.mpr hC1_pos)) (le_ciInf fun n ↦ ?_)⟩
    cases n with
    | zero => exact min_le_left _ _
    | succ m =>
      have hq1 := one_le_convergent_den α (m + 1)
      have hqτ_pos : 0 < ((α.convergent (m + 1)).den : ℝ) ^ τ :=
        Real.rpow_pos_of_pos (convergent_den_pos α (m + 1)) _
      obtain ⟨_, _, _, _, _, _, hcq_gt1⟩ := exists_stream_completeQuotient hirr (m + 2)
      have hconv_pos := gammaConv_pos_of_irrational hirr τ (m + 1)
      have hinv := inv_gammaConv_eq hirr τ (Or.inl (by omega : 1 ≤ m + 1))
      have hterm1 : ((α.convergent (m + 2)).den : ℝ) / ((α.convergent (m + 1)).den : ℝ) ^ τ ≤ C :=
        (div_le_iff₀ hqτ_pos).mpr (hbig (m + 1))
      have hprod_ge1 : 1 ≤ completeQuotient α (m + 3) *
          ((α.convergent (m + 1)).den : ℝ) ^ (τ - 1) :=
        one_le_mul_of_one_le_of_one_le hcq_gt1.le (Real.one_le_rpow hq1 (sub_nonneg.mpr hτ))
      have hterm2 : 1 / (completeQuotient α (m + 3) *
          ((α.convergent (m + 1)).den : ℝ) ^ (τ - 1)) ≤ 1 :=
        div_le_one_of_le₀ hprod_ge1 (zero_le_one.trans hprod_ge1)
      exact (min_le_right _ _).trans ((inv_le_comm₀ hC1_pos hconv_pos).mpr (by linarith))

/-! ### Bridges to `TauCeti.DiophantineType` and `TauCeti.irrationalityExponent` -/
/-- Integer linear-form equivalence for `diophantineSetReal`. -/
theorem mem_diophantineSetReal_iff_forall_int (γ τ α : ℝ) :
    α ∈ diophantineSetReal γ τ ↔ ∀ p q : ℤ, q ≠ 0 → γ / |(q : ℝ)| ^ τ ≤ |(q : ℝ) * α - p| := by
  rw [mem_diophantineSetReal]; constructor
  · intro h p q hq; rcases lt_or_gt_of_ne hq with hqneg | hqpos
    · lift -q to ℕ using (neg_pos.mpr hqneg).le with n hn
      have hqn : q = -(n : ℤ) := (by omega); have habs : |(q : ℝ)| = (n : ℝ) := (by rw [hqn]; simp)
      rw [habs]; refine (h n (by omega)).trans ((Real.distInt_le_abs_sub_int _ (-p)).trans_eq ?_)
      rw [← abs_neg]; congr 1; rw [hqn]; push_cast; ring
    · lift q to ℕ using hqpos.le with n hn
      have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := (by simp)
      rw [habs, Int.cast_natCast]; exact (h n (by omega)).trans (Real.distInt_le_abs_sub_int _ p)
  · intro h n hn
    have hbound := h (round ((n : ℝ) * α)) (n : ℤ) (Int.natCast_ne_zero.mpr (by omega))
    rwa [Int.cast_natCast, abs_of_pos (Nat.cast_pos.mpr (by omega)), ← Real.distInt_def] at hbound
/-- Bridge between $\bigcup_{\gamma > 0} D^{\mathbb{R}}_{\gamma, \tau}$ and
`TauCeti.DiophantineType (τ - 1)`. -/
theorem mem_diophantineSetReal_iff_diophantineType (τ α : ℝ) :
    (∃ γ > (0 : ℝ), α ∈ diophantineSetReal γ τ) ↔ TauCeti.DiophantineType (τ - 1) α := by
  rw [TauCeti.diophantineType_iff_exists_int_mul_sub_ge]
  simp only [mem_diophantineSetReal_iff_forall_int, add_sub_cancel]
/-- Bridge between `diophantineSetTau τ` and `TauCeti.DiophantineType (τ - 1)`. -/
theorem mem_diophantineSetTau_iff_diophantineType (τ α : ℝ) :
    α ∈ diophantineSetTau τ ↔ α ∈ Ioo (0 : ℝ) 1 ∧ TauCeti.DiophantineType (τ - 1) α := by
  rw [← mem_diophantineSetReal_iff_diophantineType, mem_diophantineSetTau]
  exact ⟨fun ⟨γ, hγ, hIoo, hb⟩ ↦ ⟨hIoo, γ, hγ, hb⟩, fun ⟨hIoo, γ, hγ, hb⟩ ↦ ⟨γ, hγ, hIoo, hb⟩⟩
/-- Bridge between $\tau(\alpha)$ and `TauCeti.irrationalityExponent α`:
for every $\alpha \in D$, $\mathrm{ofReal}(\tau(\alpha) + 1) = \mu(\alpha)$. -/
theorem tauVal_add_one_eq_irrationalityExponent {α : ℝ} (hα : α ∈ diophantineNumbers) :
    ENNReal.ofReal (tauVal α + 1) = TauCeti.irrationalityExponent α := by
  have hirr := irrational_of_mem_diophantineNumbers hα; have h1_le := one_le_tauVal hα
  have hIoo : α ∈ Ioo (0 : ℝ) 1 :=
    let ⟨_, _, hmem₀⟩ := mem_diophantineNumbers.mp hα
    (mem_diophantineSetTau_iff_gammaVal_pos.mp hmem₀).1
  have hmin : TauCeti.minimalTypeIndex α = ENNReal.ofReal (tauVal α - 1) := by
    refine le_antisymm ?_ ?_
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
      have hDT : TauCeti.DiophantineType (tauVal α + (ε : ℝ) - 1) α :=
        ((mem_diophantineSetTau_iff_diophantineType _ α).mp
          (mem_diophantineSetTau_iff_gammaVal_pos.mpr
            ⟨hIoo, gammaVal_pos_of_tauVal_lt hα (lt_add_of_pos_right _ hεR)⟩)).2
      calc TauCeti.minimalTypeIndex α ≤ ENNReal.ofReal (tauVal α + (ε : ℝ) - 1) :=
            TauCeti.minimalTypeIndex_le_of_diophantineType hDT
        _ = ENNReal.ofReal (tauVal α - 1) + (ε : ℝ≥0∞) := by
            rw [show tauVal α + (ε : ℝ) - 1 = (tauVal α - 1) + (ε : ℝ) by ring,
              ENNReal.ofReal_add (sub_nonneg.mpr h1_le) hεR.le, ENNReal.ofReal_coe_nnreal]
    · rw [TauCeti.le_minimalTypeIndex_iff]; intro ν hDT
      have hmem : α ∈ diophantineSetTau (ν + 1) :=
        (mem_diophantineSetTau_iff_diophantineType (ν + 1) α).mpr
          ⟨hIoo, by simpa [add_sub_cancel_right] using hDT⟩
      have hle := tauVal_le_of_gammaVal_pos (by linarith [hDT.nonneg] : 1 ≤ ν + 1)
        (mem_diophantineSetTau_iff_gammaVal_pos.mp hmem).2
      exact ENNReal.ofReal_le_ofReal (by linarith)
  rw [TauCeti.minimalTypeIndex_eq_irrationalityExponent_sub_two hirr] at hmin
  calc ENNReal.ofReal (tauVal α + 1) = ENNReal.ofReal (tauVal α - 1) + ENNReal.ofReal 2 := by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr h1_le) zero_le_two]; congr 1; ring
    _ = (TauCeti.irrationalityExponent α - 2) + 2 := by rw [hmin, ENNReal.ofReal_ofNat]
    _ = TauCeti.irrationalityExponent α :=
        tsub_add_cancel_of_le ((TauCeti.two_le_irrationalityExponent_iff α).mpr hirr)
/-! ### Symmetry under $\alpha \mapsto 1 - \alpha$ -/
private lemma one_sub_rat_eq_div (r : ℚ) :
    1 - r = (((r.den : ℤ) - r.num : ℤ) : ℚ) / (((r.den : ℤ) : ℚ)) := by
  have hd : (((r.den : ℤ) : ℚ)) ≠ 0 := Int.cast_ne_zero.mpr (Int.natCast_ne_zero.mpr r.den_pos.ne')
  rw [eq_div_iff hd, sub_mul, one_mul, Int.cast_natCast, mul_comm r, Rat.den_mul_eq_num]
  push_cast; ring
private lemma coprime_den_sub_num (r : ℚ) :
    Nat.Coprime ((r.den : ℤ) - r.num).natAbs (r.den : ℤ).natAbs := by
  rw [← Int.isCoprime_iff_nat_coprime]
  obtain ⟨u, v, huv⟩ := (@Int.isCoprime_iff_nat_coprime (r.den : ℤ) r.num).mpr
    (by rw [Int.natAbs_natCast]; exact r.reduced.symm)
  exact ⟨-v, u + v, by linear_combination huv⟩
private lemma den_one_sub_rat (r : ℚ) : (1 - r).den = r.den := by
  simpa [one_sub_rat_eq_div] using
    Rat.den_div_eq_of_coprime (Int.natCast_pos.mpr r.den_pos) (coprime_den_sub_num r)
private lemma num_one_sub_rat (r : ℚ) : (1 - r).num = (r.den : ℤ) - r.num := by
  simpa [one_sub_rat_eq_div] using
    Rat.num_div_eq_of_coprime (Int.natCast_pos.mpr r.den_pos) (coprime_den_sub_num r)
private lemma rat_eq_one_sub_of_den_num {r s : ℚ}
    (hden : (r.den : ℤ) = s.den) (hnum : r.num = (s.den : ℤ) - s.num) : r = 1 - s := by
  apply Rat.cast_injective (α := ℝ)
  have hs_ne : (s.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_pos.ne'
  rw [Rat.cast_def, Rat.cast_sub, Rat.cast_one, Rat.cast_def,
    (by exact_mod_cast hden : (r.den : ℝ) = s.den),
    (by exact_mod_cast hnum : (r.num : ℝ) = (s.den : ℝ) - s.num)]; field_simp [hs_ne]
private lemma convergent_one_sub_succ {α : ℝ} (hIoo : α ∈ Ioo (0 : ℝ) (1 / 2))
    (hirr : Irrational α) (k : ℕ) : (1 - α).convergent (k + 1) = 1 - α.convergent k := by
  have hα01 : α ∈ Ioo (0 : ℝ) 1 := ⟨hIoo.1, by linarith [hIoo.2]⟩
  have h1α01 : 1 - α ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hIoo.2], by linarith [hIoo.1]⟩
  have hirr1 : Irrational (1 - α) := by convert hirr.neg.ratCast_add 1 using 1; push_cast; ring
  have ha1_eq := partialQuotient_one_of_mem_Ioo hirr hα01
  have ha1_ge2 : 2 ≤ partialQuotient α 1 := by
    rw [ha1_eq]; exact Int.le_floor.mpr
      (by exact_mod_cast ((lt_inv_comm₀ hIoo.1 (by norm_num)).mp (by simpa using hIoo.2)).le)
  have hstream1 : IntFractPair.stream (1 - α) 1 = some { fr := α / (1 - α), b := 1 } := by
    rw [stream_one_of_mem_Ioo h1α01]; have hpos1 : 0 < 1 - α := (by linarith [hIoo.2])
    have hfl1 : ⌊1 + α / (1 - α)⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by linarith [div_pos hIoo.1 hpos1],
       by rw [Int.cast_one, add_lt_add_iff_left, div_lt_one hpos1]; linarith [hIoo.2]⟩
    rw [show (1 - α)⁻¹ = 1 + α / (1 - α) by field_simp [hpos1.ne']; ring]
    simp only [IntFractPair.of, Int.fract, hfl1, Int.cast_one, add_sub_cancel_left]
  have hstream2 : IntFractPair.stream (1 - α) 2 =
      some { fr := Int.fract (α⁻¹), b := partialQuotient α 1 - 1 } := by
    have hs2 := IntFractPair.stream_succ_of_some hstream1
      (div_ne_zero hIoo.1.ne' (by linarith [hIoo.2]))
    rw [show (α / (1 - α))⁻¹ = α⁻¹ - 1 by
      field_simp [hIoo.1.ne', show 1 - α ≠ 0 by linarith [hIoo.2]]] at hs2
    have hfl_sub : ⌊α⁻¹ - 1⌋ = partialQuotient α 1 - 1 := (by rw [ha1_eq, Int.floor_sub_one])
    simp only [IntFractPair.of, hfl_sub, Int.fract_sub_one] at hs2; exact hs2
  have hpq_shift : ∀ j : ℕ, partialQuotient (1 - α) (j + 3) = partialQuotient α (j + 2) := by
    intro j; have heq := stream_add_eq_of_fr_eq hirr1 hstream2
      (stream_one_of_mem_Ioo hα01) rfl (j + 1) (by omega)
    obtain ⟨ifp, hsx, _, _, hpqx, _, _⟩ := exists_stream_completeQuotient hirr (j + 2)
    rw [show 2 + (j + 1) = (j + 2) + 1 by omega, show 1 + (j + 1) = j + 2 by omega] at heq
    rw [show j + 3 = (j + 2) + 1 by omega,
      partialQuotient_succ_of_stream hirr1 (j + 2) (heq.trans hsx), hpqx]
  have hbase0 : (1 - α).convergent 1 = 1 - α.convergent 0 := by
    have hden1 := den_convergent_one_of_mem_Ioo h1α01
    have hfl1 : ⌊(1 - α)⁻¹⌋ = 1 := Int.floor_eq_iff.mpr
      ⟨by norm_num; exact (one_le_inv₀ (by linarith [hIoo.2])).mpr (by linarith [hIoo.1]),
       by norm_num; rw [inv_lt_comm₀ (by linarith [hIoo.2]) (by norm_num)]; linarith [hIoo.2]⟩
    rw [hfl1, Int.cast_one] at hden1
    apply Rat.ext <;> simp only [Real.convergent_zero, floor_eq_zero_of_mem_Ioo hα01, Int.cast_zero,
      sub_zero, Rat.num_ofNat, Rat.den_ofNat, num_convergent_one_of_mem_Ioo hirr1 h1α01,
      (Nat.cast_injective (hden1.trans Nat.cast_one.symm) : ((1 - α).convergent 1).den = 1)]
  have hbase1 : (1 - α).convergent 2 = 1 - α.convergent 1 := by
    have hden_α1 := den_convergent_one_of_mem_Ioo hα01; rw [← ha1_eq] at hden_α1
    have hα1_den : (α.convergent 1).den = (partialQuotient α 1).toNat :=
      Nat.cast_injective (hden_α1.trans (by exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm))
    have hrec_den := den_convergent_succ_succ hirr1 0
    have hrec_num := num_convergent_succ_succ hirr1 0
    have hpq2 := partialQuotient_succ_of_stream hirr1 1 hstream2
    simp only [zero_add, hpq2, Real.convergent_zero, floor_eq_zero_of_mem_Ioo h1α01,
      Int.cast_zero] at hrec_den hrec_num
    rw [hbase0, den_one_sub_rat] at hrec_den; rw [hbase0, num_one_sub_rat] at hrec_num
    simp only [Real.convergent_zero, floor_eq_zero_of_mem_Ioo hα01, Rat.den_ofNat, Rat.num_ofNat,
      Nat.cast_one, Int.cast_zero, sub_zero, mul_one, sub_add_cancel] at hrec_den hrec_num
    exact rat_eq_one_sub_of_den_num (by rw [hα1_den]; omega)
      (by rw [hα1_den, num_convergent_one_of_mem_Ioo hirr hα01]; omega)
  induction k using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | j
    · exact hbase0
    · exact hbase1
    · have h1 := ih j (by omega); have h2 := ih (j + 1) (by omega)
      have hrec_den1 := den_convergent_succ_succ hirr1 (j + 1)
      have hrec_num1 := num_convergent_succ_succ hirr1 (j + 1)
      have hrec_den := den_convergent_succ_succ hirr j
      have hrec_num := num_convergent_succ_succ hirr j
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, hpq_shift j, h1, h2,
        den_one_sub_rat, den_one_sub_rat] at hrec_den1
      rw [show j + 1 + 2 = (j + 2) + 1 by omega, hpq_shift j, h1, h2,
        num_one_sub_rat, num_one_sub_rat] at hrec_num1
      exact rat_eq_one_sub_of_den_num (by linarith) (by linarith)
/-- **Symmetry under $1 - \alpha$ (§3, line 676)**: for irrational $\alpha \in (0, 1/2)$, the
$(k + 1)$-st convergent denominator of $1 - \alpha$ equals the $k$-th convergent denominator of
$\alpha$. -/
theorem den_convergent_one_sub_eq {α : ℝ} (hIoo : α ∈ Ioo (0 : ℝ) (1 / 2))
    (hirr : Irrational α) (k : ℕ) : ((1 - α).convergent (k + 1)).den = (α.convergent k).den := by
  rw [convergent_one_sub_succ hIoo hirr k, den_one_sub_rat]
/-- For irrational $\alpha \in (0, 1/2)$, the $(k + 1)$-st convergent numerator of $1 - \alpha$
equals $q_k(\alpha) - p_k(\alpha)$. -/
theorem num_convergent_one_sub_eq {α : ℝ} (hIoo : α ∈ Ioo (0 : ℝ) (1 / 2))
    (hirr : Irrational α) (k : ℕ) :
    ((1 - α).convergent (k + 1)).num = ((α.convergent k).den : ℤ) - (α.convergent k).num := by
  rw [convergent_one_sub_succ hIoo hirr k, num_one_sub_rat]
/-- Symmetry of accumulation points under $\alpha \mapsto 1 - \alpha$:
$1 - \alpha \in \mathcal{A}(D_{\gamma, \tau}) \iff \alpha \in \mathcal{A}(D_{\gamma, \tau})$. -/
theorem one_sub_mem_accumPoints_diophantineSet_iff (γ τ α : ℝ) :
    1 - α ∈ accumPoints (diophantineSet γ τ) ↔ α ∈ accumPoints (diophantineSet γ τ) := by
  have hsym : ∀ x : ℝ, x ∈ accumPoints (diophantineSet γ τ) →
      1 - x ∈ accumPoints (diophantineSet γ τ) := by
    intro x hx; rw [mem_accumPoints_iff_forall_ball] at hx ⊢; intro δ hδ
    obtain ⟨y, hyD, hy_ne, hdist⟩ := hx δ hδ
    refine ⟨1 - y, (mem_diophantineSet_one_sub_iff γ τ y).mpr hyD, fun h ↦ hy_ne (by linarith), ?_⟩
    simpa [abs_sub_comm] using hdist
  exact ⟨fun h ↦ by simpa using hsym (1 - α) h, hsym α⟩

/-! ### Positive-measure non-vacuity of $D_{\gamma, \tau}$ for small $\gamma > 0$ -/
private lemma summable_inv_nat_rpow_of_one_lt {τ : ℝ} (hτ : 1 < τ) :
    Summable (fun q : ℕ ↦ if q = 0 then (0 : ℝ) else 1 / (q : ℝ) ^ τ) ∧
      1 ≤ ∑' q : ℕ, (if q = 0 then (0 : ℝ) else 1 / (q : ℝ) ^ τ) := by
  let f : ℕ → ℝ := fun q ↦ if q = 0 then (0 : ℝ) else 1 / (q : ℝ) ^ τ
  have hf_sum : Summable f := (Real.summable_one_div_nat_rpow.mpr hτ).congr fun q ↦ by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp [f, Real.zero_rpow (by linarith : τ ≠ 0)]
    · simp [f, hq.ne']
  exact ⟨hf_sum, by
    simpa [f] using hf_sum.le_tsum 1 (fun q _ ↦ by dsimp [f]; split_ifs <;> positivity)⟩

/-- **Positive-measure non-vacuity**: for every $\tau > 1$ and $\gamma > 0$ satisfying
$2\gamma \sum_{q=1}^\infty q^{-\tau} < 1$, $D_{\gamma, \tau}$ has positive Lebesgue measure. -/
theorem volume_diophantineSet_pos_of_small {τ γ : ℝ} (hτ : 1 < τ) (hγ : 0 < γ)
    (hsmall : 2 * γ * (∑' q : ℕ, if q = 0 then (0 : ℝ) else 1 / (q : ℝ) ^ τ) < 1) :
    0 < volume (diophantineSet γ τ) := by
  obtain ⟨hf_sum, hf_ge1⟩ := summable_inv_nat_rpow_of_one_lt hτ
  let f : ℕ → ℝ := fun q ↦ if q = 0 then (0 : ℝ) else 1 / (q : ℝ) ^ τ
  have hγ_lt_half : γ < 1 / 2 := by nlinarith only [hγ, hf_ge1, hsmall]
  let B : ℕ → Set ℝ := fun k ↦
    {α ∈ Ioo (0 : ℝ) 1 | Real.distInt (((k + 1 : ℕ) : ℝ) * α) < γ / ((k + 1 : ℕ) : ℝ) ^ τ}
  have hB_vol : ∀ k : ℕ, volume (B k) ≤ ENNReal.ofReal (2 * γ * f (k + 1)) := by
    intro k; set q : ℕ := k + 1; have hq : 1 ≤ q := (by omega); dsimp [B, f]
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq; let r : ℝ := γ / (q : ℝ) ^ (τ + 1)
    have hr_pos : 0 < r := div_pos hγ (Real.rpow_pos_of_pos hq_pos _)
    have hγq_lt : γ / (q : ℝ) ^ τ < 1 / 2 :=
      (div_le_div_of_nonneg_left hγ.le zero_lt_one (Real.one_le_rpow hq1 (by linarith))).trans_lt
        (by simpa using hγ_lt_half)
    have hsub : {α ∈ Ioo (0 : ℝ) 1 | Real.distInt ((q : ℝ) * α) < γ / (q : ℝ) ^ τ} ⊆
        (Ioo (0 : ℝ) r ∪ Ioo (1 - r) 1) ∪
          ⋃ p ∈ Finset.Icc (1 : ℤ) ((q : ℤ) - 1), Metric.ball ((p : ℝ) / q) r := by
      rintro α ⟨hIoo, hdist⟩; rw [Real.distInt_def] at hdist; set p : ℤ := round ((q : ℝ) * α)
      have hp_ball : α ∈ Metric.ball ((p : ℝ) / q) r := by
        rw [Metric.mem_ball, Real.dist_eq,
          show α - (p : ℝ) / q = ((q : ℝ) * α - p) / (q : ℝ) by field_simp [hq_pos.ne'],
          abs_div, abs_of_pos hq_pos, div_lt_iff₀ hq_pos]
        calc |(q : ℝ) * α - p| < γ / (q : ℝ) ^ τ := hdist
          _ = r * (q : ℝ) := by
              dsimp [r]; rw [Real.rpow_add_one hq_pos.ne']; field_simp [hq_pos.ne']
      have hp_low : (-1 : ℤ) < p := by
        have := (abs_lt.mp hdist).2
        exact_mod_cast (by nlinarith only [this, hIoo.1, hγq_lt] : (-1 : ℝ) < p)
      have hp_high : p < (q : ℤ) + 1 := by
        have := (abs_lt.mp hdist).1
        exact_mod_cast (by nlinarith only [this, hIoo.2, hγq_lt, hq_pos] : (p : ℝ) < (q : ℝ) + 1)
      rcases eq_or_ne p 0 with hp0 | hp_ne0
      · rw [hp0, Int.cast_zero, zero_div, Metric.mem_ball, Real.dist_eq, sub_zero,
          abs_of_pos hIoo.1] at hp_ball; exact Or.inl (Or.inl ⟨hIoo.1, hp_ball⟩)
      · rcases eq_or_ne p (q : ℤ) with hpq | hp_neq
        · rw [hpq, Int.cast_natCast, div_self hq_pos.ne', Metric.mem_ball, Real.dist_eq,
            abs_of_neg (sub_neg.mpr hIoo.2)] at hp_ball; exact Or.inl (Or.inr ⟨by linarith, hIoo.2⟩)
        · exact Or.inr (mem_iUnion.mpr
            ⟨p, mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hp_ball⟩⟩)
    calc volume {α ∈ Ioo (0 : ℝ) 1 | Real.distInt ((q : ℝ) * α) < γ / (q : ℝ) ^ τ}
        ≤ (volume (Ioo (0 : ℝ) r) + volume (Ioo (1 - r) 1)) +
            ∑ p ∈ Finset.Icc (1 : ℤ) ((q : ℤ) - 1), volume (Metric.ball ((p : ℝ) / q) r) :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add (measure_union_le _ _) (measure_biUnion_finset_le _ _)))
      _ = (ENNReal.ofReal r + ENNReal.ofReal r) +
            (((q - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * r)) := by
          rw [Real.volume_Ioo, sub_zero, Real.volume_Ioo, show 1 - (1 - r) = r by ring]
          simp only [Real.volume_ball, Finset.sum_const, nsmul_eq_mul]; congr 3
          rw [Int.card_Icc]; omega
      _ = ENNReal.ofReal (2 * γ * (1 / (q : ℝ) ^ τ)) := by
          rw [show (((q - 1 : ℕ) : ℝ≥0∞)) = ENNReal.ofReal ((q : ℝ) - 1) by
                rw [← ENNReal.ofReal_natCast, Nat.cast_sub hq, Nat.cast_one],
            ← ENNReal.ofReal_add hr_pos.le hr_pos.le, ← ENNReal.ofReal_mul (sub_nonneg.mpr hq1),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; dsimp [r]; rw [Real.rpow_add_one hq_pos.ne']; field_simp [hq_pos.ne']; ring
  have hcover : Ioo (0 : ℝ) 1 \ diophantineSet γ τ ⊆ ⋃ k : ℕ, B k := by
    rintro α ⟨hIoo, hnotD⟩
    simp only [mem_diophantineSet, hIoo, true_and, not_forall, not_le] at hnotD
    obtain ⟨q, hq, hlt⟩ := hnotD; refine mem_iUnion.mpr ⟨q - 1, ?_⟩
    dsimp [B]; rw [show q - 1 + 1 = q by omega]; exact ⟨hIoo, hlt⟩
  have hsum1 : Summable (fun k : ℕ ↦ 2 * γ * f (k + 1)) :=
    (hf_sum.comp_injective (add_left_injective 1)).mul_left (2 * γ)
  have hdiff_lt : volume (Ioo (0 : ℝ) 1 \ diophantineSet γ τ) < ENNReal.ofReal 1 := by
    calc volume (Ioo (0 : ℝ) 1 \ diophantineSet γ τ) ≤ volume (⋃ k : ℕ, B k) := measure_mono hcover
      _ ≤ ∑' k : ℕ, volume (B k) := measure_iUnion_le B
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * γ * f (k + 1)) := tsum_le_tsum hB_vol
      _ = ENNReal.ofReal (∑' k : ℕ, 2 * γ * f (k + 1)) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by dsimp [f]; positivity) hsum1).symm
      _ = ENNReal.ofReal (2 * γ * ∑' q : ℕ, f q) := by
          rw [tsum_mul_left, hf_sum.tsum_eq_zero_add]; simp [f]
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hsmall
  have h1 := MeasureTheory.measure_inter_add_sdiff (μ := volume) (Ioo (0 : ℝ) 1)
    (isClosed_diophantineSet hγ τ).measurableSet
  rw [inter_eq_right.mpr fun _ h ↦ (mem_diophantineSet.mp h).1, Real.volume_Ioo, sub_zero] at h1
  by_contra! hvol0; rw [le_antisymm hvol0 bot_le, zero_add] at h1; exact hdiff_lt.ne h1
/-- Non-vacuity of $D_{\gamma, \tau}$: for every $\tau > 1$, there exists $\gamma > 0$ such that
$D_{\gamma, \tau}$ is nonempty. -/
theorem exists_gamma_diophantineSet_nonempty {τ : ℝ} (hτ : 1 < τ) :
    ∃ γ > (0 : ℝ), (diophantineSet γ τ).Nonempty := by
  obtain ⟨_, hf_ge1⟩ := summable_inv_nat_rpow_of_one_lt hτ
  let S : ℝ := ∑' q : ℕ, (if q = 0 then (0 : ℝ) else 1 / (q : ℝ) ^ τ)
  have hS_pos : 0 < S := zero_lt_one.trans_le hf_ge1
  refine ⟨1 / (4 * S), by positivity, MeasureTheory.nonempty_of_measure_ne_zero
    (volume_diophantineSet_pos_of_small hτ (by positivity) ?_).ne'⟩
  have : 2 * (1 / (4 * S)) * S = 1 / 2 := (by field_simp [hS_pos.ne']; ring); linarith

end Papers.arxiv_2012_13998
