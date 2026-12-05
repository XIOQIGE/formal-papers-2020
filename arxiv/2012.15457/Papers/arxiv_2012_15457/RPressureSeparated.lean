module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Zheng, Qian Xiao, "Topological
   $R$-pressure and topological pressure of free semigroup actions", arXiv:2012.15457,
   https://arxiv.org/abs/2012.15457. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_15457.RPressureBasic

/-!
# Separated-Set $r$-Pressure and Spanning-vs-Separated Bounds

This module formalizes Section 3 (`lines 327–449`) of Yinan Zheng and
Qian Xiao, *Topological $R$-pressure and topological pressure of free semigroup actions*
(`arXiv:2012.15457v1`), under standard Lean axioms:

1. **Separated sets and $r$-separated topological pressure**: `IsWordRSeparated`,
   `wordRSepPartitionSum`, `semigroupRSepPartitionSum`, `semigroupRSepPressureEps`,
   `semigroupRSepPressure`, `semigroupRSepPressureInfEps`, `semigroupRSepPressureInf`, and
   finiteness bounds on compact spaces.
2. **Spanning-vs-separated comparisons (`Lemma 3.1`, `Theorem 3.2`, `Remark 3.4`)**:
   - `exists_counterexample_lemma_3_1_1`: an explicit 3-point counterexample showing $Q_n \le Q_n^s$
     can fail when $n r \in \mathbb{Z}$.
   - Sharp repairs `semigroupRSpanPartitionSum_le_sep_of_not_int` (when $n r \notin \mathbb{Z}$),
     `semigroupRSpanPartitionSum_le_sep_of_lt` (when $r' < r$), and
     `semigroupRSpanPartitionSum_succ_le` (universal one-step bound for all $r \in (0, 1)$).
   - `semigroupRSepPartitionSum_two_mul_le`, `semigroupRPressure_le_semigroupRSepPressure`,
     `semigroupRSepPressure_two_mul_le_add`, `semigroupRSepPressure_two_mul_sub_le`, and the
     `m = 1` small-$r$ convergence theorems (`tendsto_semigroupRPressure_fin_one`,
     `tendsto_semigroupRSepPressure_fin_one`).

## Main declarations

- `Papers.«arxiv-2012.15457».IsWordRSeparated`,
  `Papers.«arxiv-2012.15457».wordRSepPartitionSum`,
  `Papers.«arxiv-2012.15457».semigroupRSepPartitionSum`,
  `Papers.«arxiv-2012.15457».semigroupRSepPressure`,
  `Papers.«arxiv-2012.15457».semigroupRSepPressureInf`.
- `Papers.«arxiv-2012.15457».exists_counterexample_lemma_3_1_1`,
  `Papers.«arxiv-2012.15457».semigroupRSpanPartitionSum_le_sep_of_not_int`,
  `Papers.«arxiv-2012.15457».semigroupRSpanPartitionSum_le_sep_of_lt`,
  `Papers.«arxiv-2012.15457».semigroupRSpanPartitionSum_succ_le`,
  `Papers.«arxiv-2012.15457».semigroupRSepPartitionSum_two_mul_le`.
- `Papers.«arxiv-2012.15457».semigroupRPressure_le_semigroupRSepPressure`,
  `Papers.«arxiv-2012.15457».semigroupRSepPressure_two_mul_le_add`,
  `Papers.«arxiv-2012.15457».semigroupRSepPressure_two_mul_sub_le`,
  `Papers.«arxiv-2012.15457».tendsto_semigroupRPressure_fin_one`,
  `Papers.«arxiv-2012.15457».tendsto_semigroupRSepPressure_fin_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.15457v1`), Section 3
(lines 327–449):

- Lines 327–356 (separated sets, `Q_w^s`, `Q_n^s`, `P_r^s`): `IsWordRSeparated`,
  `wordRSepPartitionSum`, `semigroupRSepPartitionSum`, `semigroupRSepPressureEps`,
  `semigroupRSepPressure`, `semigroupRSepPressureInfEps`, `semigroupRSepPressureInf`.
- Lines 360–425 (Lemma 3.1, `\label{lem:ineq}`): `exists_counterexample_lemma_3_1_1`,
  `semigroupRSpanPartitionSum_le_sep_of_not_int`, `semigroupRSpanPartitionSum_le_sep_of_lt`,
  `semigroupRSpanPartitionSum_succ_le`, `semigroupRSepPartitionSum_two_mul_le`.
- Lines 433–449 (Theorem 3.2, `\label{11}`, and Remark 3.4, `\label{separe top=top}`):
  `semigroupRPressure_le_semigroupRSepPressure`, `semigroupRSepPressure_two_mul_le_add`,
  `semigroupRSepPressure_two_mul_sub_le`, `tendsto_semigroupRPressure_fin_one`,
  `tendsto_semigroupRSepPressure_fin_one`.

## Formalization notes

In Section 3 (`arXiv:2012.15457v1`, lines 360–395), part (1) of Lemma 3.1 states $Q_n \le Q_n^s$
for all $0 < r < 1$ and $n \ge 1$ via a maximal separated-set argument, but the strict inequality
$1 - r$ in $r$-Bowen balls vs. strict inequality $r$ in $r$-separated sets swaps to $\ge 1 - r$ and
$\le r$ on complement counts; when $n r \in \mathbb{Z}$, equality in the threshold causes the bound
to fail (`exists_counterexample_lemma_3_1_1`). Theorem 3.2 ($P_r \le P_r^s$) remains valid via
`semigroupRSpanPartitionSum_succ_le` (or via $r' < r$); see `README.md#formalization-notes`.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology UniformSpace
open scoped Uniformity SetRel NNReal

namespace Papers.arxiv_2012_15457

section AuxHelpers

private lemma exists_abs_le_of_continuous' {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image φ.continuous).isBounded
  refine ⟨max M 0, le_max_right _ _, fun x ↦ (?_ : |φ x| ≤ M).trans (le_max_left _ _)⟩
  simpa [Real.norm_eq_abs] using hM (φ x) (mem_image_of_mem φ (mem_univ x))

private lemma exists_real_between_lt_coe' {a : EReal} {β : ℝ} (h : a < (β : EReal)) :
    ∃ γ : ℝ, a < (γ : EReal) ∧ γ < β := by
  induction a with
  | bot => exact ⟨β - 1, EReal.bot_lt_coe _, by linarith⟩
  | top => exact absurd h not_top_lt
  | coe α =>
    have hα : α < β := EReal.coe_lt_coe_iff.mp h
    exact ⟨(α + β) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩

private lemma ereal_exp_nat_le_of_le' {γ β : ℝ} {k n : ℕ} (h : γ * (k : ℝ) ≤ β * (n : ℝ)) :
    EReal.exp ((γ : EReal) * (k : EReal)) ≤ EReal.exp ((β : EReal) * (n : EReal)) := by
  rw [← EReal.coe_natCast, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe,
    EReal.exp_coe]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

private lemma expGrowthSup_add_one' (u : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ u (n + 1)) = expGrowthSup u := by
  apply le_antisymm <;> rw [expGrowthSup_le_iff] <;> intro b hb
  · induction b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn)]
    | coe β =>
      obtain ⟨γ, hγ_gt, hγ_lt⟩ := exists_real_between_lt_coe' hb
      obtain ⟨N, hN⟩ := exists_nat_ge (γ / (β - γ))
      filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_le_exp hγ_gt),
        eventually_ge_atTop N] with n hn hnN
      have h1 : γ ≤ (β - γ) * (n : ℝ) := ((div_le_iff₀ (sub_pos.mpr hγ_lt)).mp hN).trans
        ((by gcongr : (N : ℝ) * _ ≤ (n : ℝ) * _).trans_eq (mul_comm _ _))
      exact hn.trans (ereal_exp_nat_le_of_le' (by push_cast; linarith))
  · induction b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn)]
    | coe β =>
      obtain ⟨γ, hγ_gt, hγ_lt⟩ := exists_real_between_lt_coe' hb
      obtain ⟨N, hN⟩ := exists_nat_ge ((-γ) / (β - γ))
      obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_le_exp hγ_gt)
      filter_upwards [eventually_ge_atTop (max (M + 1) (max N 1))] with n hn
      have hnN : N ≤ n := le_trans (le_max_left N 1) (le_of_max_le_right hn)
      have hn1 : 1 ≤ n := le_trans (le_max_right N 1) (le_of_max_le_right hn)
      have hstep : u n ≤ EReal.exp ((γ : EReal) * ((n - 1 : ℕ) : EReal)) := by
        simpa [Nat.sub_add_cancel hn1] using hM (n - 1) (by omega)
      have h1 : -γ ≤ (β - γ) * (n : ℝ) := ((div_le_iff₀ (sub_pos.mpr hγ_lt)).mp hN).trans
        ((by gcongr : (N : ℝ) * _ ≤ (n : ℝ) * _).trans_eq (mul_comm _ _))
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub hn1
      exact hstep.trans (ereal_exp_nat_le_of_le' (by rw [hcast]; linarith))

private lemma tendsto_nhdsGT_zero_biSup_of_antitone' {g : ℝ → EReal} (hg : Antitone g) :
    Tendsto g (𝓝[>] 0) (𝓝 (⨆ ε > (0 : ℝ), g ε)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨ε₀, hb'⟩ := lt_iSup_iff.mp hb; obtain ⟨hε₀, hbε₀⟩ := lt_iSup_iff.mp hb'
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hbε₀.trans_le (hg hε.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ g r) ε hε).trans_lt hb

private lemma finset_sum_eq_tsum_set' {X : Type*} {g : X → ℝ≥0∞} (E : Finset X) {S : Set X}
    (hES : (E : Set X) = S) : ∑ x ∈ E, g x = ∑' x : S, g x.1 := by
  subst hES; rw [tsum_fintype]
  exact (Finset.sum_bij (fun (x : (E : Set X)) _ ↦ x.1) (fun x _ ↦ x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma ereal_coe_add_le_iff' (c : ℝ) (x y : EReal) :
    (c : EReal) + x ≤ y ↔ x ≤ ((-c : ℝ) : EReal) + y := by
  induction x with
  | bot => simp
  | top => induction y <;> simp
  | coe a =>
    induction y with
    | bot => simp
    | top => simp
    | coe b =>
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end AuxHelpers

section SeparatedSets

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X]

/-- `(w, ε, r, f_0, ..., f_{m-1})`-separated subset predicate for `X`. -/
def IsWordRSeparated (f : Fin m → X → X) (w : Word m) (ε r : ℝ) (E : Set X) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → r <
    ((w.suffixes.filter (fun w' ↦ ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card :
      ℝ) / (w.length : ℝ)

/-- Definitional unfolding of `IsWordRSeparated`. -/
theorem isWordRSeparated_def (f : Fin m → X → X) (w : Word m) (ε r : ℝ) (E : Set X) :
    IsWordRSeparated f w ε r E = (∀ x ∈ E, ∀ y ∈ E, x ≠ y → r <
      ((w.suffixes.filter (fun w' ↦ ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card :
        ℝ) / (w.length : ℝ)) := rfl

/-- Characterization of `IsWordRSeparated`. -/
@[simp, grind =]
theorem isWordRSeparated_iff {f : Fin m → X → X} {w : Word m} {ε r : ℝ} {E : Set X} :
    IsWordRSeparated f w ε r E ↔ ∀ x ∈ E, ∀ y ∈ E, x ≠ y → r <
      ((w.suffixes.filter (fun w' ↦ ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card :
        ℝ) / (w.length : ℝ) := Iff.rfl

/-- Multiplicative characterization of `IsWordRSeparated`. -/
theorem isWordRSeparated_iff_mul {f : Fin m → X → X} {w : Word m} {ε r : ℝ} {E : Set X} :
    IsWordRSeparated f w ε r E ↔ ∀ x ∈ E, ∀ y ∈ E, x ≠ y → r * (w.length : ℝ) <
      ((w.suffixes.filter (fun w' ↦ ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card :
        ℝ) := by
  simp only [isWordRSeparated_iff]
  have hpos : (0 : ℝ) < w.length := Nat.cast_pos.mpr w.length_pos
  simp_rw [lt_div_iff₀ hpos]

/-- Subset antitonicity of `IsWordRSeparated`. -/
theorem IsWordRSeparated.mono_set {f : Fin m → X → X} {w : Word m} {ε r : ℝ} {E₁ E₂ : Set X}
    (hE : E₁ ⊆ E₂) (h : IsWordRSeparated f w ε r E₂) : IsWordRSeparated f w ε r E₁ :=
  fun _ hx _ hy hne ↦ h _ (hE hx) _ (hE hy) hne

/-- Radius antitonicity of `IsWordRSeparated`. -/
theorem IsWordRSeparated.anti_eps {f : Fin m → X → X} {w : Word m} {ε₁ ε₂ r : ℝ} (hε : ε₁ ≤ ε₂)
    {E : Set X} (h : IsWordRSeparated f w ε₂ r E) : IsWordRSeparated f w ε₁ r E :=
  fun x hx y hy hne ↦ (h x hx y hy hne).trans_le <| div_le_div_of_nonneg_right
    (Nat.cast_le.mpr <| Finset.card_le_card fun _ hw' ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hw').1, hε.trans (Finset.mem_filter.mp hw').2⟩)
    (Nat.cast_nonneg w.length)

/-- Proportion antitonicity of `IsWordRSeparated`. -/
theorem IsWordRSeparated.anti_r {f : Fin m → X → X} {w : Word m} {ε r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {E : Set X} (h : IsWordRSeparated f w ε r₂ E) : IsWordRSeparated f w ε r₁ E :=
  fun x hx y hy hne ↦ hr.trans_lt (h x hx y hy hne)

private lemma not_mem_wordRBall_iff_card_ge {f : Fin m → X → X} {x y : X} {w : Word m}
    {ε r : ℝ} :
    x ∉ wordRBall f y w ε r ↔
      r * (w.length : ℝ) ≤
        ((w.suffixes.filter (fun w' ↦ ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card :
          ℝ) := by
  rw [mem_wordRBall_iff_mul, not_lt]
  let P : Word m → Prop := fun w' ↦ dist (semigroupAct f w' y) (semigroupAct f w' x) < ε
  let Q : Word m → Prop := fun w' ↦ ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y)
  have hpart : (w.suffixes.filter P).card + (w.suffixes.filter Q).card = w.length := by
    have hsplit := w.suffixes.card_filter_add_card_filter_not P
    have hQ : w.suffixes.filter Q = w.suffixes.filter (fun w' ↦ ¬ P w') := by
      ext w'; simp only [Finset.mem_filter, P, Q, dist_comm, not_lt]
    rw [hQ, hsplit, w.card_suffixes]
  have hpartR : ((w.suffixes.filter P).card : ℝ) + ((w.suffixes.filter Q).card : ℝ) =
      (w.length : ℝ) := by exact_mod_cast hpart
  constructor <;> intro h <;> linarith

/-- Every singleton set `{x}` is `(w, ε, r)`-separated. -/
theorem isWordRSeparated_singleton (f : Fin m → X → X) (w : Word m) (ε r : ℝ) (x : X) :
    IsWordRSeparated f w ε r ({x} : Set X) :=
  fun _ ha _ hb hab ↦ absurd (ha.trans hb.symm) hab

/-- Word $(w, \varepsilon, r)$-separated partition sum
$Q_w^s(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r)$ in `ℝ≥0∞`. -/
noncomputable def wordRSepPartitionSum (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (ε r : ℝ) :
    ℝ≥0∞ :=
  ⨆ (E : Set X) (_ : IsWordRSeparated f w ε r E),
    ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1))

/-- Definitional unfolding of `wordRSepPartitionSum`. -/
theorem wordRSepPartitionSum_def (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (ε r : ℝ) :
    wordRSepPartitionSum f φ w ε r =
      ⨆ (E : Set X) (_ : IsWordRSeparated f w ε r E),
        ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) := rfl

/-- Any `(w, ε, r)`-separated set `E` gives a lower bound on `wordRSepPartitionSum`. -/
theorem tsum_le_wordRSepPartitionSum {f : Fin m → X → X} (φ : X → ℝ) {w : Word m} {ε r : ℝ}
    {E : Set X} (hE : IsWordRSeparated f w ε r E) :
    (∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1))) ≤
      wordRSepPartitionSum f φ w ε r :=
  le_iSup₂ (f := fun (E : Set X) (_ : IsWordRSeparated f w ε r E) ↦
    ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1))) E hE

/-- Any finite `(w, ε, r)`-separated `Finset X` gives a lower bound on `wordRSepPartitionSum`. -/
theorem finset_sum_le_wordRSepPartitionSum {f : Fin m → X → X} (φ : X → ℝ) {w : Word m} {ε r : ℝ}
    {E : Finset X} (hE : IsWordRSeparated f w ε r (E : Set X)) :
    (∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))) ≤
      wordRSepPartitionSum f φ w ε r := by
  have h1 := tsum_le_wordRSepPartitionSum φ hE
  rw [tsum_fintype] at h1
  have h2 : ∑ x : (E : Set X), ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) =
      ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) :=
    Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ Finset.mem_coe.mp x.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, Finset.mem_coe.mpr hx⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  exact h2 ▸ h1

/-- Averaged $r$-separated partition sum $Q_n^s(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r) =
m^{-n} \sum_{|w| = n} Q_w^s(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r)$. -/
noncomputable def semigroupRSepPartitionSum (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (ε r : ℝ) :
    ℝ≥0∞ :=
  ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r

/-- Definitional unfolding of `semigroupRSepPartitionSum`. -/
theorem semigroupRSepPartitionSum_def (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (ε r : ℝ) :
    semigroupRSepPartitionSum f φ n ε r =
      ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordRSepPartitionSum f φ w ε r := rfl

/-- Antitonicity of `wordRSepPartitionSum f φ w · r` in `ε`. -/
theorem wordRSepPartitionSum_antitone_eps (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (r : ℝ) :
    Antitone (fun ε ↦ wordRSepPartitionSum f φ w ε r) :=
  fun _ _ hε ↦ iSup₂_le fun _ hE ↦ tsum_le_wordRSepPartitionSum φ (hE.anti_eps hε)

/-- Antitonicity of `wordRSepPartitionSum f φ w ε ·` in `r`. -/
theorem wordRSepPartitionSum_antitone_r (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (ε : ℝ) :
    Antitone (fun r ↦ wordRSepPartitionSum f φ w ε r) :=
  fun _ _ hr ↦ iSup₂_le fun _ hE ↦ tsum_le_wordRSepPartitionSum φ (hE.anti_r hr)

/-- Antitonicity of `semigroupRSepPartitionSum f φ n · r` in `ε`. -/
theorem semigroupRSepPartitionSum_antitone_eps (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (r : ℝ) :
    Antitone (fun ε ↦ semigroupRSepPartitionSum f φ n ε r) := fun _ _ hε ↦
  mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ wordRSepPartitionSum_antitone_eps f φ w r hε) _

/-- Antitonicity of `semigroupRSepPartitionSum f φ n ε ·` in `r`. -/
theorem semigroupRSepPartitionSum_antitone_r (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (ε : ℝ) :
    Antitone (fun r ↦ semigroupRSepPartitionSum f φ n ε r) := fun _ _ hr ↦
  mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ wordRSepPartitionSum_antitone_r f φ w ε hr) _

/-- On a compact space, whenever `0 < ε` and `0 ≤ r < 1`, there is a uniform finite upper bound
on the cardinality of every `(w, ε, r)`-separated set `E : Set X`. -/
theorem IsWordRSeparated.finite_and_card_le [CompactSpace X] (f : Fin m → X → X) (w : Word m)
    {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (_hr1 : r < 1) :
    ∃ B : ℕ, ∀ {E : Set X}, IsWordRSeparated f w ε r E →
      E.Finite ∧ ∃ E₀ : Finset X, (E₀ : Set X) = E ∧ E₀.card ≤ B := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · refine ⟨0, fun {E} _ ↦ ?_⟩
    have hE_emp : E = ∅ := Set.eq_empty_of_isEmpty E
    subst hE_emp; exact ⟨Set.finite_empty, ∅, Finset.coe_empty, le_rfl⟩
  obtain ⟨t, _, ht_fin, ht_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun (z : X) _ ↦ Metric.isOpen_ball) (fun z _ ↦ Set.mem_iUnion₂.mpr
      ⟨z, Set.mem_univ z, Metric.mem_ball_self (half_pos hε)⟩)
  let U : Finset X := ht_fin.toFinset
  have hU_cov : ∀ y : X, ∃ u ∈ U, dist y u < ε / 2 := fun y ↦ by
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ y))
    exact ⟨z, ht_fin.mem_toFinset.mpr hz, by simpa [Metric.mem_ball] using hyz⟩
  choose g hgU hgdist using hU_cov
  let label : X → Word m → U := fun x w' ↦ ⟨g (semigroupAct f w' x), hgU _⟩
  refine ⟨U.card ^ w.length, fun {E} hE ↦ ?_⟩
  have hinj : Function.Injective (fun x : E ↦ fun w' : w.suffixes ↦ label x.1 w'.1) := by
    intro x y hxy
    ext1
    by_contra hne
    have hsep := (isWordRSeparated_iff_mul.mp hE) x.1 x.2 y.1 y.2 hne
    have hge0 : (0 : ℝ) ≤ r * (w.length : ℝ) := mul_nonneg hr0 (Nat.cast_nonneg _)
    have hpos_card : 0 < (w.suffixes.filter (fun w' ↦
        ε ≤ dist (semigroupAct f w' x.1) (semigroupAct f w' y.1))).card :=
      Nat.cast_pos.mp (hge0.trans_lt hsep)
    obtain ⟨w', hw'⟩ := Finset.card_pos.mp hpos_card
    have hw'_suf : w' ∈ w.suffixes := (Finset.mem_filter.mp hw').1
    have hdist : ε ≤ dist (semigroupAct f w' x.1) (semigroupAct f w' y.1) :=
      (Finset.mem_filter.mp hw').2
    have hlab := congrArg (fun f ↦ (f ⟨w', hw'_suf⟩).1) hxy
    have hx_d := hgdist (semigroupAct f w' x.1)
    have hy_d := hgdist (semigroupAct f w' y.1)
    change g (semigroupAct f w' x.1) = g (semigroupAct f w' y.1) at hlab
    rw [hlab] at hx_d
    have htri := dist_triangle (semigroupAct f w' x.1)
      (g (semigroupAct f w' y.1)) (semigroupAct f w' y.1)
    rw [dist_comm (g (semigroupAct f w' y.1)) (semigroupAct f w' y.1)] at htri
    linarith
  have : Finite E := Finite.of_injective _ hinj
  have hE_fin : E.Finite := Set.toFinite E
  refine ⟨hE_fin, hE_fin.toFinset, Set.Finite.coe_toFinset hE_fin, ?_⟩
  have hcard_le : hE_fin.toFinset.card ≤ Fintype.card (w.suffixes → U) := by
    have hinj' : Function.Injective (fun (x : hE_fin.toFinset) (w' : w.suffixes) ↦
        label x.1 w'.1) := fun a₁ a₂ hab ↦ by
      have ha : a₁.1 ∈ E := (Set.Finite.mem_toFinset hE_fin).mp a₁.2
      have hb : a₂.1 ∈ E := (Set.Finite.mem_toFinset hE_fin).mp a₂.2
      have h1 : (⟨a₁.1, ha⟩ : E) = ⟨a₂.1, hb⟩ := hinj hab
      exact Subtype.ext (congrArg (fun z : E ↦ z.1) h1)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective _ hinj'
  refine hcard_le.trans_eq ?_
  simp only [Fintype.card_fun, Fintype.card_coe, w.card_suffixes]

/-- On a compact space, whenever `0 < ε` and `0 ≤ r < 1`, `wordRSepPartitionSum` equals the
supremum over finite `(w, ε, r)`-separated `Finset X`. -/
theorem wordRSepPartitionSum_eq_iSup_finset [CompactSpace X] (f : Fin m → X → X) (φ : X → ℝ)
    (w : Word m) {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    wordRSepPartitionSum f φ w ε r =
      ⨆ (E : Finset X) (_ : IsWordRSeparated f w ε r (E : Set X)),
        ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) := by
  refine le_antisymm (iSup₂_le fun E hE ↦ ?_) (iSup₂_le fun _ hE ↦
    finset_sum_le_wordRSepPartitionSum φ hE)
  obtain ⟨_, E₀, hE₀, _⟩ := (IsWordRSeparated.finite_and_card_le f w hε hr0 hr1).choose_spec hE
  have hts : ∑' x : E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) =
      ∑ x ∈ E₀, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) :=
    (finset_sum_eq_tsum_set' (g := fun x ↦ ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)))
      E₀ hE₀).symm
  rw [hts]
  have hE₀_sep : IsWordRSeparated f w ε r (E₀ : Set X) := hE₀ ▸ hE
  exact le_iSup₂ (f := fun (G : Finset X) (_ : IsWordRSeparated f w ε r (G : Set X)) ↦
    ∑ x ∈ G, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))) E₀ hE₀_sep

/-- On a compact space with continuous `φ : C(X, ℝ)`, `0 < ε`, and `0 ≤ r < 1`,
`wordRSepPartitionSum f φ w ε r ≠ ⊤`. -/
theorem wordRSepPartitionSum_ne_top [CompactSpace X] (f : Fin m → X → X) (φ : C(X, ℝ))
    (w : Word m) {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    wordRSepPartitionSum f φ w ε r ≠ ⊤ := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous' φ
  obtain ⟨B, hB⟩ := IsWordRSeparated.finite_and_card_le f w hε hr0 hr1
  rw [wordRSepPartitionSum_eq_iSup_finset f φ w hε hr0 hr1]
  have hbd : (⨆ (E : Finset X) (_ : IsWordRSeparated f w ε r (E : Set X)),
      ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))) ≤
      (B : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((w.length : ℝ) * M)) := by
    refine iSup₂_le fun E hE ↦ ?_
    obtain ⟨_, E₀, hE₀, hE₀_le⟩ := hB hE
    have hE_le : E.card ≤ B := by
      have heq : E = E₀ := Finset.coe_injective hE₀.symm
      rw [heq]; exact hE₀_le
    calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
        ≤ ∑ _x ∈ E, ENNReal.ofReal (Real.exp ((w.length : ℝ) * M)) := by
          refine Finset.sum_le_sum fun x _ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hsum : (w.length : ℝ) * M = ∑ _k : Fin w.length, M := by
            simp [_root_.nsmul_eq_mul]
          rw [hsum, wordBirkhoffSum_eq_sum_suffixAt]
          exact Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans
            (hM (semigroupAct f (w.suffixAt k) x))
      _ = (E.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((w.length : ℝ) * M)) := by
          simp [mul_comm]
      _ ≤ (B : ℝ≥0∞) * ENNReal.ofReal (Real.exp ((w.length : ℝ) * M)) := by gcongr
  exact (hbd.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top B) ENNReal.ofReal_lt_top)).ne

/-- Scale-$\varepsilon$ free semigroup $r$-separated topological pressure in `EReal`. -/
noncomputable def semigroupRSepPressureEps (f : Fin m → X → X) (φ : X → ℝ) (ε r : ℝ) : EReal :=
  ExpGrowth.expGrowthSup (fun n ↦ semigroupRSepPartitionSum f φ n ε r)

/-- Definitional unfolding of `semigroupRSepPressureEps`. -/
theorem semigroupRSepPressureEps_def (f : Fin m → X → X) (φ : X → ℝ) (ε r : ℝ) :
    semigroupRSepPressureEps f φ ε r =
      ExpGrowth.expGrowthSup (fun n ↦ semigroupRSepPartitionSum f φ n ε r) := rfl

/-- Free semigroup $r$-separated topological pressure $P_r^s(f_0, \ldots, f_{m-1}, \varphi)$
in `EReal`. -/
noncomputable def semigroupRSepPressure (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) : EReal :=
  ⨆ ε > (0 : ℝ), semigroupRSepPressureEps f φ ε r

/-- Definitional unfolding of `semigroupRSepPressure`. -/
theorem semigroupRSepPressure_def (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) :
    semigroupRSepPressure f φ r = ⨆ ε > (0 : ℝ), semigroupRSepPressureEps f φ ε r := rfl

/-- Antitonicity of `semigroupRSepPressureEps f φ · r` in `ε`. -/
theorem semigroupRSepPressureEps_antitone_eps (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) :
    Antitone (fun ε ↦ semigroupRSepPressureEps f φ ε r) := fun _ _ hε ↦
  expGrowthSup_monotone fun n ↦ semigroupRSepPartitionSum_antitone_eps f φ n r hε

/-- Antitonicity of `semigroupRSepPressureEps f φ ε ·` in `r`. -/
theorem semigroupRSepPressureEps_antitone_r (f : Fin m → X → X) (φ : X → ℝ) (ε : ℝ) :
    Antitone (fun r ↦ semigroupRSepPressureEps f φ ε r) := fun _ _ hr ↦
  expGrowthSup_monotone fun n ↦ semigroupRSepPartitionSum_antitone_r f φ n ε hr

/-- Antitonicity of `semigroupRSepPressure f φ` in `r`. -/
theorem semigroupRSepPressure_antitone (f : Fin m → X → X) (φ : X → ℝ) :
    Antitone (semigroupRSepPressure f φ) :=
  fun _ _ hr ↦ iSup₂_mono fun ε _ ↦ semigroupRSepPressureEps_antitone_r f φ ε hr

/-- Right-hand limit `lim_{ε → 0⁺} semigroupRSepPressureEps f φ ε r = semigroupRSepPressure f φ r`.
-/
theorem tendsto_semigroupRSepPressureEps (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) :
    Tendsto (fun ε ↦ semigroupRSepPressureEps f φ ε r) (𝓝[>] 0)
      (𝓝 (semigroupRSepPressure f φ r)) :=
  tendsto_nhdsGT_zero_biSup_of_antitone' (semigroupRSepPressureEps_antitone_eps f φ r)

/-- Lower (`liminf`) scale-$\varepsilon$ free semigroup $r$-separated pressure. -/
noncomputable def semigroupRSepPressureInfEps (f : Fin m → X → X) (φ : X → ℝ) (ε r : ℝ) :
    EReal :=
  ExpGrowth.expGrowthInf (fun n ↦ semigroupRSepPartitionSum f φ n ε r)

/-- Definitional unfolding of `semigroupRSepPressureInfEps`. -/
theorem semigroupRSepPressureInfEps_def (f : Fin m → X → X) (φ : X → ℝ) (ε r : ℝ) :
    semigroupRSepPressureInfEps f φ ε r =
      ExpGrowth.expGrowthInf (fun n ↦ semigroupRSepPartitionSum f φ n ε r) := rfl

/-- Lower (`liminf`) free semigroup $r$-separated topological pressure. -/
noncomputable def semigroupRSepPressureInf (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) : EReal :=
  ⨆ ε > (0 : ℝ), semigroupRSepPressureInfEps f φ ε r

/-- Definitional unfolding of `semigroupRSepPressureInf`. -/
theorem semigroupRSepPressureInf_def (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) :
    semigroupRSepPressureInf f φ r = ⨆ ε > (0 : ℝ), semigroupRSepPressureInfEps f φ ε r := rfl

/-- Lower $r$-separated pressure is bounded above by upper $r$-separated pressure. -/
theorem semigroupRSepPressureInf_le_semigroupRSepPressure (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) :
    semigroupRSepPressureInf f φ r ≤ semigroupRSepPressure f φ r :=
  iSup₂_mono fun _ _ ↦ expGrowthInf_le_expGrowthSup

private lemma fin_one_word_len2 :
    ∃ w₀ : Word 1, w₀.length = 2 ∧ wordsOfLength 1 2 = {w₀} := by
  let w₀ : Word 1 := ⟨List.replicate 2 0, by simp⟩
  refine ⟨w₀, by rw [Word.length_mk, List.length_replicate], Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem_wordsOfLength.mpr (by rw [Word.length_mk, List.length_replicate]), fun w hw ↦ ?_⟩⟩
  apply Word.ext
  refine List.ext_getElem (by rw [List.length_replicate]; exact mem_wordsOfLength.mp hw)
    fun _ _ _ ↦ Subsingleton.elim _ _

private lemma fin_one_act_eq {Y : Type*} {f : Fin 1 → Y → Y} (w : Word 1) (x : Y) :
    semigroupAct f w x = (f 0)^[w.length] x := by
  have hfold : ∀ (l : List (Fin 1)), l.foldr f x = (f 0)^[l.length] x := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a _ ih =>
      rw [List.foldr_cons, ih, Subsingleton.elim a 0, List.length_cons,
        Function.iterate_succ_apply']
  have hlen : w.toList.length = w.length := rfl
  change w.toList.foldr f x = (f 0)^[w.length] x
  rw [hfold w.toList, hlen]

private lemma card_suffixes_filter_eq' (w : Word m) (P : Word m → Prop)
    [DecidablePred P] (Q : Fin w.length → Prop) [DecidablePred Q]
    (hPQ : ∀ i : Fin w.length, P (w.suffixAt i) ↔ Q i) :
    (w.suffixes.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun w' hw' ↦ w.suffixEquiv.symm ⟨w',
      Word.mem_suffixes_iff.mp (Finset.mem_filter.mp hw').1⟩) (fun w' hw' ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun i hi ↦ ?_)
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hPQ _).mp ?_⟩
    have heq : (w.suffixAt (w.suffixEquiv.symm ⟨w',
        Word.mem_suffixes_iff.mp (Finset.mem_filter.mp hw').1⟩)) = w' :=
      congrArg Subtype.val (w.suffixEquiv.apply_symm_apply
        ⟨w', Word.mem_suffixes_iff.mp (Finset.mem_filter.mp hw').1⟩)
    rw [heq]; exact (Finset.mem_filter.mp hw').2
  · have h1 := congrArg (fun k ↦ (w.suffixEquiv k).1) h
    simpa only [Equiv.apply_symm_apply] using h1
  · refine ⟨w.suffixAt i, Finset.mem_filter.mpr ⟨Word.mem_suffixes_iff.mpr (w.suffixAt_le i),
      (hPQ i).mpr (Finset.mem_filter.mp hi).2⟩, ?_⟩
    exact w.suffixEquiv.left_inv i

/-- On the 3-point compact metric space `({0, 1, 2} : Set ℝ)` (subspace of `ℝ`), `m = 1`,
`f 0` sending `0 ↦ 0, 1 ↦ 0, 2 ↦ 1`, `φ = 0`, `n = 2`, `ε = 1/2`, and `r = 1/2`, the strict
boundary inequality gives `Q_2 = 2 > 1 = Q_2^s`, showing that `Q_n ≤ Q_n^s` can fail when
`n * r ∈ ℤ`. -/
theorem exists_counterexample_lemma_3_1_1 :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : Nonempty X)
      (f : Fin 1 → X → X) (φ : C(X, ℝ)) (n : ℕ) (ε r : ℝ),
      (∀ i, Continuous (f i)) ∧ 1 ≤ n ∧ 0 < ε ∧ 0 < r ∧ r < 1 ∧
      semigroupRSpanPartitionSum f φ n ε r = 2 ∧
      semigroupRSepPartitionSum f φ n ε r = 1 := by
  classical
  let X3 := ({(0 : ℝ), 1, 2} : Set ℝ)
  let _instM : MetricSpace X3 := inferInstance
  have _instC : CompactSpace X3 := isCompact_iff_compactSpace.mp
    (isCompact_singleton.union (isCompact_singleton.union isCompact_singleton))
  have _instN : Nonempty X3 := ⟨⟨0, by simp [X3]⟩⟩
  let x0 : X3 := ⟨0, by simp [X3]⟩
  let x1 : X3 := ⟨1, by simp [X3]⟩
  let x2 : X3 := ⟨2, by simp [X3]⟩
  let g : X3 → X3 := fun x ↦ if x.1 = 2 then x1 else x0
  let f : Fin 1 → X3 → X3 := fun _ ↦ g
  have hcont : ∀ i : Fin 1, Continuous (f i) := fun _ ↦ continuous_iff_continuousAt.mpr fun x ↦ by
    rw [Metric.continuousAt_iff]
    intro δ hδ
    refine ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩
    have hyx : y = x := by
      ext
      rcases x with ⟨vx, hx⟩; rcases y with ⟨vy, hy_mem⟩
      have hlt : |vy - vx| < 1 / 2 := by
        simpa [Subtype.dist_eq, Real.dist_eq] using hy
      simp only [X3, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy_mem
      rcases hx with rfl | rfl | rfl <;> rcases hy_mem with rfl | rfl | rfl <;>
        norm_num at hlt <;> rfl
    simpa [hyx] using hδ
  obtain ⟨w₀, hw₀_len, hw₀_eq⟩ := fin_one_word_len2
  have hact0 : ∀ x : X3, semigroupAct f (w₀.suffixAt ⟨0, by rw [hw₀_len]; norm_num⟩) x = g x :=
    fun x ↦ by rw [fin_one_act_eq, Word.length_suffixAt]; rfl
  have hact1 : ∀ x : X3, semigroupAct f (w₀.suffixAt ⟨1, by rw [hw₀_len]; norm_num⟩) x = x0 :=
    fun x ↦ by
      rw [fin_one_act_eq, Word.length_suffixAt]
      change (if (if x.1 = 2 then x1 else x0).1 = 2 then x1 else x0) = x0
      by_cases hx : x.1 = 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          ite_eq_right_iff.mpr fun h ↦ by norm_num [x1] at h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx,
          ite_eq_right_iff.mpr fun h ↦ by norm_num [x0] at h]
  have hg_cases : ∀ x : X3, g x = x0 ∨ g x = x1 := fun x ↦ by
    dsimp [g]; split_ifs <;> [exact .inr rfl; exact .inl rfl]
  have hne01 : x0 ≠ x1 := fun h ↦ by simpa [x0, x1] using congrArg Subtype.val h
  have hd_x01 : dist x0 x1 = 1 := by
    change |((0 : ℝ) - 1)| = 1; norm_num
  have hd_lt : ∀ x y : X3, dist (g y) (g x) < 1 / 2 ↔ g y = g x := fun x y ↦ by
    rcases hg_cases x with hx | hx <;> rcases hg_cases y with hy | hy <;> rw [hx, hy]
    · simp only [dist_self]; norm_num
    · rw [dist_comm, hd_x01]; constructor <;> intro h <;>
        [norm_num at h; exact absurd h.symm hne01]
    · rw [hd_x01]; constructor <;> intro h <;> [norm_num at h; exact absurd h hne01]
    · simp only [dist_self]; norm_num
  have hcard2 : ∀ P : Fin w₀.length → Prop, [DecidablePred P] →
      (Finset.univ.filter P).card =
        (if P ⟨0, by rw [hw₀_len]; norm_num⟩ then 1 else 0) +
        (if P ⟨1, by rw [hw₀_len]; norm_num⟩ then 1 else 0) := by
    intro P _
    let e : Fin 2 ≃ Fin w₀.length := (Fin.castOrderIso hw₀_len.symm).toEquiv
    have h1 : (Finset.univ.filter P).card =
        (Finset.univ.filter (fun j : Fin 2 ↦ P (e j))).card :=
      Finset.card_bij (fun i _ ↦ e.symm i) (fun _ hi ↦ by simpa using hi)
        (fun _ _ _ _ h ↦ e.symm.injective h) (fun j hj ↦ ⟨e j, by simpa using hj, by simp⟩)
    rw [h1]
    have h2 : Finset.univ.filter (fun j : Fin 2 ↦ P (e j)) =
        (if P (e 0) then {(0 : Fin 2)} else ∅) ∪
        (if P (e 1) then {(1 : Fin 2)} else ∅) := by
      ext j; fin_cases j <;> split_ifs <;> simp_all
    rw [h2, Finset.card_union_of_disjoint (by split_ifs <;> simp)]
    have he0 : e 0 = ⟨0, by rw [hw₀_len]; norm_num⟩ := rfl
    have he1 : e 1 = ⟨1, by rw [hw₀_len]; norm_num⟩ := rfl
    rw [he0, he1]; split_ifs <;> simp
  have hzero_birk : ∀ z : X3, wordBirkhoffSum f (0 : X3 → ℝ) w₀ z = 0 := fun z ↦ by
    rw [wordBirkhoffSum_eq_sum_suffixAt]; simp
  refine ⟨X3, _instM, _instC, _instN, f, 0, 2, (1 / 2 : ℝ), (1 / 2 : ℝ),
    hcont, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [semigroupRSpanPartitionSum_def, hw₀_eq, Finset.sum_singleton]
    norm_num
    have hball_iff : ∀ x y : X3, x ∈ wordRBall f y w₀ (1 / 2) (1 / 2) ↔ g y = g x := by
      intro x y
      rw [mem_wordRBall_iff_mul, hw₀_len, card_suffixes_filter_eq' w₀ _
        (fun i ↦ dist (semigroupAct f (w₀.suffixAt i) y) (semigroupAct f (w₀.suffixAt i) x) <
          1 / 2) (fun _ ↦ Iff.rfl), hcard2]
      have h1 : dist (semigroupAct f (w₀.suffixAt ⟨1, by rw [hw₀_len]; norm_num⟩) y)
          (semigroupAct f (w₀.suffixAt ⟨1, by rw [hw₀_len]; norm_num⟩) x) < 1 / 2 := by
        rw [hact1, hact1, dist_self]; norm_num
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h), hact0, hact0]
      by_cases hgy : g y = g x
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hd_lt x y).mpr hgy) h)]
        constructor <;> intro _ <;> [exact hgy; norm_num]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hd_lt x y).mp h) hgy)]
        constructor <;> intro h <;> [norm_num at h; exact absurd h hgy]
    refine le_antisymm ?_ (le_iInf₂ fun F hF ↦ ?_)
    · let F₂ : Finset X3 := {x0, x2}
      have hF₂ : IsWordRSpanning f w₀ (1 / 2) (1 / 2) (F₂ : Set X3) := fun x ↦ by
        rcases x with ⟨v, hv⟩
        simp only [X3, Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rcases hv with rfl | rfl | rfl
        · exact ⟨x0, by simp [F₂], (hball_iff _ _).mpr rfl⟩
        · exact ⟨x0, by simp [F₂], (hball_iff _ _).mpr (by simp [g, x0, x1])⟩
        · exact ⟨x2, by simp [F₂], (hball_iff _ _).mpr rfl⟩
      have hne02 : x0 ≠ x2 := fun h ↦ by simpa [x0, x2] using congrArg Subtype.val h
      have hle := wordRSpanPartitionSum_le 0 hF₂
      simpa [F₂, hzero_birk, Finset.card_pair hne02] using hle
    · obtain ⟨y₀, hy₀, h0⟩ := hF x0; obtain ⟨y₂, hy₂, h2⟩ := hF x2
      have h0' : g y₀ = x0 := by
        have hb := (hball_iff x0 y₀).mp h0
        simpa [g, x0] using hb
      have h2' : g y₂ = x1 := by
        have hb := (hball_iff x2 y₂).mp h2
        simpa [g, x2] using hb
      have hne : y₀ ≠ y₂ := fun h ↦ by rw [h, h2'] at h0'; exact hne01 h0'.symm
      have hsub : ({y₀, y₂} : Finset X3) ⊆ F := fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_coe.mp hy₀
        · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_coe.mp hy₂
      have hcard : (2 : ℝ≥0∞) ≤ (F.card : ℝ≥0∞) := by
        exact_mod_cast (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
      simpa [hzero_birk] using hcard
  · rw [semigroupRSepPartitionSum_def, hw₀_eq, Finset.sum_singleton]
    norm_num
    have hsep_empty : ∀ E : Set X3, IsWordRSeparated f w₀ (1 / 2) (1 / 2) E →
        ∀ x ∈ E, ∀ y ∈ E, x = y := by
      intro E hE x hx y hy
      by_contra hxy
      have hsep := (isWordRSeparated_iff_mul.mp hE) x hx y hy hxy
      rw [hw₀_len] at hsep
      have hsuf : (w₀.suffixes.filter (fun w' ↦
          1 / 2 ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card ≤ 1 := by
        rw [card_suffixes_filter_eq' w₀ _ (fun i ↦
          1 / 2 ≤ dist (semigroupAct f (w₀.suffixAt i) x) (semigroupAct f (w₀.suffixAt i) y))
          (fun _ ↦ Iff.rfl)]
        have hsub : Finset.univ.filter (fun i : Fin w₀.length ↦
            1 / 2 ≤ dist (semigroupAct f (w₀.suffixAt i) x)
              (semigroupAct f (w₀.suffixAt i) y)) ⊆
            {⟨0, by rw [hw₀_len]; norm_num⟩} := fun i hi ↦ by
          have hi_ge := (Finset.mem_filter.mp hi).2
          by_cases hi0 : i.val = 0
          · simp [Fin.ext_iff, hi0]
          · have hlt : i.val < 2 := hw₀_len ▸ i.isLt
            have hi1_val : i.val = 1 := by omega
            have hi1 : i = ⟨1, by rw [hw₀_len]; norm_num⟩ := Fin.ext hi1_val
            rw [hi1, hact1, hact1, dist_self] at hi_ge; norm_num at hi_ge
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      have hcast : ((w₀.suffixes.filter (fun w' ↦
          1 / 2 ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card : ℝ) ≤ (1 : ℝ) := by
        exact_mod_cast hsuf
      linarith
    refine le_antisymm (iSup₂_le fun E hE ↦ ?_) ?_
    · rcases E.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
      · simp
      · have hE_sub : E = {z₀} := Set.eq_singleton_iff_unique_mem.mpr ⟨hz₀, fun y hy ↦
          hsep_empty E hE y hy z₀ hz₀⟩
        subst hE_sub; simp [hzero_birk]
    · simpa [hzero_birk] using
        tsum_le_wordRSepPartitionSum (f := f) (0 : X3 → ℝ)
          (isWordRSeparated_singleton f w₀ (1 / 2) (1 / 2) x0)

/-- Sharp non-integral repair for the spanning-vs-separated bound: whenever `n * r ∉ ℤ`, every
maximal `(w, ε, r)`-separated set of length `n` is `(w, ε, r)`-spanning, so `Q_w ≤ Q_w^s`. -/
theorem wordRSpanPartitionSum_le_sep_of_not_int [CompactSpace X] (f : Fin m → X → X)
    (φ : C(X, ℝ)) {w : Word m} {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hnot : ∀ k : ℤ, (w.length : ℝ) * r ≠ k) :
    wordRSpanPartitionSum f φ w ε r ≤ wordRSepPartitionSum f φ w ε r := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · rw [wordRSpanPartitionSum_of_isEmpty]; exact bot_le
  obtain ⟨B, hfin⟩ := IsWordRSeparated.finite_and_card_le f w hε hr0 hr1
  let S : Set ℕ := {s : ℕ | ∃ E : Finset X, IsWordRSeparated f w ε r (E : Set X) ∧ E.card = s}
  have hS_ne : S.Nonempty := ⟨1, {x₀}, by
    simpa only [Finset.coe_singleton] using isWordRSeparated_singleton f w ε r x₀,
    Finset.card_singleton x₀⟩
  have hS_bdd : BddAbove S := ⟨B, fun s ⟨E, hE, hs⟩ ↦ by
    obtain ⟨_, E₀, hE₀, hE₀_le⟩ := hfin hE
    have hEq : E = E₀ := Finset.coe_injective hE₀.symm
    rw [← hs, hEq]; exact hE₀_le⟩
  obtain ⟨E, hE_sep, hE_card⟩ : ∃ E : Finset X, IsWordRSeparated f w ε r (E : Set X) ∧
      E.card = sSup S := Nat.sSup_mem hS_ne hS_bdd
  have hE_span : IsWordRSpanning f w ε r (E : Set X) := by
    intro x; by_contra hnot_cov; push Not at hnot_cov
    have hxE : x ∉ E := by
      rcases eq_or_ne r 0 with rfl | hr_pos
      · exfalso; exact hnot 0 (by simp)
      · exact fun hx ↦ hnot_cov x hx (self_mem_wordRBall x w hε (lt_of_le_of_ne hr0 hr_pos.symm))
    have h_ins : IsWordRSeparated f w ε r ((insert x E : Finset X) : Set X) := by
      have hge : ∀ y ∈ E, r * (w.length : ℝ) <
          ((w.suffixes.filter (fun w' ↦
            ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card : ℝ) := fun y hy ↦ by
        have h1 := not_mem_wordRBall_iff_card_ge.mp fun hball ↦
          hnot_cov y hy (mem_wordRBall_comm.mp hball)
        have hcomm : w.suffixes.filter (fun w' ↦
              ε ≤ dist (semigroupAct f w' y) (semigroupAct f w' x)) =
            w.suffixes.filter (fun w' ↦
              ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y)) := by
          ext w'; simp only [Finset.mem_filter, dist_comm]
        rw [hcomm] at h1
        refine lt_of_le_of_ne h1 fun heq ↦ ?_
        exact hnot ((w.suffixes.filter (fun w' ↦
          ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card : ℤ) (by
          push_cast; linarith)
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | haE <;> rcases hb with rfl | hbE
      · exact absurd rfl hab
      · rw [lt_div_iff₀ (Nat.cast_pos.mpr w.length_pos)]; exact hge b hbE
      · rw [lt_div_iff₀ (Nat.cast_pos.mpr w.length_pos)]
        simpa only [dist_comm] using hge a haE
      · exact hE_sep a haE b hbE hab
    have hle : (insert x E).card ≤ sSup S := le_csSup hS_bdd ⟨insert x E, h_ins, rfl⟩
    rw [Finset.card_insert_of_notMem hxE, hE_card] at hle
    omega
  exact (wordRSpanPartitionSum_le φ hE_span).trans (finset_sum_le_wordRSepPartitionSum φ hE_sep)

/-- Averaged non-integral repair: whenever `n * r ∉ ℤ`, `Q_n(ε, r) ≤ Q_n^s(ε, r)`. -/
theorem semigroupRSpanPartitionSum_le_sep_of_not_int [CompactSpace X] (f : Fin m → X → X)
    (φ : C(X, ℝ)) {n : ℕ} {ε r : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hnot : ∀ k : ℤ, (n : ℝ) * r ≠ k) :
    semigroupRSpanPartitionSum f φ n ε r ≤ semigroupRSepPartitionSum f φ n ε r := by
  rw [semigroupRSpanPartitionSum_def, semigroupRSepPartitionSum_def]
  refine mul_le_mul_right (Finset.sum_le_sum fun w hw ↦ ?_) _
  exact wordRSpanPartitionSum_le_sep_of_not_int f φ hε hr0 hr1 (by simpa [mem_wordsOfLength.mp hw])

/-- Sharp `r' < r` repair for the spanning-vs-separated bound: for all `0 ≤ r' < r < 1` and all
`n ≥ 1`, `Q_w(ε, r) ≤ Q_w^s(ε, r')` and `Q_n(ε, r) ≤ Q_n^s(ε, r')`. -/
theorem wordRSpanPartitionSum_le_sep_of_lt [CompactSpace X] (f : Fin m → X → X) (φ : C(X, ℝ))
    (w : Word m) {ε r r' : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r') (hr1 : r' < 1) (hr' : r' < r) :
    wordRSpanPartitionSum f φ w ε r ≤ wordRSepPartitionSum f φ w ε r' := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | ⟨⟨x₀⟩⟩
  · rw [wordRSpanPartitionSum_of_isEmpty]; exact bot_le
  obtain ⟨B, hfin⟩ := IsWordRSeparated.finite_and_card_le f w hε hr0 hr1
  let S : Set ℕ := {s : ℕ | ∃ E : Finset X, IsWordRSeparated f w ε r' (E : Set X) ∧ E.card = s}
  have hS_ne : S.Nonempty := ⟨1, {x₀}, by
    simpa only [Finset.coe_singleton] using isWordRSeparated_singleton f w ε r' x₀,
    Finset.card_singleton x₀⟩
  have hS_bdd : BddAbove S := ⟨B, fun s ⟨E, hE, hs⟩ ↦ by
    obtain ⟨_, E₀, hE₀, hE₀_le⟩ := hfin hE
    have hEq : E = E₀ := Finset.coe_injective hE₀.symm
    rw [← hs, hEq]; exact hE₀_le⟩
  obtain ⟨E, hE_sep, hE_card⟩ : ∃ E : Finset X, IsWordRSeparated f w ε r' (E : Set X) ∧
      E.card = sSup S := Nat.sSup_mem hS_ne hS_bdd
  have hE_span : IsWordRSpanning f w ε r (E : Set X) := by
    intro x; by_contra hnot_cov; push Not at hnot_cov
    have hxE : x ∉ E := fun hx ↦ hnot_cov x hx (self_mem_wordRBall x w hε (hr0.trans_lt hr'))
    have h_ins : IsWordRSeparated f w ε r' ((insert x E : Finset X) : Set X) := by
      have hge : ∀ y ∈ E, r' * (w.length : ℝ) <
          ((w.suffixes.filter (fun w' ↦
            ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y))).card : ℝ) := fun y hy ↦ by
        have h1 := not_mem_wordRBall_iff_card_ge.mp fun hball ↦
          hnot_cov y hy (mem_wordRBall_comm.mp hball)
        have hcomm : w.suffixes.filter (fun w' ↦
              ε ≤ dist (semigroupAct f w' y) (semigroupAct f w' x)) =
            w.suffixes.filter (fun w' ↦
              ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' y)) := by
          ext w'; simp only [Finset.mem_filter, dist_comm]
        rw [hcomm] at h1
        have hlen : (0 : ℝ) < w.length := Nat.cast_pos.mpr w.length_pos
        exact (mul_lt_mul_of_pos_right hr' hlen).trans_le h1
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
      rcases ha with rfl | haE <;> rcases hb with rfl | hbE
      · exact absurd rfl hab
      · rw [lt_div_iff₀ (Nat.cast_pos.mpr w.length_pos)]; exact hge b hbE
      · rw [lt_div_iff₀ (Nat.cast_pos.mpr w.length_pos)]
        simpa only [dist_comm] using hge a haE
      · exact hE_sep a haE b hbE hab
    have hle : (insert x E).card ≤ sSup S := le_csSup hS_bdd ⟨insert x E, h_ins, rfl⟩
    rw [Finset.card_insert_of_notMem hxE, hE_card] at hle
    omega
  exact (wordRSpanPartitionSum_le φ hE_span).trans (finset_sum_le_wordRSepPartitionSum φ hE_sep)

/-- Averaged `r' < r` repair: for all `0 ≤ r' < r < 1`, `Q_n(ε, r) ≤ Q_n^s(ε, r')`. -/
theorem semigroupRSpanPartitionSum_le_sep_of_lt [CompactSpace X] (f : Fin m → X → X) (φ : C(X, ℝ))
    (n : ℕ) {ε r r' : ℝ} (hε : 0 < ε) (hr0 : 0 ≤ r') (hr1 : r' < 1) (hr' : r' < r) :
    semigroupRSpanPartitionSum f φ n ε r ≤ semigroupRSepPartitionSum f φ n ε r' := by
  rw [semigroupRSpanPartitionSum_def, semigroupRSepPartitionSum_def]
  exact mul_le_mul_right (Finset.sum_le_sum fun w _ ↦
    wordRSpanPartitionSum_le_sep_of_lt f φ w hε hr0 hr1 hr') _

private lemma word_suffixes_singleton_mul {a : Fin m} {u : Word m} :
    (Word.singleton a * u).suffixes = insert (Word.singleton a * u) u.suffixes := by
  ext w'
  rw [Word.mem_suffixes_iff, Finset.mem_insert, Word.mem_suffixes_iff, Word.le_iff_eq_or_exists_mul]
  constructor
  · rintro (rfl | ⟨p, hp⟩)
    · exact .inl rfl
    · right
      have hlen : w'.length ≤ u.length := by
        have := congrArg Word.length hp
        rw [Word.length_mul, Word.length_mul, Word.length_singleton] at this
        have hp_pos := p.length_pos; omega
      rw [Word.le_iff_isSuffix]
      have hsuf : w'.toList <:+ (a :: u.toList) := by
        have hp' : w'.toList <:+ (Word.singleton a * u).toList :=
          Word.le_iff_isSuffix.mp (Word.le_iff_eq_or_exists_mul.mpr (.inr ⟨p, hp⟩))
        simpa [Word.toList_mul, Word.toList_singleton] using hp'
      rcases List.suffix_cons_iff.mp hsuf with heq | hsub
      · exfalso
        have h1 := congrArg List.length heq
        simp only [List.length_cons] at h1
        have hlen' : w'.length = u.length + 1 := h1
        omega
      · exact hsub
  · rintro (rfl | hw')
    · exact .inl rfl
    · right
      rcases Word.le_iff_eq_or_exists_mul.mp hw' with rfl | ⟨p, rfl⟩
      · exact ⟨Word.singleton a, rfl⟩
      · exact ⟨Word.singleton a * p, (mul_assoc _ _ _).symm⟩

private lemma word_singleton_mul_not_mem_suffixes (a : Fin m) (u : Word m) :
    Word.singleton a * u ∉ u.suffixes := by
  intro h
  have hle := Word.length_le_of_le (Word.mem_suffixes_iff.mp h)
  rw [Word.length_mul, Word.length_singleton] at hle; omega

omit [PseudoMetricSpace X] in
private lemma wordBirkhoffSum_singleton_mul {f : Fin m → X → X} (φ : X → ℝ) (a : Fin m) (u : Word m)
    (x : X) : wordBirkhoffSum f φ (Word.singleton a * u) x =
      φ (semigroupAct f (Word.singleton a * u) x) + wordBirkhoffSum f φ u x := by
  rw [wordBirkhoffSum_eq_sum_suffixAt]
  have hs1 : ∑ i : Fin (Word.singleton a * u).length,
      φ (semigroupAct f ((Word.singleton a * u).suffixAt i) x) =
      ∑ w' ∈ (Word.singleton a * u).suffixes, φ (semigroupAct f w' x) := by
    exact Finset.sum_bij (fun (i : Fin (Word.singleton a * u).length) _ ↦
        (Word.singleton a * u).suffixAt i)
      (fun i _ ↦ Word.mem_suffixes_iff.mpr ((Word.singleton a * u).suffixAt_le i))
      (fun _ _ _ _ h ↦ Word.suffixAt_injective _ h)
      (fun w' hw' ↦ by
        obtain ⟨k, hk⟩ := (Word.suffixEquiv (Word.singleton a * u)).surjective
          ⟨w', Word.mem_suffixes_iff.mp hw'⟩
        exact ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩)
      (fun _ _ ↦ rfl)
  have hs2 : ∑ i : Fin u.length, φ (semigroupAct f (u.suffixAt i) x) =
      ∑ w' ∈ u.suffixes, φ (semigroupAct f w' x) := by
    exact Finset.sum_bij (fun (i : Fin u.length) _ ↦ u.suffixAt i)
      (fun i _ ↦ Word.mem_suffixes_iff.mpr (u.suffixAt_le i))
      (fun _ _ _ _ h ↦ Word.suffixAt_injective _ h)
      (fun w' hw' ↦ by
        obtain ⟨k, hk⟩ := (Word.suffixEquiv u).surjective ⟨w', Word.mem_suffixes_iff.mp hw'⟩
        exact ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩)
      (fun _ _ ↦ rfl)
  rw [hs1, wordBirkhoffSum_eq_sum_suffixAt, hs2, word_suffixes_singleton_mul,
    Finset.sum_insert (word_singleton_mul_not_mem_suffixes a u)]

private lemma wordsOfLength_succ_eq (m n : ℕ) (hn : 1 ≤ n) :
    wordsOfLength m (n + 1) = Finset.univ.biUnion fun a : Fin m ↦
      (wordsOfLength m n).image (Word.singleton a * ·) := by
  ext w
  rw [mem_wordsOfLength, Finset.mem_biUnion]
  constructor
  · intro hw
    have hw_ne : w.toList ≠ [] := w.ne_nil
    cases hlist : w.toList with
    | nil => exact absurd hlist hw_ne
    | cons a l =>
      have hl_len : l.length = n := by
        have := congrArg List.length hlist
        simp only [List.length_cons] at this
        have hwl : w.toList.length = w.length := rfl
        omega
      have hl_ne : l ≠ [] := fun h ↦ by subst h; simp at hl_len; omega
      let u : Word m := ⟨l, hl_ne⟩
      refine ⟨a, Finset.mem_univ a, Finset.mem_image.mpr ⟨u, mem_wordsOfLength.mpr hl_len, ?_⟩⟩
      apply Word.ext
      rw [Word.toList_mul, Word.toList_singleton, hlist]; rfl
  · rintro ⟨a, _, hw⟩
    rcases Finset.mem_image.mp hw with ⟨u, hu, rfl⟩
    rw [Word.length_mul, Word.length_singleton, mem_wordsOfLength.mp hu, add_comm]

/-- Sharp one-step repair for all `r ∈ (0, 1)` (including the integer boundary `n * r ∈ ℤ`):
for any compact metric space, continuous `φ` bounded by `|φ| ≤ M`, `0 < ε`, `0 < r < 1`, there is
`L ≥ 1` such that `Q_{n+1}(ε, r) ≤ max (Q_{n+1}^s(ε, r)) (L * exp M * Q_n^s(ε, r))` for all
`n ≥ 1`. -/
theorem semigroupRSpanPartitionSum_succ_le [CompactSpace X] [NeZero m] (f : Fin m → X → X)
    (φ : C(X, ℝ)) {M ε r : ℝ} (_hM0 : 0 ≤ M) (hM : ∀ x : X, |φ x| ≤ M) (hε : 0 < ε)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ n : ℕ, 1 ≤ n →
      semigroupRSpanPartitionSum f φ (n + 1) ε r ≤
        max (semigroupRSepPartitionSum f φ (n + 1) ε r)
          ((L : ℝ≥0∞) * ENNReal.ofReal (Real.exp M) * semigroupRSepPartitionSum f φ n ε r) := by
  classical
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · refine ⟨1, le_rfl, fun n _ ↦ ?_⟩
    have hz : semigroupRSpanPartitionSum f φ (n + 1) ε r = 0 := by
      simp [semigroupRSpanPartitionSum_def, wordRSpanPartitionSum_of_isEmpty]
    rw [hz]; exact bot_le
  obtain ⟨t, _, ht_fin, ht_cov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun (z : X) _ ↦ Metric.isOpen_ball) (fun z _ ↦ Set.mem_iUnion₂.mpr
      ⟨z, Set.mem_univ z, Metric.mem_ball_self (half_pos hε)⟩)
  let U : Finset X := ht_fin.toFinset
  have hU_ne : U.Nonempty := by
    obtain ⟨x₀⟩ := hne
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x₀))
    exact ⟨z, ht_fin.mem_toFinset.mpr hz⟩
  let L : ℕ := U.card
  have hL : 1 ≤ L := Finset.one_le_card.mpr hU_ne
  let eU : Fin L ≃ ↥U := U.equivFin.symm
  have hU_cov : ∀ y : X, ∃ j : Fin L, dist y (eU j).1 < ε / 2 := fun y ↦ by
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ y))
    refine ⟨eU.symm ⟨z, ht_fin.mem_toFinset.mpr hz⟩, ?_⟩
    simpa [Metric.mem_ball] using hyz
  refine ⟨L, hL, fun n hn ↦ ?_⟩
  by_cases hnot : ∀ k : ℤ, ((n + 1 : ℕ) : ℝ) * r ≠ k
  · exact (semigroupRSpanPartitionSum_le_sep_of_not_int f φ hε hr0.le hr1 hnot).trans
      (le_max_left _ _)
  push Not at hnot
  obtain ⟨k, hk⟩ := hnot
  have hword : ∀ a : Fin m, ∀ u ∈ wordsOfLength m n,
      wordRSpanPartitionSum f φ (Word.singleton a * u) ε r ≤
        (L : ℝ≥0∞) * ENNReal.ofReal (Real.exp M) * wordRSepPartitionSum f φ u ε r := by
    intro a u hu
    have hu_len : u.length = n := mem_wordsOfLength.mp hu
    let w : Word m := Word.singleton a * u
    have hw_len : w.length = n + 1 := by rw [Word.length_mul, Word.length_singleton, hu_len]; omega
    obtain ⟨B, hfin⟩ := IsWordRSeparated.finite_and_card_le f u hε hr0.le hr1
    let label : X → Fin L := fun x ↦ Classical.choose (hU_cov (semigroupAct f w x))
    have hE_bound : ∀ j : Fin L, ∃ F_j : Finset X,
        (∀ x : X, label x = j → ∃ y ∈ F_j, x ∈ wordRBall f y w ε r) ∧
        (∑ y ∈ F_j, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y))) ≤
          ENNReal.ofReal (Real.exp M) * wordRSepPartitionSum f φ u ε r := by
      intro j
      let A_j : Set X := {x : X | label x = j}
      rcases A_j.eq_empty_or_nonempty with hAj | ⟨x₀, hx₀⟩
      · refine ⟨∅, fun x hx ↦ ?_, by simp⟩
        have hxmem : x ∈ A_j := hx
        rw [hAj] at hxmem; exact False.elim hxmem
      · let S_j : Set ℕ := {s : ℕ | ∃ E : Finset X, (∀ z ∈ E, label z = j) ∧
            IsWordRSeparated f u ε r (E : Set X) ∧ E.card = s}
        have hSj_ne : S_j.Nonempty := ⟨1, {x₀}, fun z hz ↦ by
          rw [Finset.mem_singleton.mp hz]; exact hx₀,
          by simpa only [Finset.coe_singleton] using isWordRSeparated_singleton f u ε r x₀,
          Finset.card_singleton x₀⟩
        have hSj_bdd : BddAbove S_j := ⟨B, fun s ⟨E, _, hE, hs⟩ ↦ by
          obtain ⟨_, E₀, hE₀, hE₀_le⟩ := hfin hE
          have hEq : E = E₀ := Finset.coe_injective hE₀.symm
          rw [← hs, hEq]; exact hE₀_le⟩
        obtain ⟨E_j, hEj_lab, hEj_sep, hEj_card⟩ :
            ∃ E : Finset X, (∀ z ∈ E, label z = j) ∧ IsWordRSeparated f u ε r (E : Set X) ∧
              E.card = sSup S_j := Nat.sSup_mem hSj_ne hSj_bdd
        refine ⟨E_j, fun x hx_lab ↦ ?_, ?_⟩
        · by_contra hnot_cov
          simp only [not_exists, not_and] at hnot_cov
          have hxEj : x ∉ E_j := fun hx_mem ↦
            hnot_cov x hx_mem (self_mem_wordRBall x w hε hr0)
          have hEj_ins_sep : IsWordRSeparated f u ε r ((insert x E_j : Finset X) : Set X) := by
            have hge_w : ∀ z ∈ E_j, r * (w.length : ℝ) ≤
                ((w.suffixes.filter (fun w' ↦
                  ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' z))).card : ℝ) :=
              fun z hz ↦ not_mem_wordRBall_iff_card_ge.mp (fun hball ↦
                hnot_cov z hz hball)
            have hsame_w : ∀ z ∈ E_j,
                w.suffixes.filter (fun w' ↦
                  ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' z)) =
                u.suffixes.filter (fun w' ↦
                  ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' z)) := fun z hz ↦ by
              have hx_d := Classical.choose_spec (hU_cov (semigroupAct f w x))
              have hz_d := Classical.choose_spec (hU_cov (semigroupAct f w z))
              have hlab_eq : label x = label z := hx_lab.trans (hEj_lab z hz).symm
              change Classical.choose (hU_cov (semigroupAct f w x)) =
                Classical.choose (hU_cov (semigroupAct f w z)) at hlab_eq
              rw [hlab_eq] at hx_d
              have htri := dist_triangle (semigroupAct f w x)
                (eU (Classical.choose (hU_cov (semigroupAct f w z)))).1 (semigroupAct f w z)
              rw [dist_comm (eU _).1 (semigroupAct f w z)] at htri
              have hdist_lt : dist (semigroupAct f w x) (semigroupAct f w z) < ε := by linarith
              rw [show w = Word.singleton a * u from rfl, word_suffixes_singleton_mul,
                Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hdist_lt))]
            have hge_u : ∀ z ∈ E_j, r * (u.length : ℝ) <
                ((u.suffixes.filter (fun w' ↦
                  ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' z))).card : ℝ) := by
              intro z hz
              have h1 := hge_w z hz
              rw [hsame_w z hz, hw_len] at h1
              have hk' : ((n + 1 : ℕ) : ℝ) * r = (k : ℝ) := hk
              have hc : (k : ℝ) ≤ ((u.suffixes.filter (fun w' ↦
                  ε ≤ dist (semigroupAct f w' x) (semigroupAct f w' z))).card : ℝ) := by
                push_cast at hk'; linarith
              have hlt_u : r * (u.length : ℝ) < (k : ℝ) := by
                rw [hu_len]; push_cast at hk'; linarith
              exact hlt_u.trans_le hc
            intro a' ha' b' hb' hab'
            simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha' hb'
            rcases ha' with rfl | haE <;> rcases hb' with rfl | hbE
            · exact absurd rfl hab'
            · rw [lt_div_iff₀ (Nat.cast_pos.mpr u.length_pos)]; exact hge_u b' hbE
            · rw [lt_div_iff₀ (Nat.cast_pos.mpr u.length_pos)]
              simpa only [dist_comm] using hge_u a' haE
            · exact hEj_sep a' haE b' hbE hab'
          have hEj_ins_lab : ∀ z ∈ insert x E_j, label z = j := fun z hz ↦ by
            rcases Finset.mem_insert.mp hz with rfl | hzE
            · exact hx_lab
            · exact hEj_lab z hzE
          have hle : (insert x E_j).card ≤ sSup S_j :=
            le_csSup hSj_bdd ⟨insert x E_j, hEj_ins_lab, hEj_ins_sep, rfl⟩
          rw [Finset.card_insert_of_notMem hxEj, hEj_card] at hle
          omega
        · calc ∑ y ∈ E_j, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y))
              ≤ ∑ y ∈ E_j, ENNReal.ofReal (Real.exp M) *
                  ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ u y)) := by
                refine Finset.sum_le_sum fun y _ ↦ ?_
                rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
                refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
                rw [show w = Word.singleton a * u from rfl, wordBirkhoffSum_singleton_mul]
                linarith [(abs_le.mp (hM (semigroupAct f (Word.singleton a * u) y))).2]
            _ = ENNReal.ofReal (Real.exp M) *
                  ∑ y ∈ E_j, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ u y)) :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ ENNReal.ofReal (Real.exp M) * wordRSepPartitionSum f φ u ε r := by
                gcongr; exact finset_sum_le_wordRSepPartitionSum φ hEj_sep
    choose F_j hF_cov hF_sum using hE_bound
    let F : Finset X := Finset.univ.biUnion F_j
    have hF_span : IsWordRSpanning f w ε r (F : Set X) := fun x ↦ by
      obtain ⟨y, hy, hxy⟩ := hF_cov (label x) x rfl
      exact ⟨y, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨label x, Finset.mem_univ _, hy⟩), hxy⟩
    refine (wordRSpanPartitionSum_le φ hF_span).trans ?_
    have hbiu : ∀ s : Finset (Fin L),
        ∑ y ∈ s.biUnion F_j, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) ≤
        ∑ j ∈ s, ∑ y ∈ F_j j, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s' hj ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert hj]
        have huni : ∑ y ∈ F_j j ∪ s'.biUnion F_j,
            ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) ≤
            ∑ y ∈ F_j j, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) +
            ∑ y ∈ s'.biUnion F_j, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) := by
          rw [← Finset.sum_union_inter]
          exact le_self_add
        exact huni.trans (add_le_add le_rfl ih)
    calc ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y))
        ≤ ∑ j : Fin L, ∑ y ∈ F_j j, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) :=
          hbiu Finset.univ
      _ ≤ ∑ _j : Fin L, (ENNReal.ofReal (Real.exp M) * wordRSepPartitionSum f φ u ε r) :=
          Finset.sum_le_sum fun j _ ↦ hF_sum j
      _ = (L : ℝ≥0∞) * ENNReal.ofReal (Real.exp M) * wordRSepPartitionSum f φ u ε r := by
          simp [mul_assoc]
  refine le_trans ?_ (le_max_right _ _)
  rw [semigroupRSpanPartitionSum_def, semigroupRSepPartitionSum_def,
    wordsOfLength_succ_eq m n hn, Finset.sum_biUnion]
  · have hm0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    have hmt : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top m
    have hmul_inv : ((m : ℝ≥0∞) ^ (n + 1))⁻¹ = ((m : ℝ≥0∞) ^ n)⁻¹ * (m : ℝ≥0∞)⁻¹ := by
      rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero n hm0)) (Or.inl (ENNReal.pow_ne_top hmt))]
    rw [hmul_inv]
    calc ((m : ℝ≥0∞) ^ n)⁻¹ * (m : ℝ≥0∞)⁻¹ *
          ∑ a : Fin m, ∑ w ∈ (wordsOfLength m n).image (Word.singleton a * ·),
            wordRSpanPartitionSum f φ w ε r
        = ((m : ℝ≥0∞) ^ n)⁻¹ * ((m : ℝ≥0∞)⁻¹ *
            ∑ a : Fin m, ∑ u ∈ wordsOfLength m n,
              wordRSpanPartitionSum f φ (Word.singleton a * u) ε r) := by
          rw [mul_assoc]; congr 2
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_image fun u₁ _ u₂ _ hu ↦ ?_
          exact Word.ext (by
            have := congrArg Word.toList hu
            simpa [Word.toList_mul, Word.toList_singleton] using this)
      _ ≤ ((m : ℝ≥0∞) ^ n)⁻¹ * ((m : ℝ≥0∞)⁻¹ *
            ∑ _a : Fin m, ((L : ℝ≥0∞) * ENNReal.ofReal (Real.exp M) *
              ∑ u ∈ wordsOfLength m n, wordRSepPartitionSum f φ u ε r)) := by
          gcongr with a; rw [Finset.mul_sum]; exact Finset.sum_le_sum fun u hu ↦ hword a u hu
      _ = ((m : ℝ≥0∞) ^ n)⁻¹ * ((m : ℝ≥0∞)⁻¹ * (m : ℝ≥0∞) *
            ((L : ℝ≥0∞) * ENNReal.ofReal (Real.exp M) *
              ∑ u ∈ wordsOfLength m n, wordRSepPartitionSum f φ u ε r)) := by simp [mul_assoc]
      _ = (L : ℝ≥0∞) * ENNReal.ofReal (Real.exp M) *
            (((m : ℝ≥0∞) ^ n)⁻¹ * ∑ u ∈ wordsOfLength m n, wordRSepPartitionSum f φ u ε r) := by
          rw [ENNReal.inv_mul_cancel hm0 hmt, one_mul, mul_left_comm]
  · intro a₁ _ a₂ _ ha
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    rcases Finset.mem_image.mp hw₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp hw₂ with ⟨u₂, _, heq⟩
    have hhead := congrArg Word.toList heq
    simp only [Word.toList_mul, Word.toList_singleton, List.singleton_append, List.cons.injEq]
      at hhead
    exact ha hhead.1.symm

/-- Word-level upper bound comparing `(w, 2ε, 2r)`-separated sums to `(w, ε, r)`-spanning
sums with oscillation `δ` and uniform bound `M`: `Q_w^s(2ε, 2r) ≤ exp(|w| δ + 2 |w| r M) Q_w(ε, r)`.
-/
theorem wordRSepPartitionSum_two_mul_le [CompactSpace X] (f : Fin m → X → X) (φ : C(X, ℝ))
    (w : Word m) {M δ ε r : ℝ} (_hM0 : 0 ≤ M) (hM : ∀ x : X, |φ x| ≤ M) (hδ0 : 0 ≤ δ)
    (hosc : ∀ x y : X, dist x y ≤ ε → |φ x - φ y| ≤ δ) (hε : 0 < ε) (hr0 : 0 < r)
    (hr1 : 2 * r < 1) :
    wordRSepPartitionSum f φ w (2 * ε) (2 * r) ≤
      ENNReal.ofReal (Real.exp ((w.length : ℝ) * δ + 2 * (w.length : ℝ) * r * M)) *
        wordRSpanPartitionSum f φ w ε r := by
  classical
  rw [wordRSepPartitionSum_eq_iSup_finset f φ w (by positivity) (by positivity) hr1]
  let c : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp ((w.length : ℝ) * δ + 2 * (w.length : ℝ) * r * M))
  let d : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp (-((w.length : ℝ) * δ + 2 * (w.length : ℝ) * r * M)))
  have hcd : c * d = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  suffices hd : ∀ (E F : Finset X), IsWordRSeparated f w (2 * ε) (2 * r) (E : Set X) →
      IsWordRSpanning f w ε r (F : Set X) →
      ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) ≤
        c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) by
    refine iSup₂_le fun E hE ↦ ?_
    calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
        = c * (d * ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))) := by
          rw [← mul_assoc, hcd, one_mul]
      _ ≤ c * wordRSpanPartitionSum f φ w ε r := by
          gcongr
          refine le_iInf₂ fun F hF ↦ ?_
          calc d * ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
              ≤ d * (c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y))) := by
                gcongr; exact hd E F hE hF
            _ = ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) := by
                rw [← mul_assoc, mul_comm d c, hcd, one_mul]
  intro E F hE hF
  choose g hgF hxg using fun x : X ↦ hF x
  have hg_inj : Set.InjOn g (E : Set X) := fun x₁ hx₁ x₂ hx₂ hgx ↦ by
    by_contra hne
    have hsep := (isWordRSeparated_iff_mul.mp hE) x₁ hx₁ x₂ hx₂ hne
    let y : X := g x₁
    have hx₁_ball : x₁ ∈ wordRBall f y w ε r := hxg x₁
    have hx₂_ball : x₂ ∈ wordRBall f y w ε r := by simpa [y, hgx] using hxg x₂
    let A₁ := w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' y) (semigroupAct f w' x₁) < ε)
    let A₂ := w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' y) (semigroupAct f w' x₂) < ε)
    let D := w.suffixes.filter (fun w' ↦ 2 * ε ≤ dist (semigroupAct f w' x₁) (semigroupAct f w' x₂))
    have hdisj : Disjoint (A₁ ∩ A₂) D := Finset.disjoint_left.mpr fun w' hwA hwD ↦ by
      have h1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hwA).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_inter.mp hwA).2).2
      have h3 := (Finset.mem_filter.mp hwD).2
      have htri := dist_triangle (semigroupAct f w' x₁) (semigroupAct f w' y) (semigroupAct f w' x₂)
      rw [dist_comm (semigroupAct f w' x₁) (semigroupAct f w' y)] at htri
      linarith
    have hcard_sum : (A₁ ∩ A₂).card + D.card ≤ w.length := by
      rw [← Finset.card_union_of_disjoint hdisj, ← w.card_suffixes]
      exact Finset.card_le_card (Finset.union_subset
        (Finset.inter_subset_left.trans (Finset.filter_subset _ _)) (Finset.filter_subset _ _))
    have hA_inter : (w.length : ℝ) - 2 * r * (w.length : ℝ) < ((A₁ ∩ A₂).card : ℝ) := by
      have h1 : (1 - r) * (w.length : ℝ) < (A₁.card : ℝ) := mem_wordRBall_iff_mul.mp hx₁_ball
      have h2 : (1 - r) * (w.length : ℝ) < (A₂.card : ℝ) := mem_wordRBall_iff_mul.mp hx₂_ball
      have hcu : (A₁ ∪ A₂).card ≤ w.length := by
        rw [← w.card_suffixes]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have hinc := (Finset.card_union_add_card_inter A₁ A₂).symm
      have hincR : (A₁.card : ℝ) + (A₂.card : ℝ) = ((A₁ ∪ A₂).card : ℝ) + ((A₁ ∩ A₂).card : ℝ) :=
        by exact_mod_cast hinc
      have hcuR : ((A₁ ∪ A₂).card : ℝ) ≤ (w.length : ℝ) := Nat.cast_le.mpr hcu
      linarith
    have hsumR : ((A₁ ∩ A₂).card : ℝ) + (D.card : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast hcard_sum
    linarith
  have hdiff_bound : ∀ x : X,
      wordBirkhoffSum f φ w x - wordBirkhoffSum f φ w (g x) ≤
        (w.length : ℝ) * δ + 2 * (w.length : ℝ) * r * M := fun x ↦ by
    let A := w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' (g x)) (semigroupAct f w' x) < ε)
    let B := w.suffixes.filter (fun w' ↦ ¬ dist (semigroupAct f w' (g x)) (semigroupAct f w' x) < ε)
    have hpart : w.suffixes = A ∪ B := by
      ext w'; simp only [A, B, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h h' ↦ h' h
    have hB_card : (B.card : ℝ) ≤ r * (w.length : ℝ) := by
      have hlen := w.suffixes.card_filter_add_card_filter_not
        (fun w' ↦ dist (semigroupAct f w' (g x)) (semigroupAct f w' x) < ε)
      rw [w.card_suffixes] at hlen
      have hlenR : (A.card : ℝ) + (B.card : ℝ) = (w.length : ℝ) := by exact_mod_cast hlen
      have hA_gt : (1 - r) * (w.length : ℝ) < (A.card : ℝ) := mem_wordRBall_iff_mul.mp (hxg x)
      linarith
    have hA_card : (A.card : ℝ) ≤ (w.length : ℝ) := by
      rw [← w.card_suffixes]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hsum_word : ∀ y : X, wordBirkhoffSum f φ w y =
        ∑ w' ∈ w.suffixes, φ (semigroupAct f w' y) := fun y ↦ by
      rw [wordBirkhoffSum_eq_sum_suffixAt]
      exact Finset.sum_bij (fun (i : Fin w.length) _ ↦ w.suffixAt i)
        (fun i _ ↦ Word.mem_suffixes_iff.mpr (w.suffixAt_le i))
        (fun _ _ _ _ h ↦ Word.suffixAt_injective _ h)
        (fun w' hw' ↦ by
          obtain ⟨k, hk⟩ := (Word.suffixEquiv w).surjective ⟨w', Word.mem_suffixes_iff.mp hw'⟩
          exact ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_word x, hsum_word (g x), ← Finset.sum_sub_distrib, hpart, Finset.sum_union hdisj]
    have hsumA : ∑ w' ∈ A, (φ (semigroupAct f w' x) - φ (semigroupAct f w' (g x))) ≤
        (w.length : ℝ) * δ := by
      calc ∑ w' ∈ A, (φ (semigroupAct f w' x) - φ (semigroupAct f w' (g x)))
          ≤ ∑ _w' ∈ A, δ := Finset.sum_le_sum fun w' hw' ↦ by
            have hd := (Finset.mem_filter.mp hw').2
            rw [dist_comm] at hd; exact (le_abs_self _).trans (hosc _ _ hd.le)
        _ = (A.card : ℝ) * δ := by simp [_root_.nsmul_eq_mul]
        _ ≤ (w.length : ℝ) * δ := mul_le_mul_of_nonneg_right hA_card hδ0
    have hsumB : ∑ w' ∈ B, (φ (semigroupAct f w' x) - φ (semigroupAct f w' (g x))) ≤
        2 * (w.length : ℝ) * r * M := by
      calc ∑ w' ∈ B, (φ (semigroupAct f w' x) - φ (semigroupAct f w' (g x)))
          ≤ ∑ _w' ∈ B, (2 * M) := Finset.sum_le_sum fun w' _ ↦ by
            have h1 := (abs_le.mp (hM (semigroupAct f w' x))).2
            have h2 := (abs_le.mp (hM (semigroupAct f w' (g x)))).1
            linarith
        _ = (B.card : ℝ) * (2 * M) := by simp [_root_.nsmul_eq_mul]
        _ ≤ (r * (w.length : ℝ)) * (2 * M) := mul_le_mul_of_nonneg_right hB_card (by positivity)
        _ = 2 * (w.length : ℝ) * r * M := by ring
    exact add_le_add hsumA hsumB
  calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
      ≤ ∑ x ∈ E, c * ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w (g x))) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
        linarith [hdiff_bound x]
    _ = c * ∑ x ∈ E, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w (g x))) :=
        (Finset.mul_sum _ _ _).symm
    _ = c * ∑ y ∈ E.image g, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) := by
        rw [Finset.sum_image hg_inj]
    _ ≤ c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) := by
        have hsub : E.image g ⊆ F := fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
          exact Finset.mem_coe.mp (hgF x)
        have hsum : ∑ y ∈ E.image g, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) ≤
            ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w y)) :=
          Finset.sum_le_sum_of_subset hsub
        gcongr

/-- Averaged upper bound comparing `Q_n^s(2ε, 2r)` to `Q_n(ε, r)`:
`Q_n^s(2ε, 2r) ≤ exp(n δ + 2 n r M) Q_n(ε, r)` whenever `1 ≤ n`, `0 < ε`, `0 < r`, `2r < 1`. -/
theorem semigroupRSepPartitionSum_two_mul_le [CompactSpace X] (f : Fin m → X → X) (φ : C(X, ℝ))
    (n : ℕ) {M δ ε r : ℝ} (hM0 : 0 ≤ M) (hM : ∀ x : X, |φ x| ≤ M) (hδ0 : 0 ≤ δ)
    (hosc : ∀ x y : X, dist x y ≤ ε → |φ x - φ y| ≤ δ) (hε : 0 < ε) (hr0 : 0 < r)
    (hr1 : 2 * r < 1) :
    semigroupRSepPartitionSum f φ n (2 * ε) (2 * r) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * δ + 2 * (n : ℝ) * r * M)) *
        semigroupRSpanPartitionSum f φ n ε r := by
  rw [semigroupRSepPartitionSum_def, semigroupRSpanPartitionSum_def, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  simpa [mem_wordsOfLength.mp hw] using
    wordRSepPartitionSum_two_mul_le f φ w hM0 hM hδ0 hosc hε hr0 hr1

private lemma expGrowthSup_shift_le_max_mul {u v : ℕ → ℝ≥0∞} {K : ℝ≥0∞} (hK0 : K ≠ 0) (hKt : K ≠ ⊤)
    (hev : ∀ᶠ n : ℕ in atTop, u (n + 1) ≤ max (v (n + 1)) (K * v n)) :
    expGrowthSup u ≤ expGrowthSup v := by
  have hsup1 : expGrowthSup (fun n ↦ u (n + 1)) ≤
      expGrowthSup ((fun n ↦ v (n + 1)) ⊔ (fun n ↦ K * v n)) :=
    expGrowthSup_eventually_monotone hev
  rw [expGrowthSup_sup] at hsup1
  have hK_sup : expGrowthSup (fun _ ↦ K) = 0 := expGrowthSup_const hK0 hKt
  have hmul : expGrowthSup (fun n ↦ K * v n) ≤ expGrowthSup v := by
    have h1 := expGrowthSup_mul_le (u := fun _ ↦ K) (v := v)
      (.inl (hK_sup ▸ EReal.zero_ne_bot)) (.inl (hK_sup ▸ EReal.zero_ne_top))
    rw [hK_sup, zero_add] at h1
    exact h1
  have hs_u : expGrowthSup (fun n ↦ u (n + 1)) = expGrowthSup u := expGrowthSup_add_one' u
  have hs_v : expGrowthSup (fun n ↦ v (n + 1)) = expGrowthSup v := expGrowthSup_add_one' v
  rw [hs_u] at hsup1
  rw [hs_v] at hsup1
  exact hsup1.trans (max_le le_rfl hmul)

/-- First inequality of the fundamental spanning-vs-separated pressure theorem: for any compact
metric space, continuous generators, continuous `φ : C(X, ℝ)`, and `0 < r < 1`,
`P_r(f_0, ..., f_{m-1}, φ) ≤ P_r^s(f_0, ..., f_{m-1}, φ)`. -/
theorem semigroupRPressure_le_semigroupRSepPressure [CompactSpace X] [NeZero m]
    (f : Fin m → X → X) (φ : C(X, ℝ)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    semigroupRPressure f φ r ≤ semigroupRSepPressure f φ r := by
  rcases isEmpty_or_nonempty X with hEmpty | _hne
  · rw [semigroupRPressure_of_isEmpty]; exact bot_le
  obtain ⟨M, hM0, hM⟩ := exists_abs_le_of_continuous' φ
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨L, hL1, hstep⟩ := semigroupRSpanPartitionSum_succ_le f φ hM0 hM hε hr0 hr1
  let K : ℝ≥0∞ := (L : ℝ≥0∞) * ENNReal.ofReal (Real.exp M)
  have hK0 : K ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    (ENNReal.ofReal_pos.mpr (Real.exp_pos M)).ne'
  have hKt : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) ENNReal.ofReal_ne_top
  have hle : semigroupRPressureEps f φ ε r ≤ semigroupRSepPressureEps f φ ε r :=
    expGrowthSup_shift_le_max_mul hK0 hKt (eventually_ge_atTop 1 |>.mono hstep)
  exact hle.trans
    (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRSepPressureEps f φ ε' r) ε hε)

/-- Second inequality of the fundamental spanning-vs-separated pressure theorem: for any compact
metric space, `φ : C(X, ℝ)`, and `0 < r` with `2 * r < 1`,
`P_{2r}^s(f_0, ..., f_{m-1}, φ) ≤ P_r(f_0, ..., f_{m-1}, φ) + 2 ‖φ‖ r`. -/
theorem semigroupRSepPressure_two_mul_le_add [CompactSpace X] (f : Fin m → X → X) (φ : C(X, ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : 2 * r < 1) :
    semigroupRSepPressure f φ (2 * r) ≤ semigroupRPressure f φ r + ((2 * ‖φ‖ * r : ℝ) : EReal) := by
  have hM0 : 0 ≤ ‖φ‖ := norm_nonneg φ
  have hM : ∀ x : X, |φ x| ≤ ‖φ‖ := fun x ↦
    (Real.norm_eq_abs (φ x)).symm ▸ ContinuousMap.norm_coe_le_norm φ x
  have huc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous φ.continuous
  refine iSup₂_le fun ε₂ hε₂ ↦ ?_
  have hle_delta : ∀ δ > (0 : ℝ),
      semigroupRSepPressureEps f φ ε₂ (2 * r) ≤
        semigroupRPressure f φ r + ((δ + 2 * ‖φ‖ * r : ℝ) : EReal) := by
    intro δ hδ
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuous_iff.mp huc δ hδ
    let ε : ℝ := min (ε₂ / 2) (η / 2)
    have hε : 0 < ε := lt_min (half_pos hε₂) (half_pos hη)
    have hosc : ∀ x y : X, dist x y ≤ ε → |φ x - φ y| ≤ δ := fun x y hxy ↦
      (Real.dist_eq (φ x) (φ y) ▸ hη_uc (hxy.trans_lt ((min_le_right _ _).trans_lt
        (half_lt_self hη)))).le
    have h1 : semigroupRSepPressureEps f φ ε₂ (2 * r) ≤
        semigroupRSepPressureEps f φ (2 * ε) (2 * r) :=
      semigroupRSepPressureEps_antitone_eps f φ (2 * r) (by linarith [min_le_left (ε₂ / 2) (η / 2)])
    let w : ℕ → ℝ≥0∞ := fun n ↦ EReal.exp (((δ + 2 * r * ‖φ‖ : ℝ) : EReal) * (n : EReal))
    have hw_sup : expGrowthSup w = ((δ + 2 * r * ‖φ‖ : ℝ) : EReal) := expGrowthSup_exp
    have hpart : ∀ n : ℕ, semigroupRSepPartitionSum f φ n (2 * ε) (2 * r) ≤
        w n * semigroupRSpanPartitionSum f φ n ε r := fun n ↦ by
      have hexp : ENNReal.ofReal (Real.exp ((n : ℝ) * δ + 2 * (n : ℝ) * r * ‖φ‖)) = w n := by
        dsimp [w]
        have harg : (n : ℝ) * δ + 2 * (n : ℝ) * r * ‖φ‖ = (δ + 2 * r * ‖φ‖) * (n : ℝ) := by ring
        rw [harg, ← EReal.exp_coe, ← EReal.coe_natCast]
        rfl
      rw [← hexp]; exact semigroupRSepPartitionSum_two_mul_le f φ n hM0 hM hδ.le hosc hε hr0 hr1
    have h2 : semigroupRSepPressureEps f φ (2 * ε) (2 * r) ≤
        ((δ + 2 * r * ‖φ‖ : ℝ) : EReal) + semigroupRPressureEps f φ ε r := by
      calc semigroupRSepPressureEps f φ (2 * ε) (2 * r)
          ≤ expGrowthSup (w * fun n ↦ semigroupRSpanPartitionSum f φ n ε r) :=
            expGrowthSup_monotone hpart
        _ ≤ expGrowthSup w + semigroupRPressureEps f φ ε r :=
            expGrowthSup_mul_le (.inl (hw_sup ▸ EReal.coe_ne_bot _))
              (.inl (hw_sup ▸ EReal.coe_ne_top _))
        _ = ((δ + 2 * r * ‖φ‖ : ℝ) : EReal) + semigroupRPressureEps f φ ε r := by rw [hw_sup]
    have h3 : ((δ + 2 * r * ‖φ‖ : ℝ) : EReal) + semigroupRPressureEps f φ ε r ≤
        semigroupRPressure f φ r + ((δ + 2 * ‖φ‖ * r : ℝ) : EReal) := by
      rw [add_comm ((δ + 2 * r * ‖φ‖ : ℝ) : EReal)]
      exact add_le_add (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦
        semigroupRPressureEps f φ ε' r) ε hε) (EReal.coe_le_coe_iff.mpr (by linarith))
    exact (h1.trans h2).trans h3
  have htarget : ∀ δ > (0 : ℝ),
      semigroupRSepPressureEps f φ ε₂ (2 * r) ≤
        ((2 * ‖φ‖ * r : ℝ) : EReal) + semigroupRPressure f φ r + (δ : EReal) := fun δ hδ ↦ by
    have hsub := hle_delta δ hδ
    rw [show ((δ + 2 * ‖φ‖ * r : ℝ) : EReal) = (δ : EReal) + ((2 * ‖φ‖ * r : ℝ) : EReal) by
      norm_cast] at hsub
    simpa [add_assoc, add_comm, add_left_comm] using hsub
  have hle_sum : semigroupRSepPressureEps f φ ε₂ (2 * r) ≤
      ((2 * ‖φ‖ * r : ℝ) : EReal) + semigroupRPressure f φ r := by
    cases hrhs : ((2 * ‖φ‖ * r : ℝ) : EReal) + semigroupRPressure f φ r with
    | bot =>
      have h1 := htarget 1 one_pos
      rw [hrhs, EReal.bot_add] at h1; simpa using h1
    | top => exact le_top
    | coe x =>
      refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
      cases y with
      | bot => exact absurd hy not_lt_bot
      | top => exact le_top
      | coe z =>
        have hz : x < z := EReal.coe_lt_coe_iff.mp hy
        have h1 := htarget (z - x) (sub_pos.mpr hz)
        rw [hrhs, ← EReal.coe_add, show x + (z - x) = z by ring] at h1
        exact h1
  simpa [add_comm] using hle_sum

/-- Subtracted form of the fundamental spanning-vs-separated upper bound:
`P_{2r}^s(f_0, ..., f_{m-1}, φ) - 2 ‖φ‖ r ≤ P_r(f_0, ..., f_{m-1}, φ)`. -/
theorem semigroupRSepPressure_two_mul_sub_le [CompactSpace X] (f : Fin m → X → X) (φ : C(X, ℝ))
    {r : ℝ} (hr0 : 0 < r) (hr1 : 2 * r < 1) :
    semigroupRSepPressure f φ (2 * r) - ((2 * ‖φ‖ * r : ℝ) : EReal) ≤
      semigroupRPressure f φ r := by
  have h := semigroupRSepPressure_two_mul_le_add f φ hr0 hr1
  rw [sub_eq_add_neg, ← EReal.coe_neg, add_comm (semigroupRSepPressure f φ (2 * r))]
  exact (ereal_coe_add_le_iff' (-(2 * ‖φ‖ * r)) (semigroupRSepPressure f φ (2 * r))
    (semigroupRPressure f φ r)).mpr (by rw [neg_neg, add_comm]; exact h)

/-- For `m = 1` on a compact metric space with continuous `f 0` and continuous `φ : C(X, ℝ)`,
the free semigroup topological $r$-pressure converges to the Bowen--Walters topological pressure
`Dynamics.topologicalPressure (f 0) φ Set.univ` as $r \to 0^+$. -/
theorem tendsto_semigroupRPressure_fin_one {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {f : Fin 1 → Y → Y} (hf : ∀ i, Continuous (f i)) (φ : C(Y, ℝ)) :
    Tendsto (fun r ↦ semigroupRPressure f φ r) (𝓝[>] 0)
      (𝓝 (Dynamics.topologicalPressure (f 0) φ Set.univ)) := by
  have h_tend := tendsto_singleRPressure_topologicalPressure (hf 0) φ
  rw [tendsto_order] at h_tend ⊢
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨δ, hδ, hlt⟩ := Metric.mem_nhdsWithin_iff.mp (h_tend.1 a ha)
    filter_upwards [Ioo_mem_nhdsGT (half_pos (lt_min hδ one_pos))] with r hr
    have hr_lt : 2 * r < δ := by
      have h1 : r < min δ 1 / 2 := hr.2
      have h2 : min δ (1 : ℝ) ≤ δ := min_le_left δ 1
      linarith
    have hr2_pos : (0 : ℝ) < 2 * r := by linarith [hr.1]
    have hr2_ball : 2 * r ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr2_pos]
          exact hr_lt, hr2_pos⟩
    have ha_lt : a < singleRPressure (f 0) φ (2 * r) := hlt hr2_ball
    have hle : singleRPressure (f 0) φ (2 * r) ≤ semigroupRPressure f φ r :=
      singleRPressure_le_semigroupRPressure_of_lt (hf 0) φ hr.1 (by linarith [hr.1])
    exact ha_lt.trans_le hle
  · obtain ⟨δ, hδ, hgt⟩ := Metric.mem_nhdsWithin_iff.mp (h_tend.2 b hb)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with r hr
    have hr_half_ball : r / 2 ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi 0 :=
      ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr.1)]
          exact (half_lt_self hr.1).trans (hr.2.trans_le (min_le_left _ _)), half_pos hr.1⟩
    have hb_gt : singleRPressure (f 0) φ (r / 2) < b := hgt hr_half_ball
    have hle : semigroupRPressure f φ r ≤ singleRPressure (f 0) φ (r / 2) :=
      semigroupRPressure_le_singleRPressure_of_lt (hf 0) φ (half_pos hr.1) (half_lt_self hr.1)
    exact hle.trans_lt hb_gt

/-- For `m = 1` on a compact metric space with continuous `f 0` and continuous `φ : C(X, ℝ)`,
the free semigroup $r$-separated topological pressure `semigroupRSepPressure f φ r` converges to
the Bowen--Walters topological pressure `Dynamics.topologicalPressure (f 0) φ Set.univ` as
$r \to 0^+$. -/
theorem tendsto_semigroupRSepPressure_fin_one {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    {f : Fin 1 → Y → Y} (hf : ∀ i, Continuous (f i)) (φ : C(Y, ℝ)) :
    Tendsto (fun r ↦ semigroupRSepPressure f φ r) (𝓝[>] 0)
      (𝓝 (Dynamics.topologicalPressure (f 0) φ Set.univ)) := by
  have h_tend := tendsto_semigroupRPressure_fin_one hf φ
  rw [tendsto_order] at h_tend ⊢
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [h_tend.1 a ha, Ioo_mem_nhdsGT one_pos] with r hlt hr
    exact hlt.trans_le (semigroupRPressure_le_semigroupRSepPressure f φ hr.1 hr.2)
  · have h_tend_half : Tendsto (fun r ↦ semigroupRPressure f φ (r / 2)) (𝓝[>] 0)
        (𝓝 (Dynamics.topologicalPressure (f 0) φ Set.univ)) := by
      have hdiv : Tendsto (fun r : ℝ ↦ r / 2) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨by
          have hc : Continuous (fun r : ℝ ↦ r / 2) := continuous_id.div_const 2
          have ht : Tendsto (fun r : ℝ ↦ r / 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) / 2)) :=
            hc.continuousAt.tendsto
          have hz : (0 : ℝ) / 2 = 0 := zero_div 2
          rw [hz] at ht
          exact tendsto_nhdsWithin_of_tendsto_nhds ht,
          eventually_mem_nhdsWithin.mono fun _ hr ↦ half_pos hr⟩
      exact (tendsto_semigroupRPressure_fin_one hf φ).comp hdiv
    cases b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      obtain ⟨y, hy_gt⟩ : ∃ y : ℝ, Dynamics.topologicalPressure (f 0) φ Set.univ < (y : EReal) := by
        cases hp : Dynamics.topologicalPressure (f 0) φ Set.univ with
        | bot => exact ⟨0, EReal.bot_lt_coe 0⟩
        | top => rw [hp] at hb; exact absurd hb (lt_irrefl _)
        | coe p => exact ⟨p + 1, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
      have hev_p : ∀ᶠ r in 𝓝[>] (0 : ℝ), semigroupRPressure f φ (r / 2) < (y : EReal) :=
        (tendsto_order.mp h_tend_half).2 (y : EReal) hy_gt
      have hev_n : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖φ‖ * r < 1 := by
        have hc : Continuous (fun r : ℝ ↦ ‖φ‖ * r) := continuous_const.mul continuous_id'
        have ht : Tendsto (fun r : ℝ ↦ ‖φ‖ * r) (𝓝 (0 : ℝ)) (𝓝 (‖φ‖ * 0)) := hc.continuousAt.tendsto
        rw [mul_zero] at ht
        exact (tendsto_nhdsWithin_of_tendsto_nhds ht).eventually (gt_mem_nhds one_pos)
      filter_upwards [hev_p, hev_n, Ioo_mem_nhdsGT one_pos] with r hr_p hr_n hr
      have hle := semigroupRSepPressure_two_mul_le_add f φ (r := r / 2) (half_pos hr.1)
        (by linarith [hr.2])
      rw [show 2 * (r / 2) = r by ring, show 2 * ‖φ‖ * (r / 2) = ‖φ‖ * r by ring] at hle
      exact hle.trans_lt ((EReal.add_lt_add_of_lt_of_le hr_p le_rfl (EReal.coe_ne_bot _)
        (EReal.coe_ne_top _)).trans (by rw [← EReal.coe_add]; exact EReal.coe_lt_top _))
    | coe x =>
      have hlt_x : Dynamics.topologicalPressure (f 0) φ Set.univ < (x : EReal) := hb
      obtain ⟨y, hy_gt, hy_lt⟩ : ∃ y : ℝ,
          Dynamics.topologicalPressure (f 0) φ Set.univ < (y : EReal) ∧ y < x := by
        cases hp : Dynamics.topologicalPressure (f 0) φ Set.univ with
        | bot => exact ⟨x - 1, EReal.bot_lt_coe _, by linarith⟩
        | top => rw [hp] at hlt_x; exact absurd hlt_x not_top_lt
        | coe p => exact ⟨(p + x) / 2, EReal.coe_lt_coe_iff.mpr (by
            have := EReal.coe_lt_coe_iff.mp (hp ▸ hlt_x); linarith), by
            have := EReal.coe_lt_coe_iff.mp (hp ▸ hlt_x); linarith⟩
      have hev_p : ∀ᶠ r in 𝓝[>] (0 : ℝ), semigroupRPressure f φ (r / 2) < (y : EReal) :=
        (tendsto_order.mp h_tend_half).2 (y : EReal) hy_gt
      have hev_n : ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖φ‖ * r < x - y := by
        have hc : Continuous (fun r : ℝ ↦ ‖φ‖ * r) := continuous_const.mul continuous_id'
        have ht : Tendsto (fun r : ℝ ↦ ‖φ‖ * r) (𝓝 (0 : ℝ)) (𝓝 (‖φ‖ * 0)) := hc.continuousAt.tendsto
        rw [mul_zero] at ht
        exact (tendsto_nhdsWithin_of_tendsto_nhds ht).eventually (gt_mem_nhds (sub_pos.mpr hy_lt))
      filter_upwards [hev_p, hev_n, Ioo_mem_nhdsGT one_pos] with r hr_p hr_n hr
      have hle := semigroupRSepPressure_two_mul_le_add f φ (r := r / 2) (half_pos hr.1)
        (by linarith [hr.2])
      rw [show 2 * (r / 2) = r by ring, show 2 * ‖φ‖ * (r / 2) = ‖φ‖ * r by ring] at hle
      have hsum_lt : (y : EReal) + ((‖φ‖ * r : ℝ) : EReal) < (x : EReal) := by
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
      exact hle.trans_lt ((EReal.add_lt_add_of_lt_of_le hr_p le_rfl (EReal.coe_ne_bot _)
        (EReal.coe_ne_top _)).trans hsum_lt)

end SeparatedSets

end Papers.arxiv_2012_15457
