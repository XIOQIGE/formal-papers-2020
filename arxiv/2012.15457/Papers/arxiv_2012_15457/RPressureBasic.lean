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

public import Papers.arxiv_2012_15457.SingleMapRPressure
public import Papers.arxiv_2012_15457.FreeSemigroupPressure
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Topological $r$-Pressure of Free Semigroup Actions: Foundations and $m = 1$ Comparisons

This module formalizes Section 3 (spanning sets, $Q_w$, $Q_n$, $r_w$, $r_n$, Definition 3.1,
and Remarks 3.1–3.2) of Yinan Zheng and Qian Xiao, *Topological $R$-pressure and topological
pressure of free semigroup actions* (`arXiv:2012.15457v1`), under standard Lean axioms:

1. **Free semigroup $r$-Bowen balls, spanning sets, and partition sums**: `wordRBall`,
   `IsWordRSpanning`, `wordRSpanPartitionSum`, `semigroupRSpanPartitionSum`, `wordRSpanCard`,
   `semigroupRSpanCard`, and elementary inequalities (scale antitonicity, norm bounds,
   zero-potential reduction).
2. **Topological $r$-pressure $P_r$, $r$-entropy $h_r$, and $m = 1$ comparisons**:
   `semigroupRPressureEps`, `semigroupRPressure`, `semigroupREntropyEps`, `semigroupREntropy`,
   `freeSemigroupEntropy`, `semigroupRPressure_le_freeSemigroupPressure`, `semigroupRPressure_zero`,
   and the `m = 1` comparison theorems (exact equality for surjective maps and unconditional
   two-sided $r$-shift sandwiches).

## Main declarations

- `Papers.«arxiv-2012.15457».wordRBall`, `Papers.«arxiv-2012.15457».IsWordRSpanning`,
  `Papers.«arxiv-2012.15457».wordRSpanPartitionSum`,
  `Papers.«arxiv-2012.15457».semigroupRSpanPartitionSum`,
  `Papers.«arxiv-2012.15457».wordRSpanCard`, `Papers.«arxiv-2012.15457».semigroupRSpanCard`.
- `Papers.«arxiv-2012.15457».semigroupRPressureEps`,
  `Papers.«arxiv-2012.15457».semigroupRPressure`, `Papers.«arxiv-2012.15457».semigroupREntropy`,
  `Papers.«arxiv-2012.15457».freeSemigroupEntropy`,
  `Papers.«arxiv-2012.15457».semigroupRPressure_le_freeSemigroupPressure`,
  `Papers.«arxiv-2012.15457».semigroupRPressure_fin_one_of_surjective`,
  `Papers.«arxiv-2012.15457».semigroupRPressure_le_singleRPressure_of_lt`,
  `Papers.«arxiv-2012.15457».singleRPressure_le_semigroupRPressure_of_lt`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.15457v1`), Section 3
(lines 264–325):

- Lines 267–285 (`B`, spanning sets, `Q_w`, `Q_n`): `wordRBall`, `IsWordRSpanning`,
  `wordRSpanPartitionSum`, `semigroupRSpanPartitionSum`.
- Lines 287–309 (`r_w`, `r_n`, Remark 3.1(1)–(3)): `wordRSpanCard`, `semigroupRSpanCard`,
  `semigroupRSpanPartitionSum_antitone_eps`, `wordRSpanPartitionSum_pos`,
  `wordRSpanPartitionSum_le_exp_mul_card`, `semigroupRSpanPartitionSum_pos`,
  `semigroupRSpanPartitionSum_le_exp_mul_card`, `wordRSpanPartitionSum_zero`,
  `semigroupRSpanPartitionSum_zero`.
- Lines 312–324 (Definition 3.1, Remark 3.2): `semigroupRPressureEps`, `semigroupRPressure`,
  `semigroupREntropy`, `freeSemigroupEntropy`, `semigroupRPressure_le_freeSemigroupPressure`,
  `semigroupRPressure_fin_one_of_surjective`, `semigroupRPressure_le_singleRPressure_of_lt`,
  `singleRPressure_le_semigroupRPressure_of_lt`.

## Formalization notes

When $m = 1$ without surjectivity, $S_w \varphi(x)$ omits the initial point $x$, giving a bounded
$2\|\varphi\|$ difference and a $1/n$ shift in the fraction of $\varepsilon$-close iterates handled
by `semigroupRPressure_le_singleRPressure_of_lt` and `singleRPressure_le_semigroupRPressure_of_lt`.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology UniformSpace
open scoped Uniformity SetRel NNReal

namespace Papers.arxiv_2012_15457

section AuxLemmas

private lemma exists_abs_le_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (φ : C(X, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : X, |φ x| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image φ.continuous).isBounded
  refine ⟨max M 0, le_max_right _ _, fun x ↦ (?_ : |φ x| ≤ M).trans (le_max_left _ _)⟩
  simpa [Real.norm_eq_abs] using hM (φ x) (mem_image_of_mem φ (mem_univ x))

private lemma exists_real_between_lt_coe {a : EReal} {β : ℝ} (h : a < (β : EReal)) :
    ∃ γ : ℝ, a < (γ : EReal) ∧ γ < β := by
  induction a with
  | bot => exact ⟨β - 1, EReal.bot_lt_coe _, by linarith⟩
  | top => exact absurd h not_top_lt
  | coe α =>
    have hα : α < β := EReal.coe_lt_coe_iff.mp h
    exact ⟨(α + β) / 2, EReal.coe_lt_coe_iff.mpr (by linarith), by linarith⟩

private lemma ereal_exp_nat_le_of_le {γ β : ℝ} {k n : ℕ} (h : γ * (k : ℝ) ≤ β * (n : ℝ)) :
    EReal.exp ((γ : EReal) * (k : EReal)) ≤ EReal.exp ((β : EReal) * (n : EReal)) := by
  rw [← EReal.coe_natCast, ← EReal.coe_natCast, ← EReal.coe_mul, ← EReal.coe_mul, EReal.exp_coe,
    EReal.exp_coe]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)

private lemma expGrowthSup_add_one (u : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ u (n + 1)) = expGrowthSup u := by
  apply le_antisymm <;> rw [expGrowthSup_le_iff] <;> intro b hb
  · induction b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn)]
    | coe β =>
      obtain ⟨γ, hγ_gt, hγ_lt⟩ := exists_real_between_lt_coe hb
      obtain ⟨N, hN⟩ := exists_nat_ge (γ / (β - γ))
      filter_upwards [(tendsto_add_atTop_nat 1).eventually (eventually_le_exp hγ_gt),
        eventually_ge_atTop N] with n hn hnN
      have h1 : γ ≤ (β - γ) * (n : ℝ) := ((div_le_iff₀ (sub_pos.mpr hγ_lt)).mp hN).trans
        ((by gcongr : (N : ℝ) * _ ≤ (n : ℝ) * _).trans_eq (mul_comm _ _))
      exact hn.trans (ereal_exp_nat_le_of_le (by push_cast; linarith))
  · induction b with
    | bot => exact absurd hb not_lt_bot
    | top =>
      filter_upwards [eventually_ge_atTop 1] with n hn
      simp [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hn)]
    | coe β =>
      obtain ⟨γ, hγ_gt, hγ_lt⟩ := exists_real_between_lt_coe hb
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
      exact hstep.trans (ereal_exp_nat_le_of_le (by rw [hcast]; linarith))

private lemma tendsto_nhdsGT_zero_biSup_of_antitone {g : ℝ → EReal} (hg : Antitone g) :
    Tendsto g (𝓝[>] 0) (𝓝 (⨆ ε > (0 : ℝ), g ε)) := by
  refine tendsto_order.mpr ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨ε₀, hb'⟩ := lt_iSup_iff.mp hb; obtain ⟨hε₀, hbε₀⟩ := lt_iSup_iff.mp hb'
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using hbε₀.trans_le (hg hε.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) using
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ g r) ε hε).trans_lt hb

private lemma finset_sum_eq_tsum_set {X : Type*} {g : X → ℝ≥0∞} (E : Finset X) {S : Set X}
    (hES : (E : Set X) = S) : ∑ x ∈ E, g x = ∑' x : S, g x.1 := by
  subst hES; rw [tsum_fintype]
  exact (Finset.sum_bij (fun (x : (E : Set X)) _ ↦ x.1) (fun x _ ↦ x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma ereal_coe_add_le_iff (c : ℝ) (x y : EReal) :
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

end AuxLemmas

/-! ### Part 1: Free semigroup $r$-Bowen balls, spanning sets, and partition sums -/

section WordRBallAndSpanning

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X]

/-- Free semigroup $r$-Bowen ball $B(x, w, \varepsilon, r, f_0, \ldots, f_{m-1})$, consisting of
points $y \in X$ whose images along suffixes $w' \le w$ stay $\varepsilon$-close to those of $x$
for strictly more than $(1 - r)|w|$ suffixes. -/
def wordRBall (f : Fin m → X → X) (x : X) (w : Word m) (ε r : ℝ) : Set X :=
  {y : X | 1 - r <
    ((w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' x) (semigroupAct f w' y) < ε)).card :
      ℝ) / (w.length : ℝ)}

/-- Definitional unfolding of `wordRBall`. -/
theorem wordRBall_def (f : Fin m → X → X) (x : X) (w : Word m) (ε r : ℝ) :
    wordRBall f x w ε r = {y : X | 1 - r <
      ((w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' x) (semigroupAct f w' y) < ε)).card :
        ℝ) / (w.length : ℝ)} := rfl

/-- Membership characterization for `wordRBall`. -/
@[simp, grind =]
theorem mem_wordRBall_iff {f : Fin m → X → X} {x y : X} {w : Word m} {ε r : ℝ} :
    y ∈ wordRBall f x w ε r ↔ 1 - r <
      ((w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' x) (semigroupAct f w' y) < ε)).card :
        ℝ) / (w.length : ℝ) := Iff.rfl

/-- Multiplicative membership characterization for `wordRBall`. -/
theorem mem_wordRBall_iff_mul {f : Fin m → X → X} {x y : X} {w : Word m} {ε r : ℝ} :
    y ∈ wordRBall f x w ε r ↔ (1 - r) * (w.length : ℝ) <
      ((w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' x) (semigroupAct f w' y) < ε)).card :
        ℝ) := by
  rw [mem_wordRBall_iff, lt_div_iff₀ (Nat.cast_pos.mpr w.length_pos)]

/-- Symmetry of membership in `wordRBall` between center and test point. -/
theorem mem_wordRBall_comm {f : Fin m → X → X} {x y : X} {w : Word m} {ε r : ℝ} :
    y ∈ wordRBall f x w ε r ↔ x ∈ wordRBall f y w ε r := by
  simp only [mem_wordRBall_iff, dist_comm]

/-- Every center `x` lies in `wordRBall f x w ε r` when `0 < ε` and `0 < r`. -/
theorem self_mem_wordRBall {f : Fin m → X → X} (x : X) (w : Word m) {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) : x ∈ wordRBall f x w ε r := by
  rw [mem_wordRBall_iff_mul]
  have hfilt : w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' x) (semigroupAct f w' x) < ε) =
      w.suffixes := Finset.filter_eq_self.mpr fun _ _ ↦ by simpa using hε
  rw [hfilt, w.card_suffixes]
  have hlen : (0 : ℝ) < w.length := Nat.cast_pos.mpr w.length_pos
  nlinarith

/-- Monotonicity of `wordRBall` in the radius parameter `ε`. -/
theorem wordRBall_mono_eps {f : Fin m → X → X} {x : X} {w : Word m} {ε₁ ε₂ r : ℝ} (hε : ε₁ ≤ ε₂) :
    wordRBall f x w ε₁ r ⊆ wordRBall f x w ε₂ r := fun _ hy ↦
  (mem_wordRBall_iff.mp hy).trans_le <| div_le_div_of_nonneg_right
    (Nat.cast_le.mpr <| Finset.card_le_card fun _ hi ↦
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, (Finset.mem_filter.mp hi).2.trans_le hε⟩)
    (Nat.cast_nonneg w.length)

/-- Monotonicity of `wordRBall` in the proportion parameter `r`. -/
theorem wordRBall_mono_r {f : Fin m → X → X} {x : X} {w : Word m} {ε r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    wordRBall f x w ε r₁ ⊆ wordRBall f x w ε r₂ := fun _ hy ↦ by
  rw [mem_wordRBall_iff] at hy ⊢; linarith

/-- The strict `wordDist` ball `{y | wordDist f w x y < ε}` is contained in `wordRBall f x w ε r`
whenever `0 < r`. -/
theorem wordDist_ball_subset_wordRBall {f : Fin m → X → X} {x : X} {w : Word m} (ε : ℝ) {r : ℝ}
    (hr : 0 < r) : {y : X | wordDist f w x y < ε} ⊆ wordRBall f x w ε r := by
  intro y hy
  rw [mem_wordRBall_iff_mul]
  have hfilt : w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' x) (semigroupAct f w' y) < ε) =
      w.suffixes := Finset.filter_eq_self.mpr fun w' hw' ↦
    (dist_semigroupAct_le_wordDist f (Word.mem_suffixes_iff.mp hw') x y).trans_lt hy
  rw [hfilt, w.card_suffixes]
  have hlen : (0 : ℝ) < w.length := Nat.cast_pos.mpr w.length_pos
  nlinarith

/-- Openness of `wordRBall f x w ε r` when every generator `f i` is continuous. -/
theorem isOpen_wordRBall {f : Fin m → X → X} (hf : ∀ i, Continuous (f i)) (x : X) (w : Word m)
    (ε r : ℝ) : IsOpen (wordRBall f x w ε r) := by
  rw [isOpen_iff_forall_mem_open]
  intro y hy
  let S : Finset (Word m) :=
    w.suffixes.filter (fun w' ↦ dist (semigroupAct f w' x) (semigroupAct f w' y) < ε)
  refine ⟨⋂ w' ∈ S, {z : X | dist (semigroupAct f w' x) (semigroupAct f w' z) < ε}, fun z hz ↦ ?_,
    isOpen_biInter_finset fun w' _ ↦
      isOpen_Iio.preimage (continuous_const.dist (continuous_semigroupAct hf w')),
    Set.mem_iInter₂.mpr fun w' hw' ↦ (Finset.mem_filter.mp hw').2⟩
  rw [mem_wordRBall_iff] at hy ⊢
  refine hy.trans_le (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg w.length))
  exact Nat.cast_le.mpr <| Finset.card_le_card fun w' hw' ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw').1, Set.mem_iInter₂.mp hz w' hw'⟩

/-- `(w, ε, r, f_0, ..., f_{m-1})`-spanning subset predicate for `X`. -/
def IsWordRSpanning (f : Fin m → X → X) (w : Word m) (ε r : ℝ) (F : Set X) : Prop :=
  ∀ x : X, ∃ y ∈ F, x ∈ wordRBall f y w ε r

/-- Definitional unfolding of `IsWordRSpanning`. -/
theorem isWordRSpanning_def (f : Fin m → X → X) (w : Word m) (ε r : ℝ) (F : Set X) :
    IsWordRSpanning f w ε r F = (∀ x : X, ∃ y ∈ F, x ∈ wordRBall f y w ε r) := rfl

/-- Characterization of `(w, ε, r, f_0, ..., f_{m-1})`-spanning subsets. -/
@[simp, grind =]
theorem isWordRSpanning_iff {f : Fin m → X → X} {w : Word m} {ε r : ℝ} {F : Set X} :
    IsWordRSpanning f w ε r F ↔ ∀ x : X, ∃ y ∈ F, x ∈ wordRBall f y w ε r := Iff.rfl

/-- Superset monotonicity of `IsWordRSpanning`. -/
theorem IsWordRSpanning.mono_set {f : Fin m → X → X} {w : Word m} {ε r : ℝ} {F₁ F₂ : Set X}
    (hF : F₁ ⊆ F₂) (h : IsWordRSpanning f w ε r F₁) : IsWordRSpanning f w ε r F₂ :=
  fun x ↦ let ⟨y, hy, hx⟩ := h x; ⟨y, hF hy, hx⟩

/-- Radius monotonicity of `IsWordRSpanning`. -/
theorem IsWordRSpanning.mono_eps {f : Fin m → X → X} {w : Word m} {ε₁ ε₂ r : ℝ} (hε : ε₁ ≤ ε₂)
    {F : Set X} (h : IsWordRSpanning f w ε₁ r F) : IsWordRSpanning f w ε₂ r F :=
  fun x ↦ let ⟨y, hy, hx⟩ := h x; ⟨y, hy, wordRBall_mono_eps hε hx⟩

/-- Proportion monotonicity of `IsWordRSpanning`. -/
theorem IsWordRSpanning.mono_r {f : Fin m → X → X} {w : Word m} {ε r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    {F : Set X} (h : IsWordRSpanning f w ε r₁ F) : IsWordRSpanning f w ε r₂ F :=
  fun x ↦ let ⟨y, hy, hx⟩ := h x; ⟨y, hy, wordRBall_mono_r hr hx⟩

/-- Every `(w, ε')`-spanning set with `ε' < ε` is `(w, ε, r)`-spanning whenever `0 < r`. -/
theorem IsWordRSpanning.of_isWordSpanning_of_lt {f : Fin m → X → X} {w : Word m} {ε' ε r : ℝ}
    (hε : ε' < ε) (hr : 0 < r) {F : Set X} (hF : IsWordSpanning f w ε' F) :
    IsWordRSpanning f w ε r F := fun x ↦ by
  obtain ⟨y, hy, hdist⟩ := hF x
  rw [wordDist_comm] at hdist
  exact ⟨y, hy, wordDist_ball_subset_wordRBall ε hr (hdist.trans_lt hε)⟩

/-- For `0 < ε` and `0 < r`, `Set.univ` is `(w, ε, r)`-spanning. -/
theorem isWordRSpanning_univ (f : Fin m → X → X) (w : Word m) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    IsWordRSpanning f w ε r Set.univ :=
  fun x ↦ ⟨x, Set.mem_univ x, self_mem_wordRBall x w hε hr⟩

/-- On a compact space with continuous generators, any `(w, ε, r)`-spanning set contains a finite
`(w, ε, r)`-spanning `Finset X`. -/
theorem IsWordRSpanning.exists_finset_subset [CompactSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) {w : Word m} {ε r : ℝ} {F : Set X}
    (hF : IsWordRSpanning f w ε r F) :
    ∃ F₀ : Finset X, (F₀ : Set X) ⊆ F ∧ IsWordRSpanning f w ε r (F₀ : Set X) := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ y ∈ F, wordRBall f y w ε r := fun x _ ↦ by
    obtain ⟨y, hy, hx⟩ := hF x
    exact Set.mem_iUnion₂.mpr ⟨y, hy, hx⟩
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    isCompact_univ.elim_finite_subcover_image (fun y _ ↦ isOpen_wordRBall hf y w ε r) hcov
  refine ⟨ht_fin.toFinset, ?_, fun x ↦ ?_⟩
  · simpa using ht_sub
  · obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x))
    exact ⟨y, by simpa using hy, hx⟩

/-- On a compact space with continuous generators, a finite `(w, ε, r)`-spanning `Finset X`
exists whenever `0 < ε` and `0 < r`. -/
theorem exists_finset_isWordRSpanning [CompactSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) (w : Word m) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ F : Finset X, IsWordRSpanning f w ε r (F : Set X) := by
  obtain ⟨F₀, _, hF₀⟩ := (isWordRSpanning_univ f w hε hr).exists_finset_subset hf
  exact ⟨F₀, hF₀⟩

end WordRBallAndSpanning

section SpanPartitionSumsAndRPressure

variable {m : ℕ} {X : Type*} [PseudoMetricSpace X]

/-- Word $(w, \varepsilon, r)$-spanning partition sum
$Q_w(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r)$ in `ℝ≥0∞`. -/
noncomputable def wordRSpanPartitionSum (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (ε r : ℝ) :
    ℝ≥0∞ :=
  ⨅ (F : Finset X) (_ : IsWordRSpanning f w ε r (F : Set X)),
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))

/-- Definitional unfolding of `wordRSpanPartitionSum`. -/
theorem wordRSpanPartitionSum_def (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (ε r : ℝ) :
    wordRSpanPartitionSum f φ w ε r =
      ⨅ (F : Finset X) (_ : IsWordRSpanning f w ε r (F : Set X)),
        ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) := rfl

/-- Every finite `(w, ε, r)`-spanning `Finset X` bounds `wordRSpanPartitionSum` from above. -/
theorem wordRSpanPartitionSum_le {f : Fin m → X → X} (φ : X → ℝ) {w : Word m} {ε r : ℝ}
    {F : Finset X} (hF : IsWordRSpanning f w ε r (F : Set X)) :
    wordRSpanPartitionSum f φ w ε r ≤
      ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) :=
  iInf₂_le (f := fun (F : Finset X) (_ : IsWordRSpanning f w ε r (F : Set X)) ↦
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))) F hF

/-- On a compact space with continuous generators, `wordRSpanPartitionSum` equals the infimum over
arbitrary `(w, ε, r)`-spanning subsets `F : Set X` of `∑' x : F, exp(S_w φ(x))`. -/
theorem wordRSpanPartitionSum_eq_iInf_set [CompactSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) (φ : X → ℝ) (w : Word m) (ε r : ℝ) :
    wordRSpanPartitionSum f φ w ε r = ⨅ (F : Set X) (_ : IsWordRSpanning f w ε r F),
      ∑' x : F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x.1)) := by
  let u : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
  refine le_antisymm (le_iInf₂ fun F hF ↦ ?_) (le_iInf₂ fun F hF ↦ ?_)
  · obtain ⟨F₀, hF₀_sub, hF₀_span⟩ := hF.exists_finset_subset hf
    refine (wordRSpanPartitionSum_le φ hF₀_span).trans ?_
    calc ∑ x ∈ F₀, u x = ∑' x : (F₀ : Set X), u (Set.inclusion hF₀_sub x) :=
          (Finset.tsum_subtype F₀ u).symm
      _ ≤ ∑' y : F, u y :=
          tsum_comp_le_tsum_of_injective (Set.inclusion_injective hF₀_sub) (fun y ↦ u y)
  · exact (iInf₂_le (f := fun (G : Set X) (_ : IsWordRSpanning f w ε r G) ↦ ∑' x : G, u x)
      (F : Set X) hF).trans_eq (Finset.tsum_subtype F u)

/-- Averaged $r$-spanning partition sum $Q_n(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r) =
m^{-n} \sum_{|w| = n} Q_w(f_0, \ldots, f_{m-1}, \varphi, \varepsilon, r)$. -/
noncomputable def semigroupRSpanPartitionSum (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (ε r : ℝ) :
    ℝ≥0∞ :=
  ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordRSpanPartitionSum f φ w ε r

/-- Definitional unfolding of `semigroupRSpanPartitionSum`. -/
theorem semigroupRSpanPartitionSum_def (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (ε r : ℝ) :
    semigroupRSpanPartitionSum f φ n ε r =
      ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordRSpanPartitionSum f φ w ε r := rfl

/-- Minimum extended cardinality $r_w(f_0, \ldots, f_{m-1}, \varepsilon, r)$ in `ℝ≥0∞` of a
`(w, ε, r)`-spanning subset of `X`. -/
noncomputable def wordRSpanCard (f : Fin m → X → X) (w : Word m) (ε r : ℝ) : ℝ≥0∞ :=
  ⨅ (F : Set X) (_ : IsWordRSpanning f w ε r F), (F.encard : ℝ≥0∞)

/-- Definitional unfolding of `wordRSpanCard`. -/
theorem wordRSpanCard_def (f : Fin m → X → X) (w : Word m) (ε r : ℝ) :
    wordRSpanCard f w ε r = ⨅ (F : Set X) (_ : IsWordRSpanning f w ε r F), (F.encard : ℝ≥0∞) := rfl

/-- Every `(w, ε, r)`-spanning set bounds `wordRSpanCard` from above. -/
theorem wordRSpanCard_le_of_isWordRSpanning {f : Fin m → X → X} {w : Word m} {ε r : ℝ}
    {F : Set X} (hF : IsWordRSpanning f w ε r F) : wordRSpanCard f w ε r ≤ (F.encard : ℝ≥0∞) :=
  iInf₂_le (f := fun (F : Set X) (_ : IsWordRSpanning f w ε r F) ↦ (F.encard : ℝ≥0∞)) F hF

/-- Every finite `(w, ε, r)`-spanning `Finset X` bounds `wordRSpanCard` by its cardinality. -/
theorem wordRSpanCard_le_finsetCard {f : Fin m → X → X} {w : Word m} {ε r : ℝ} {F : Finset X}
    (hF : IsWordRSpanning f w ε r (F : Set X)) : wordRSpanCard f w ε r ≤ (F.card : ℝ≥0∞) := by
  simpa [Set.encard_coe_eq_coe_finsetCard] using wordRSpanCard_le_of_isWordRSpanning hF

/-- On a compact space with continuous generators, `wordRSpanCard` equals the infimum of
`(F.card : ℝ≥0∞)` over all finite `(w, ε, r)`-spanning `Finset X`. -/
theorem wordRSpanCard_eq_iInf_finset [CompactSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) (w : Word m) (ε r : ℝ) :
    wordRSpanCard f w ε r =
      ⨅ (F : Finset X) (_ : IsWordRSpanning f w ε r (F : Set X)), (F.card : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun F hF ↦ wordRSpanCard_le_finsetCard hF) (le_iInf₂ fun F hF ↦ ?_)
  obtain ⟨F₀, hF₀_sub, hF₀_span⟩ := hF.exists_finset_subset hf
  calc (⨅ (G : Finset X) (_ : IsWordRSpanning f w ε r (G : Set X)), (G.card : ℝ≥0∞))
      ≤ (F₀.card : ℝ≥0∞) := iInf₂_le
        (f := fun (G : Finset X) (_ : IsWordRSpanning f w ε r (G : Set X)) ↦ (G.card : ℝ≥0∞))
        F₀ hF₀_span
    _ = ((F₀ : Set X).encard : ℝ≥0∞) := by simp [Set.encard_coe_eq_coe_finsetCard]
    _ ≤ (F.encard : ℝ≥0∞) := ENat.toENNReal_mono (Set.encard_le_encard hF₀_sub)

/-- Averaged $r$-spanning cardinality
$r_n(f_0, \ldots, f_{m-1}, \varepsilon, r) = m^{-n} \sum_{|w| = n} r_w$. -/
noncomputable def semigroupRSpanCard (f : Fin m → X → X) (n : ℕ) (ε r : ℝ) : ℝ≥0∞ :=
  ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordRSpanCard f w ε r

/-- Definitional unfolding of `semigroupRSpanCard`. -/
theorem semigroupRSpanCard_def (f : Fin m → X → X) (n : ℕ) (ε r : ℝ) :
    semigroupRSpanCard f n ε r =
      ((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordRSpanCard f w ε r := rfl

/-- Antitonicity of `wordRSpanCard f w · r` in `ε`. -/
theorem wordRSpanCard_antitone_eps (f : Fin m → X → X) (w : Word m) (r : ℝ) :
    Antitone (fun ε ↦ wordRSpanCard f w ε r) :=
  fun _ _ hε ↦ biInf_mono fun _ hF ↦ hF.mono_eps hε

/-- Antitonicity of `wordRSpanCard f w ε ·` in `r`. -/
theorem wordRSpanCard_antitone_r (f : Fin m → X → X) (w : Word m) (ε : ℝ) :
    Antitone (fun r ↦ wordRSpanCard f w ε r) :=
  fun _ _ hr ↦ biInf_mono fun _ hF ↦ hF.mono_r hr

/-- Antitonicity of `wordRSpanPartitionSum f φ w · r` in `ε`. -/
theorem wordRSpanPartitionSum_antitone_eps (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (r : ℝ) :
    Antitone (fun ε ↦ wordRSpanPartitionSum f φ w ε r) :=
  fun _ _ hε ↦ biInf_mono fun _ hF ↦ hF.mono_eps hε

/-- Antitonicity of `wordRSpanPartitionSum f φ w ε ·` in `r`. -/
theorem wordRSpanPartitionSum_antitone_r (f : Fin m → X → X) (φ : X → ℝ) (w : Word m) (ε : ℝ) :
    Antitone (fun r ↦ wordRSpanPartitionSum f φ w ε r) :=
  fun _ _ hr ↦ biInf_mono fun _ hF ↦ hF.mono_r hr

/-- Antitonicity of `semigroupRSpanPartitionSum f φ n · r` in `ε`. -/
theorem semigroupRSpanPartitionSum_antitone_eps (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (r : ℝ) :
    Antitone (fun ε ↦ semigroupRSpanPartitionSum f φ n ε r) := fun _ _ hε ↦
  mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ wordRSpanPartitionSum_antitone_eps f φ w r hε) _

/-- Antitonicity of `semigroupRSpanPartitionSum f φ n ε ·` in `r`. -/
theorem semigroupRSpanPartitionSum_antitone_r (f : Fin m → X → X) (φ : X → ℝ) (n : ℕ) (ε : ℝ) :
    Antitone (fun r ↦ semigroupRSpanPartitionSum f φ n ε r) := fun _ _ hr ↦
  mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ wordRSpanPartitionSum_antitone_r f φ w ε hr) _

/-- On a nonempty compact space with continuous `φ`, `0 < wordRSpanPartitionSum f φ w ε r`. -/
theorem wordRSpanPartitionSum_pos [CompactSpace X] [Nonempty X] (f : Fin m → X → X) (φ : C(X, ℝ))
    (w : Word m) (ε r : ℝ) : 0 < wordRSpanPartitionSum f φ w ε r := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous φ
  have hterm : ∀ x : X,
      ENNReal.ofReal (Real.exp (-((w.length : ℝ) * M))) ≤
        ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x)) := fun x ↦ by
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hsum : -((w.length : ℝ) * M) = ∑ _k : Fin w.length, (-M) := by
      simp [_root_.nsmul_eq_mul]
    rw [hsum, wordBirkhoffSum_eq_sum_suffixAt]
    exact Finset.sum_le_sum fun k _ ↦ (abs_le.mp (hM (semigroupAct f (w.suffixAt k) x))).1
  have hpos : 0 < ENNReal.ofReal (Real.exp (-((w.length : ℝ) * M))) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  refine hpos.trans_le (le_iInf₂ fun F hF ↦ ?_)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y, hyF, _⟩ := hF x₀
  exact (hterm y).trans (Finset.single_le_sum
    (f := fun x ↦ ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))) (fun _ _ ↦ bot_le) hyF)

/-- Upper norm bound `wordRSpanPartitionSum f φ w ε r ≤ exp(|w| ‖φ‖) * wordRSpanCard f w ε r` on a
compact space with continuous generators and continuous `φ`. -/
theorem wordRSpanPartitionSum_le_exp_mul_card [CompactSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) (φ : C(X, ℝ)) (w : Word m) (ε r : ℝ) :
    wordRSpanPartitionSum f φ w ε r ≤
      ENNReal.ofReal (Real.exp ((w.length : ℝ) * ‖φ‖)) * wordRSpanCard f w ε r := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((w.length : ℝ) * ‖φ‖))
  let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((w.length : ℝ) * ‖φ‖)))
  have hcd : c * d = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one]
  suffices hd : d * wordRSpanPartitionSum f φ w ε r ≤ wordRSpanCard f w ε r by
    calc wordRSpanPartitionSum f φ w ε r
        = c * (d * wordRSpanPartitionSum f φ w ε r) := by rw [← mul_assoc, hcd, one_mul]
      _ ≤ c * wordRSpanCard f w ε r := by gcongr
  rw [wordRSpanCard_eq_iInf_finset hf]
  refine le_iInf₂ fun F hF ↦ ?_
  suffices hsp : wordRSpanPartitionSum f φ w ε r ≤ c * (F.card : ℝ≥0∞) by
    calc d * wordRSpanPartitionSum f φ w ε r
        ≤ d * (c * (F.card : ℝ≥0∞)) := by gcongr
      _ = (F.card : ℝ≥0∞) := by rw [← mul_assoc, mul_comm d c, hcd, one_mul]
  refine (wordRSpanPartitionSum_le φ hF).trans ?_
  calc ∑ x ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w x))
      ≤ ∑ _x ∈ F, c :=
        Finset.sum_le_sum fun x _ ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr <| by
          have hsum : (w.length : ℝ) * ‖φ‖ = ∑ _k : Fin w.length, ‖φ‖ := by
            simp [_root_.nsmul_eq_mul]
          rw [hsum, wordBirkhoffSum_eq_sum_suffixAt]
          exact Finset.sum_le_sum fun k _ ↦
            (le_abs_self _).trans (ContinuousMap.norm_coe_le_norm φ _))
    _ = c * (F.card : ℝ≥0∞) := by simp [mul_comm]

/-- On a nonempty compact space with `NeZero m` and `1 ≤ n`, `0 < semigroupRSpanPartitionSum`
for any continuous `φ : C(X, ℝ)`. -/
theorem semigroupRSpanPartitionSum_pos [CompactSpace X] [Nonempty X] [NeZero m]
    (f : Fin m → X → X) (φ : C(X, ℝ)) {n : ℕ} (hn : 1 ≤ n) (ε r : ℝ) :
    0 < semigroupRSpanPartitionSum f φ n ε r := by
  rw [semigroupRSpanPartitionSum_def]
  have hm_ne_top : ((m : ℝ≥0∞) ^ n)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top
    (ENNReal.natCast_ne_top m))
  obtain ⟨w₀, hw₀⟩ : (wordsOfLength m n).Nonempty := by
    rw [← Finset.card_pos, card_wordsOfLength m hn]
    exact pow_pos (NeZero.pos m) n
  exact ENNReal.mul_pos hm_ne_top ((wordRSpanPartitionSum_pos f φ w₀ ε r).trans_le
    (Finset.single_le_sum (f := fun w ↦ wordRSpanPartitionSum f φ w ε r)
      (fun _ _ ↦ bot_le) hw₀)).ne'

/-- Upper norm bound `semigroupRSpanPartitionSum f φ n ε r ≤ exp(n ‖φ‖) * semigroupRSpanCard`
on a compact space with continuous generators and continuous `φ`. -/
theorem semigroupRSpanPartitionSum_le_exp_mul_card [CompactSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) (φ : C(X, ℝ)) (n : ℕ) (ε r : ℝ) :
    semigroupRSpanPartitionSum f φ n ε r ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) * ‖φ‖)) * semigroupRSpanCard f n ε r := by
  rw [semigroupRSpanPartitionSum_def, semigroupRSpanCard_def, mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw ↦ ?_
  simpa [mem_wordsOfLength.mp hw] using wordRSpanPartitionSum_le_exp_mul_card hf φ w ε r

/-- At zero potential `φ = 0` on a compact space with continuous generators, `wordRSpanPartitionSum`
equals `wordRSpanCard`. -/
theorem wordRSpanPartitionSum_zero [CompactSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) (w : Word m) (ε r : ℝ) :
    wordRSpanPartitionSum f 0 w ε r = wordRSpanCard f w ε r := by
  rw [wordRSpanPartitionSum_def, wordRSpanCard_eq_iInf_finset hf]
  have hzero : ∀ x : X, wordBirkhoffSum f 0 w x = 0 := fun x ↦ by
    rw [wordBirkhoffSum_eq_sum_suffixAt]; simp
  simp [hzero]

/-- At zero potential `φ = 0` on a compact space with continuous generators,
`semigroupRSpanPartitionSum` equals `semigroupRSpanCard`. -/
theorem semigroupRSpanPartitionSum_zero [CompactSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) (n : ℕ) (ε r : ℝ) :
    semigroupRSpanPartitionSum f 0 n ε r = semigroupRSpanCard f n ε r := by
  simp_rw [semigroupRSpanPartitionSum_def, semigroupRSpanCard_def, wordRSpanPartitionSum_zero hf]

/-- Scale-$\varepsilon$ free semigroup topological $r$-pressure in `EReal`. -/
noncomputable def semigroupRPressureEps (f : Fin m → X → X) (φ : X → ℝ) (ε r : ℝ) : EReal :=
  ExpGrowth.expGrowthSup (fun n ↦ semigroupRSpanPartitionSum f φ n ε r)

/-- Definitional unfolding of `semigroupRPressureEps`. -/
theorem semigroupRPressureEps_def (f : Fin m → X → X) (φ : X → ℝ) (ε r : ℝ) :
    semigroupRPressureEps f φ ε r =
      ExpGrowth.expGrowthSup (fun n ↦ semigroupRSpanPartitionSum f φ n ε r) := rfl

/-- Free semigroup topological $r$-pressure $P_r(f_0, \ldots, f_{m-1}, \varphi)$ in `EReal`. -/
noncomputable def semigroupRPressure (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) : EReal :=
  ⨆ ε > (0 : ℝ), semigroupRPressureEps f φ ε r

/-- Definitional unfolding of `semigroupRPressure`. -/
theorem semigroupRPressure_def (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) :
    semigroupRPressure f φ r = ⨆ ε > (0 : ℝ), semigroupRPressureEps f φ ε r := rfl

/-- Antitonicity of `semigroupRPressureEps f φ · r` in `ε`. -/
theorem semigroupRPressureEps_antitone_eps (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) :
    Antitone (fun ε ↦ semigroupRPressureEps f φ ε r) := fun _ _ hε ↦
  expGrowthSup_monotone fun n ↦ semigroupRSpanPartitionSum_antitone_eps f φ n r hε

/-- Antitonicity of `semigroupRPressureEps f φ ε ·` in `r`. -/
theorem semigroupRPressureEps_antitone_r (f : Fin m → X → X) (φ : X → ℝ) (ε : ℝ) :
    Antitone (fun r ↦ semigroupRPressureEps f φ ε r) := fun _ _ hr ↦
  expGrowthSup_monotone fun n ↦ semigroupRSpanPartitionSum_antitone_r f φ n ε hr

/-- Antitonicity of `semigroupRPressure f φ` in `r`. -/
theorem semigroupRPressure_antitone (f : Fin m → X → X) (φ : X → ℝ) :
    Antitone (semigroupRPressure f φ) :=
  fun _ _ hr ↦ iSup₂_mono fun ε _ ↦ semigroupRPressureEps_antitone_r f φ ε hr

/-- Right-hand limit `lim_{ε → 0⁺} semigroupRPressureEps f φ ε r = semigroupRPressure f φ r`. -/
theorem tendsto_semigroupRPressureEps (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) :
    Tendsto (fun ε ↦ semigroupRPressureEps f φ ε r) (𝓝[>] 0) (𝓝 (semigroupRPressure f φ r)) :=
  tendsto_nhdsGT_zero_biSup_of_antitone (semigroupRPressureEps_antitone_eps f φ r)

/-- Scale-$\varepsilon$ free semigroup topological $r$-entropy $h_r(f_0, \ldots, f_{m-1},
\varepsilon)$ in `EReal`. -/
noncomputable def semigroupREntropyEps (f : Fin m → X → X) (ε r : ℝ) : EReal :=
  ExpGrowth.expGrowthSup (fun n ↦ semigroupRSpanCard f n ε r)

/-- Definitional unfolding of `semigroupREntropyEps`. -/
theorem semigroupREntropyEps_def (f : Fin m → X → X) (ε r : ℝ) :
    semigroupREntropyEps f ε r = ExpGrowth.expGrowthSup (fun n ↦ semigroupRSpanCard f n ε r) := rfl

/-- Free semigroup topological $r$-entropy $h_r(f_0, \ldots, f_{m-1})$ in `EReal`. -/
noncomputable def semigroupREntropy (f : Fin m → X → X) (r : ℝ) : EReal :=
  ⨆ ε > (0 : ℝ), semigroupREntropyEps f ε r

/-- Definitional unfolding of `semigroupREntropy`. -/
theorem semigroupREntropy_def (f : Fin m → X → X) (r : ℝ) :
    semigroupREntropy f r = ⨆ ε > (0 : ℝ), semigroupREntropyEps f ε r := rfl

/-- Free semigroup topological entropy $h(f_0, \ldots, f_{m-1}) = P(f_0, \ldots, f_{m-1}, 0)$
in `EReal`. -/
noncomputable def freeSemigroupEntropy (f : Fin m → X → X) : EReal :=
  freeSemigroupPressure f 0

/-- Definitional unfolding of `freeSemigroupEntropy`. -/
theorem freeSemigroupEntropy_def (f : Fin m → X → X) :
    freeSemigroupEntropy f = freeSemigroupPressure f 0 := rfl

/-- At zero potential `φ = 0` on a compact space with continuous generators, `semigroupRPressure`
recovers `semigroupREntropy`. -/
theorem semigroupRPressure_zero [CompactSpace X] {f : Fin m → X → X}
    (hf : ∀ i, Continuous (f i)) (r : ℝ) :
    semigroupRPressure f 0 r = semigroupREntropy f r := by
  simp_rw [semigroupRPressure_def, semigroupREntropy_def, semigroupRPressureEps_def,
    semigroupREntropyEps_def, semigroupRSpanPartitionSum_zero hf]

/-- On an empty space, `wordRSpanPartitionSum` vanishes. -/
theorem wordRSpanPartitionSum_of_isEmpty [IsEmpty X] (f : Fin m → X → X) (φ : X → ℝ) (w : Word m)
    (ε r : ℝ) : wordRSpanPartitionSum f φ w ε r = 0 := by
  rw [← nonpos_iff_eq_zero]
  have hspan : IsWordRSpanning f w ε r ((∅ : Finset X) : Set X) := fun x ↦ IsEmpty.elim' ‹_› x
  simpa using wordRSpanPartitionSum_le φ hspan

/-- On an empty space, `semigroupRPressure` evaluates to `⊥`. -/
theorem semigroupRPressure_of_isEmpty [IsEmpty X] (f : Fin m → X → X) (φ : X → ℝ) (r : ℝ) :
    semigroupRPressure f φ r = ⊥ := by
  have heps : ∀ ε : ℝ, semigroupRPressureEps f φ ε r = ⊥ := fun ε ↦ by
    simp only [semigroupRPressureEps_def, semigroupRSpanPartitionSum_def,
      wordRSpanPartitionSum_of_isEmpty, Finset.sum_const_zero, mul_zero, ← Pi.zero_def,
      expGrowthSup_zero]
  simp [semigroupRPressure_def, heps]

/-- Free semigroup topological $r$-pressure is bounded above by the ordinary free semigroup
topological pressure whenever `0 < r`. -/
theorem semigroupRPressure_le_freeSemigroupPressure (f : Fin m → X → X) (φ : X → ℝ) {r : ℝ}
    (hr : 0 < r) : semigroupRPressure f φ r ≤ freeSemigroupPressure f φ := by
  refine iSup₂_le fun ε hε ↦ ?_
  have hpart : ∀ n : ℕ, semigroupRSpanPartitionSum f φ n ε r ≤
      semigroupSpanPartitionSum f φ n (ε / 2) := fun n ↦ by
    refine mul_le_mul_right (Finset.sum_le_sum fun w _ ↦ le_iInf₂ fun F hF ↦ ?_) _
    exact wordRSpanPartitionSum_le φ (.of_isWordSpanning_of_lt (half_lt_self hε) hr hF)
  exact (expGrowthSup_monotone hpart).trans (le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦
    semigroupSpanPressureEps f φ ε') (ε / 2) (half_pos hε))

private lemma fin_one_wordOfLength_singleton {n : ℕ} (hn : 1 ≤ n) :
    ∃ w₀ : Word 1, w₀.length = n ∧ wordsOfLength 1 n = {w₀} := by
  let w₀ : Word 1 := ⟨List.replicate n 0, by simp [Nat.ne_of_gt hn]⟩
  refine ⟨w₀, by rw [Word.length_mk, List.length_replicate], Finset.eq_singleton_iff_unique_mem.mpr
    ⟨mem_wordsOfLength.mpr (by rw [Word.length_mk, List.length_replicate]), fun w hw ↦ ?_⟩⟩
  have hlen : w.length = n := mem_wordsOfLength.mp hw
  apply Word.ext
  refine List.ext_getElem (by rw [List.length_replicate]; exact hlen) fun _ _ _ ↦ ?_
  exact Subsingleton.elim _ _

omit [PseudoMetricSpace X] in
private lemma fin_one_semigroupAct_eq {f : Fin 1 → X → X} (w : Word 1) (x : X) :
    semigroupAct f w x = (f 0)^[w.length] x := by
  have hfold : ∀ (l : List (Fin 1)),
      l.foldr f x = (f 0)^[l.length] x := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a _ ih =>
      rw [List.foldr_cons, ih, Subsingleton.elim a 0, List.length_cons,
        Function.iterate_succ_apply']
  have hlen : w.toList.length = w.length := rfl
  change w.toList.foldr f x = (f 0)^[w.length] x
  rw [hfold w.toList, hlen]

omit [PseudoMetricSpace X] in
private lemma fin_one_wordBirkhoffSum {f : Fin 1 → X → X} (φ : X → ℝ) (w : Word 1) (x : X) :
    wordBirkhoffSum f φ w x = birkhoffSum (f 0) φ w.length (f 0 x) := by
  rw [wordBirkhoffSum_eq_sum_suffixAt, birkhoffSum, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [fin_one_semigroupAct_eq, Word.length_suffixAt, Function.iterate_succ_apply]

omit [PseudoMetricSpace X] in
private lemma card_suffixes_filter_eq (w : Word m) (P : Word m → Prop)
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

private lemma mem_wordRBall_fin_one_iff {f : Fin 1 → X → X} {x y : X} {w : Word 1} {ε r : ℝ} :
    x ∈ wordRBall f y w ε r ↔ f 0 x ∈ singleRBall (f 0) (f 0 y) w.length ε r := by
  simp only [mem_wordRBall_iff, mem_singleRBall_iff]
  have hcard : (w.suffixes.filter (fun w' ↦
      dist (semigroupAct f w' y) (semigroupAct f w' x) < ε)).card =
      ((Finset.range w.length).filter (fun i ↦
        dist ((f 0)^[i] (f 0 y)) ((f 0)^[i] (f 0 x)) < ε)).card := by
    rw [card_suffixes_filter_eq w _ (fun i : Fin w.length ↦
        dist ((f 0)^[i.val] (f 0 y)) ((f 0)^[i.val] (f 0 x)) < ε) (fun i ↦ by
      rw [fin_one_semigroupAct_eq, fin_one_semigroupAct_eq, Word.length_suffixAt,
        Function.iterate_succ_apply, Function.iterate_succ_apply])]
    refine Finset.card_bij (fun i _ ↦ i.val) (fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr i.isLt, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun i hi ↦ ?_)
    obtain ⟨hi_lt, hi_dist⟩ := Finset.mem_filter.mp hi
    exact ⟨⟨i, Finset.mem_range.mp hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_dist⟩, rfl⟩
  rw [hcard]

/-- For `m = 1` with a surjective map `f 0`, free semigroup topological $r$-pressure equals
single-map topological $r$-pressure `singleRPressure (f 0) φ r` for every `r : ℝ`. -/
theorem semigroupRPressure_fin_one_of_surjective {f : Fin 1 → X → X}
    (hsurj : Function.Surjective (f 0)) (φ : C(X, ℝ)) (r : ℝ) :
    semigroupRPressure f φ r = singleRPressure (f 0) φ r := by
  classical
  have hpart : ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ,
      semigroupRSpanPartitionSum f φ n ε r = singleRSpanPartitionSum (f 0) φ n ε r := by
    intro n hn ε
    obtain ⟨w₀, hw₀_len, hw₀_eq⟩ := fin_one_wordOfLength_singleton hn
    rw [semigroupRSpanPartitionSum_def, hw₀_eq, Finset.sum_singleton]
    norm_num
    have hspan_iff : ∀ F : Finset X, IsWordRSpanning f w₀ ε r (F : Set X) ↔
        IsSingleRSpanning (f 0) n ε r ((F.image (f 0) : Finset X) : Set X) := fun F ↦ by
      refine ⟨fun hF z ↦ ?_, fun hF x ↦ ?_⟩
      · obtain ⟨x, rfl⟩ := hsurj z
        obtain ⟨y, hyF, hxy⟩ := hF x
        refine ⟨f 0 y, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hyF)), ?_⟩
        simpa [hw₀_len] using mem_wordRBall_fin_one_iff.mp hxy
      · obtain ⟨z, hz, hxz⟩ := hF (f 0 x)
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨y, hyF, hyz⟩
        refine ⟨y, Finset.mem_coe.mpr hyF, ?_⟩
        rw [mem_wordRBall_fin_one_iff, hw₀_len, hyz]
        exact hxz
    refine le_antisymm (le_iInf₂ fun G hG ↦ ?_) (le_iInf₂ fun F hF ↦ ?_)
    · choose pre hpre using hsurj
      let F : Finset X := G.image pre
      have hF_span : IsWordRSpanning f w₀ ε r (F : Set X) := fun x ↦ by
        obtain ⟨z, hzG, hxz⟩ := hG (f 0 x)
        refine ⟨pre z, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hzG)), ?_⟩
        rw [mem_wordRBall_fin_one_iff, hw₀_len, hpre z]
        exact hxz
      refine (wordRSpanPartitionSum_le φ hF_span).trans ?_
      calc ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w₀ y))
          ≤ ∑ z ∈ G, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w₀ (pre z))) := by
            clear hF_span hG
            induction G using Finset.induction_on with
            | empty => simp [F]
            | insert z₀ G₀ hz₀ ih =>
              simp only [F, Finset.image_insert] at ih ⊢
              by_cases hm : pre z₀ ∈ G₀.image pre
              · rw [Finset.insert_eq_of_mem hm, Finset.sum_insert hz₀]
                exact ih.trans le_add_self
              · rw [Finset.sum_insert hm, Finset.sum_insert hz₀]
                exact add_le_add_right ih _
        _ = ∑ z ∈ G, ENNReal.ofReal (Real.exp (birkhoffSum (f 0) φ n z)) :=
            Finset.sum_congr rfl fun z _ ↦ by
              rw [fin_one_wordBirkhoffSum, hw₀_len, hpre z]
    · refine (singleRSpanPartitionSum_le_of_isSingleRSpanning φ ((hspan_iff F).mp hF)).trans ?_
      clear hF
      induction F using Finset.induction_on with
      | empty => simp
      | insert y F₀ hy ih =>
        rw [Finset.image_insert, Finset.sum_insert hy]
        by_cases hm : f 0 y ∈ F₀.image (f 0)
        · rw [Finset.insert_eq_of_mem hm]; exact ih.trans le_add_self
        · rw [Finset.sum_insert hm, fin_one_wordBirkhoffSum, hw₀_len]
          exact add_le_add_right ih _
  simp_rw [semigroupRPressure_def, singleRPressure_def]
  refine iSup_congr fun ε ↦ iSup_congr fun _ ↦ ?_
  rw [semigroupRPressureEps_def, singleRPressureEps_def, ← expGrowthSup_add_one,
    ← expGrowthSup_add_one (fun n ↦ singleRSpanPartitionSum (f 0) φ n ε r)]
  exact expGrowthSup_congr (Eventually.of_forall fun n ↦ hpart (n + 1) (Nat.succ_pos n) ε)

/-- Unconditional `m = 1` upper bound: for any continuous `f 0` and `0 < r < r₂`,
`semigroupRPressure f φ r₂ ≤ singleRPressure (f 0) φ r` (no surjectivity needed). -/
theorem semigroupRPressure_le_singleRPressure_of_lt [CompactSpace X] {f : Fin 1 → X → X}
    (hf0 : Continuous (f 0)) (φ : C(X, ℝ)) {r r₂ : ℝ} (hr : 0 < r) (hr₂ : r < r₂) :
    semigroupRPressure f φ r₂ ≤ singleRPressure (f 0) φ r := by
  classical
  have hr₂_pos : 0 < r₂ := hr.trans hr₂
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · rw [semigroupRPressure_of_isEmpty]; exact bot_le
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous φ
  have hpart : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop,
        semigroupRSpanPartitionSum f φ n ε r₂ ≤
          ENNReal.ofReal (Real.exp (2 * M)) * singleRSpanPartitionSum (f 0) φ n δ r := by
    intro ε hε
    obtain ⟨δ, hδ, _⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hf0) ε hε
    refine ⟨min ε δ, lt_min hε hδ, ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) / (r₂ - r))
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hgap : (2 : ℝ) < (n : ℝ) * (r₂ - r) := by
      have := ((div_lt_iff₀ (sub_pos.mpr hr₂)).mp hN).trans_le
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN) (sub_pos.mpr hr₂).le)
      linarith
    obtain ⟨w₀, hw₀_len, hw₀_eq⟩ := fin_one_wordOfLength_singleton hn1
    rw [semigroupRSpanPartitionSum_def, hw₀_eq, Finset.sum_singleton]
    norm_num
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2 * M))
    let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * M)))
    have hcd : c * d = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    suffices hd : d * wordRSpanPartitionSum f φ w₀ ε r₂ ≤
        singleRSpanPartitionSum (f 0) φ n (min ε δ) r by
      calc wordRSpanPartitionSum f φ w₀ ε r₂
          = c * (d * wordRSpanPartitionSum f φ w₀ ε r₂) := by rw [← mul_assoc, hcd, one_mul]
        _ ≤ c * singleRSpanPartitionSum (f 0) φ n (min ε δ) r := by gcongr
    refine le_iInf₂ fun F hF ↦ ?_
    suffices hsp : wordRSpanPartitionSum f φ w₀ ε r₂ ≤
        c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum (f 0) φ n y)) by
      calc d * wordRSpanPartitionSum f φ w₀ ε r₂
          ≤ d * (c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum (f 0) φ n y))) := by gcongr
        _ = ∑ y ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum (f 0) φ n y)) := by
            rw [← mul_assoc, mul_comm d c, hcd, one_mul]
    have hF_word : IsWordRSpanning f w₀ ε r₂ (F : Set X) := fun x ↦ by
      obtain ⟨y, hyF, hxy⟩ := hF x
      refine ⟨y, hyF, ?_⟩
      rw [mem_wordRBall_iff_mul, hw₀_len]
      have hcard_single := (mem_singleRBall_iff_mul hn1).mp hxy
      let S₀ : Finset ℕ := (Finset.range n).filter (fun i ↦
        dist ((f 0)^[i] y) ((f 0)^[i] x) < min ε δ)
      let S₁ : Finset ℕ := S₀.filter (fun i ↦ 1 ≤ i)
      have hS₁_card : (S₀.card : ℝ) - 1 ≤ (S₁.card : ℝ) := by
        have hsplit : S₀.card = S₁.card + (S₀.filter (fun i ↦ ¬ 1 ≤ i)).card :=
          (S₀.card_filter_add_card_filter_not (fun i ↦ 1 ≤ i)).symm
        have h0_le : (S₀.filter (fun i ↦ ¬ 1 ≤ i)).card ≤ 1 :=
          (Finset.card_le_card fun i hi ↦ by
            have := (Finset.mem_filter.mp hi).2; simp [show i = 0 by omega]).trans_eq
            (Finset.card_singleton 0)
        have : (S₀.card : ℤ) - 1 ≤ (S₁.card : ℤ) := by omega
        exact_mod_cast this
      let S₂ : Finset (Fin n) := Finset.univ.filter (fun k ↦
        dist ((f 0)^[k.val + 1] y) ((f 0)^[k.val + 1] x) < ε)
      have hS₁_le : S₁.card ≤ S₂.card := by
        have hsub : S₁.image (fun i ↦ i - 1) ⊆ S₂.image Fin.val := fun j hj ↦ by
          rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
          have hi_mem := Finset.mem_filter.mp hi
          have hi0 := Finset.mem_filter.mp hi_mem.1
          have hi_lt : i < n := Finset.mem_range.mp hi0.1
          have hi1 : 1 ≤ i := hi_mem.2
          refine Finset.mem_image.mpr ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ?_⟩, rfl⟩
          have hsub1 : i - 1 + 1 = i := Nat.sub_add_cancel hi1
          change dist ((f 0)^[i - 1 + 1] y) ((f 0)^[i - 1 + 1] x) < ε
          rw [hsub1]; exact hi0.2.trans_le (min_le_left _ _)
        calc S₁.card = (S₁.image (fun i ↦ i - 1)).card := by
              rw [Finset.card_image_of_injOn]
              intro a ha b hb hab
              have ha1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
              have hb1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hb)).2
              dsimp at hab; omega
          _ ≤ (S₂.image Fin.val).card := Finset.card_le_card hsub
          _ = S₂.card := Finset.card_image_of_injective _ Fin.val_injective
      have hS₂_eq : S₂.card ≤ (w₀.suffixes.filter (fun w' ↦
          dist (semigroupAct f w' y) (semigroupAct f w' x) < ε)).card := by
        let P : Fin w₀.length → Prop := fun k ↦
          dist (semigroupAct f (w₀.suffixAt k) y) (semigroupAct f (w₀.suffixAt k) x) < ε
        rw [card_suffixes_filter_eq w₀ _ P (fun _ ↦ Iff.rfl)]
        have heq_univ : S₂.card = (Finset.univ.filter P).card := by
          refine Finset.card_bij (fun k _ ↦ ⟨k.val, hw₀_len ▸ k.isLt⟩)
            (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
            (fun k hk ↦ ⟨⟨k.val, hw₀_len ▸ k.isLt⟩, ?_, Fin.ext rfl⟩)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂, P] at hk ⊢
            rw [fin_one_semigroupAct_eq, fin_one_semigroupAct_eq, Word.length_suffixAt]
            exact hk
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₂, P] at hk ⊢
            rwa [fin_one_semigroupAct_eq, fin_one_semigroupAct_eq, Word.length_suffixAt] at hk
        exact heq_univ.le
      have hS₂_cast : (S₂.card : ℝ) ≤ ((w₀.suffixes.filter (fun w' ↦
          dist (semigroupAct f w' y) (semigroupAct f w' x) < ε)).card : ℝ) :=
        Nat.cast_le.mpr hS₂_eq
      have hS₁_cast : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := Nat.cast_le.mpr hS₁_le
      linarith
    refine (wordRSpanPartitionSum_le φ hF_word).trans ?_
    calc ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w₀ y))
        ≤ ∑ y ∈ F, c * ENNReal.ofReal (Real.exp (birkhoffSum (f 0) φ n y)) := by
          refine Finset.sum_le_sum fun y _ ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hdiff : wordBirkhoffSum f φ w₀ y - birkhoffSum (f 0) φ n y =
              φ ((f 0)^[n] y) - φ y := by
            rw [fin_one_wordBirkhoffSum, hw₀_len]
            have h1 : birkhoffSum (f 0) φ n (f 0 y) =
                ∑ k ∈ Finset.range n, φ ((f 0)^[k + 1] y) := by
              simp [birkhoffSum, Function.iterate_succ_apply]
            have h2 : ∑ k ∈ Finset.range (n + 1), φ ((f 0)^[k] y) =
                φ y + ∑ k ∈ Finset.range n, φ ((f 0)^[k + 1] y) := by
              rw [Finset.sum_range_succ', Function.iterate_zero_apply, add_comm]
            have h3 : ∑ k ∈ Finset.range (n + 1), φ ((f 0)^[k] y) =
                birkhoffSum (f 0) φ n y + φ ((f 0)^[n] y) := by
              rw [Finset.sum_range_succ]; rfl
            rw [h1]; linarith
          have hb1 := abs_le.mp (hM ((f 0)^[n] y))
          have hb2 := abs_le.mp (hM y)
          linarith
      _ = c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum (f 0) φ n y)) :=
          (Finset.mul_sum _ _ _).symm
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hev⟩ := hpart ε hε
  calc semigroupRPressureEps f φ ε r₂
      ≤ ExpGrowth.expGrowthSup (fun n ↦ ENNReal.ofReal (Real.exp (2 * M)) *
          singleRSpanPartitionSum (f 0) φ n δ r) :=
        ExpGrowth.expGrowthSup_eventually_monotone hev
    _ ≤ ExpGrowth.expGrowthSup (fun _ ↦ ENNReal.ofReal (Real.exp (2 * M))) +
          singleRPressureEps (f 0) φ δ r :=
        ExpGrowth.expGrowthSup_mul_le (.inl (by
          rw [ExpGrowth.expGrowthSup_const (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top]; exact EReal.zero_ne_bot)) (.inl (by
          rw [ExpGrowth.expGrowthSup_const (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top]; exact EReal.zero_ne_top))
    _ = singleRPressureEps (f 0) φ δ r := by
        rw [ExpGrowth.expGrowthSup_const (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top, zero_add]
    _ ≤ singleRPressure (f 0) φ r :=
        le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ singleRPressureEps (f 0) φ ε' r) δ hδ

/-- Unconditional `m = 1` lower bound: for any continuous `f 0` and `0 < r₁ < r`,
`singleRPressure (f 0) φ r ≤ semigroupRPressure f φ r₁`. -/
theorem singleRPressure_le_semigroupRPressure_of_lt [CompactSpace X] {f : Fin 1 → X → X}
    (hf0 : Continuous (f 0)) (φ : C(X, ℝ)) {r₁ r : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r) :
    singleRPressure (f 0) φ r ≤ semigroupRPressure f φ r₁ := by
  classical
  have hr_pos : 0 < r := hr₁.trans hr
  rcases isEmpty_or_nonempty X with hEmpty | hne
  · rw [singleRPressure_of_isEmpty]; exact bot_le
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous φ
  refine iSup₂_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, _⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf0) ε hε
  let η : ℝ := min ε δ
  have hη : 0 < η := lt_min hε hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) / (r - r₁))
  have hev : ∀ᶠ n : ℕ in atTop,
      singleRSpanPartitionSum (f 0) φ n ε r ≤
        ENNReal.ofReal (Real.exp (2 * M)) * semigroupRSpanPartitionSum f φ n η r₁ := by
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
    have hnN : N ≤ n := le_trans (le_max_left N 1) hn
    have hgap : (2 : ℝ) < (n : ℝ) * (r - r₁) := by
      have := ((div_lt_iff₀ (sub_pos.mpr hr)).mp hN).trans_le
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnN) (sub_pos.mpr hr).le)
      linarith
    obtain ⟨w₀, hw₀_len, hw₀_eq⟩ := fin_one_wordOfLength_singleton hn1
    rw [semigroupRSpanPartitionSum_def, hw₀_eq, Finset.sum_singleton]
    norm_num
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2 * M))
    let d : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * M)))
    have hcd : c * d = 1 := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        ENNReal.ofReal_one]
    suffices hd : d * singleRSpanPartitionSum (f 0) φ n ε r ≤ wordRSpanPartitionSum f φ w₀ η r₁ by
      calc singleRSpanPartitionSum (f 0) φ n ε r
          = c * (d * singleRSpanPartitionSum (f 0) φ n ε r) := by rw [← mul_assoc, hcd, one_mul]
        _ ≤ c * wordRSpanPartitionSum f φ w₀ η r₁ := by gcongr
    refine le_iInf₂ fun F hF ↦ ?_
    suffices hsp : singleRSpanPartitionSum (f 0) φ n ε r ≤
        c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w₀ y)) by
      calc d * singleRSpanPartitionSum (f 0) φ n ε r
          ≤ d * (c * ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w₀ y))) := by gcongr
        _ = ∑ y ∈ F, ENNReal.ofReal (Real.exp (wordBirkhoffSum f φ w₀ y)) := by
            rw [← mul_assoc, mul_comm d c, hcd, one_mul]
    have hF_single : IsSingleRSpanning (f 0) n ε r (F : Set X) := fun x ↦ by
      obtain ⟨y, hyF, hxy⟩ := hF x
      refine ⟨y, hyF, ?_⟩
      rw [mem_singleRBall_iff_mul hn1]
      have hcard_word := (mem_wordRBall_iff_mul.mp hxy)
      rw [hw₀_len] at hcard_word
      let S₀ : Finset (Fin w₀.length) := Finset.univ.filter (fun k ↦
        dist (semigroupAct f (w₀.suffixAt k) y) (semigroupAct f (w₀.suffixAt k) x) < η)
      have hS₀_card : (S₀.card : ℝ) = ((w₀.suffixes.filter (fun w' ↦
          dist (semigroupAct f w' y) (semigroupAct f w' x) < η)).card : ℝ) := by
        rw [card_suffixes_filter_eq w₀ _ (fun k ↦
          dist (semigroupAct f (w₀.suffixAt k) y) (semigroupAct f (w₀.suffixAt k) x) < η)
          (fun _ ↦ Iff.rfl)]
      let S₁ : Finset (Fin w₀.length) := S₀.filter (fun k ↦ k.val + 1 < n)
      have hS₁_card : (S₀.card : ℝ) - 1 ≤ (S₁.card : ℝ) := by
        have hsplit : S₀.card = S₁.card + (S₀.filter (fun k ↦ ¬ k.val + 1 < n)).card :=
          (S₀.card_filter_add_card_filter_not (fun k : Fin w₀.length ↦ k.val + 1 < n)).symm
        have hle1 : (S₀.filter (fun k : Fin w₀.length ↦ ¬ k.val + 1 < n)).card ≤ 1 := by
          have hsub : S₀.filter (fun k : Fin w₀.length ↦ ¬ k.val + 1 < n) ⊆
              {⟨n - 1, by rw [hw₀_len]; omega⟩} := fun k hk ↦ by
            have hk_lt := k.isLt
            have hk_ge := (Finset.mem_filter.mp hk).2
            simp only [Finset.mem_singleton]
            apply Fin.ext
            have hk_eq : k.val = n - 1 := by
              have : k.val < n := hw₀_len ▸ hk_lt
              omega
            exact hk_eq
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
        have : (S₀.card : ℤ) - 1 ≤ (S₁.card : ℤ) := by omega
        exact_mod_cast this
      let S₂ : Finset ℕ := (Finset.range n).filter (fun i ↦
        dist ((f 0)^[i] y) ((f 0)^[i] x) < ε)
      have hS₁_le : S₁.card ≤ S₂.card := by
        refine Finset.card_le_card_of_injOn (fun k ↦ k.val + 1) ?_ ?_
        · intro k hk
          have hk_mem := Finset.mem_filter.mp (Finset.mem_coe.mp hk)
          have hk0 := Finset.mem_filter.mp hk_mem.1
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_mem.2, ?_⟩)
          have hd : dist ((f 0)^[k.val + 1] y) ((f 0)^[k.val + 1] x) < η := by
            have hk_lt := hk0.2
            change dist (semigroupAct f (w₀.suffixAt k) y) (semigroupAct f (w₀.suffixAt k) x) < η
              at hk_lt
            rwa [fin_one_semigroupAct_eq, fin_one_semigroupAct_eq, Word.length_suffixAt] at hk_lt
          exact hd.trans_le (min_le_left _ _)
        · intro k₁ _ k₂ _ h; ext; exact Nat.succ.inj h
      have hS₁_cast : (S₁.card : ℝ) ≤ (S₂.card : ℝ) := by exact_mod_cast hS₁_le
      linarith
    refine (singleRSpanPartitionSum_le_of_isSingleRSpanning φ hF_single).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hdiff : birkhoffSum (f 0) φ n y - wordBirkhoffSum f φ w₀ y =
        φ y - φ ((f 0)^[n] y) := by
      rw [fin_one_wordBirkhoffSum, hw₀_len]
      have h1 : birkhoffSum (f 0) φ n (f 0 y) = ∑ k ∈ Finset.range n, φ ((f 0)^[k + 1] y) := by
        simp [birkhoffSum, Function.iterate_succ_apply]
      have h2 : ∑ k ∈ Finset.range (n + 1), φ ((f 0)^[k] y) =
          φ y + ∑ k ∈ Finset.range n, φ ((f 0)^[k + 1] y) := by
        rw [Finset.sum_range_succ', Function.iterate_zero_apply, add_comm]
      have h3 : ∑ k ∈ Finset.range (n + 1), φ ((f 0)^[k] y) =
          birkhoffSum (f 0) φ n y + φ ((f 0)^[n] y) := by
        rw [Finset.sum_range_succ]; rfl
      rw [h1]; linarith
    have hb1 := abs_le.mp (hM ((f 0)^[n] y))
    have hb2 := abs_le.mp (hM y)
    linarith
  calc singleRPressureEps (f 0) φ ε r
      ≤ ExpGrowth.expGrowthSup (fun n ↦ ENNReal.ofReal (Real.exp (2 * M)) *
          semigroupRSpanPartitionSum f φ n η r₁) :=
        ExpGrowth.expGrowthSup_eventually_monotone hev
    _ ≤ ExpGrowth.expGrowthSup (fun _ ↦ ENNReal.ofReal (Real.exp (2 * M))) +
          semigroupRPressureEps f φ η r₁ :=
        ExpGrowth.expGrowthSup_mul_le (.inl (by
          rw [ExpGrowth.expGrowthSup_const (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top]; exact EReal.zero_ne_bot)) (.inl (by
          rw [ExpGrowth.expGrowthSup_const (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
            ENNReal.ofReal_ne_top]; exact EReal.zero_ne_top))
    _ = semigroupRPressureEps f φ η r₁ := by
        rw [ExpGrowth.expGrowthSup_const (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
          ENNReal.ofReal_ne_top, zero_add]
    _ ≤ semigroupRPressure f φ r₁ :=
        le_iSup₂ (f := fun (ε' : ℝ) (_ : 0 < ε') ↦ semigroupRPressureEps f φ ε' r₁) η hη

end SpanPartitionSumsAndRPressure

end Papers.arxiv_2012_15457
