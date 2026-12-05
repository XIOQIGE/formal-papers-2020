module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robi Bhattacharjee, Michal Moshkovitz,
   "No-substitution k-means Clustering with Adversarial Order", arXiv:2012.14512,
   https://arxiv.org/abs/2012.14512. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14512.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# $(\alpha, k)$-Sequences, Factor Change, and Aspect Ratio Bounds

This module formalizes Section 3 and the combinatorial parts of Sections 5 and 6 of
Robi Bhattacharjee and Michal Moshkovitz,
*No-substitution k-means Clustering with Adversarial Order* (`arXiv:2012.14512`):

- Basic closure properties of $(\alpha, k)$-sequences (subsequences and short sequences).
- **Lemma `lem_diameter` / `lem:cahnge_factor_in_seq`** (`main.tex:320-322, 607-626`):
  converting an $(\alpha, k)$-sequence into a $(\beta, k)$-subsequence (`exists_beta_subseq_ceil`
  and `exists_beta_subseq`).
- **Lemma `lem:asp_ratio`** (`main.tex:661-669`): concrete counterexample to the literal
  $\mathrm{OC}_k(X) \ge 1$ threshold (`counterexample_lem_asp_ratio`), together with the sharp
  repaired bounds for $\mathrm{OC}_k(X) > k^2$ (`exists_component_aspectRatio_gt_of_oc_gt_sq`),
  $\mathrm{OC}_k(X) \ge k^3$ (`exists_component_aspectRatio_gt_of_oc_ge_cube`), and the direct
  logarithmic bound on $\mathrm{OC}_k(X)$ (`onlineCenterMeasure_le_of_aspectRatio_le`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2012_14512

section AlphaKBasic

variable {E : Type*} [PseudoMetricSpace E]

/-- Minimum distance from `x j` to all preceding points `x i` (`i < j`). -/
noncomputable def seqMinDist {m : ℕ} (x : Fin m → E) (j : Fin m) : ℝ :=
  sInf {r : ℝ | ∃ i : Fin m, i.val < j.val ∧ dist (x i) (x j) = r}

/-- `seqMinDist x j ≤ dist (x i) (x j)` for all `i < j`. -/
theorem seqMinDist_le {m : ℕ} (x : Fin m → E) {i j : Fin m} (hij : i.val < j.val) :
    seqMinDist x j ≤ dist (x i) (x j) :=
  csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg⟩ ⟨i, hij, rfl⟩

/-- `seqMinDist x j` is nonnegative. -/
theorem seqMinDist_nonneg {m : ℕ} (x : Fin m → E) (j : Fin m) : 0 ≤ seqMinDist x j :=
  Real.sInf_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ dist_nonneg

/-- For `0 < j.val`, `seqMinDist x j` is attained by some preceding index `i < j`. -/
theorem exists_eq_seqMinDist {m : ℕ} (x : Fin m → E) {j : Fin m} (hj : 0 < j.val) :
    ∃ i : Fin m, i.val < j.val ∧ dist (x i) (x j) = seqMinDist x j := by
  classical
  let s := Finset.univ.filter fun i : Fin m ↦ i.val < j.val
  have hs : s.Nonempty := ⟨⟨0, lt_trans hj j.isLt⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s (fun i ↦ dist (x i) (x j)) hs
  have hij : i.val < j.val := (Finset.mem_filter.1 hi).2
  refine ⟨i, hij, le_antisymm ?_ (seqMinDist_le x hij)⟩
  refine le_csInf ⟨dist (x i) (x j), i, hij, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact hmin a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)

/-- In an `(α, k)`-sequence, `α * ellDiam (k - 1) (seqPrefix x j) < seqMinDist x j` for all
`0 < j.val`. -/
theorem mul_ellDiam_lt_seqMinDist {α : ℝ} {k m : ℕ} {x : Fin m → E}
    (hx : IsAlphaKSeq α k x) {j : Fin m} (hj : 0 < j.val) :
    α * ellDiam (k - 1) (seqPrefix x j) < seqMinDist x j := by
  obtain ⟨i, hij, hdist⟩ := exists_eq_seqMinDist x hj
  rw [← hdist]
  exact isAlphaKSeq_iff.1 hx j hj i hij

/-- Every strictly increasing subsequence of an `(α, k)`-sequence is an `(α, k)`-sequence
(when `2 ≤ k` and `0 ≤ α`). -/
theorem IsAlphaKSeq.subseq {α : ℝ} {k m r : ℕ} {x : Fin m → E}
    (hα : 0 ≤ α) (hk : 2 ≤ k) (hx : IsAlphaKSeq α k x)
    {idx : Fin r → Fin m} (hidx : StrictMono idx) :
    IsAlphaKSeq α k (x ∘ idx) := by
  rw [isAlphaKSeq_iff]
  intro j hj i hij
  have hlt : (idx i).val < (idx j).val := hidx hij
  have hpos : 0 < (idx j).val := Nat.zero_lt_of_lt hlt
  have hsub : seqPrefix (x ∘ idx) j ⊆ seqPrefix x (idx j) := by
    intro y hy
    rw [mem_seqPrefix_iff] at hy ⊢
    rcases hy with ⟨a, ha, rfl⟩
    exact ⟨idx a, hidx ha, rfl⟩
  have hdiam : ellDiam (k - 1) (seqPrefix (x ∘ idx) j) ≤ ellDiam (k - 1) (seqPrefix x (idx j)) :=
    ellDiam_mono (by omega) hsub
  calc α * ellDiam (k - 1) (seqPrefix (x ∘ idx) j)
      ≤ α * ellDiam (k - 1) (seqPrefix x (idx j)) := mul_le_mul_of_nonneg_left hdiam hα
    _ < dist (x (idx i)) (x (idx j)) := isAlphaKSeq_iff.1 hx (idx j) hpos (idx i) hlt

/-- Any injective sequence of length at most `k` in a metric space is an `(α, k)`-sequence. -/
theorem isAlphaKSeq_of_length_le {F : Type*} [MetricSpace F] {α : ℝ} {k m : ℕ} {x : Fin m → F}
    (hmk : m ≤ k) (hinj : Function.Injective x) :
    IsAlphaKSeq α k x := by
  rw [isAlphaKSeq_iff]
  intro j _ i hij
  have hcard : (seqPrefix x j).card ≤ k - 1 :=
    (card_seqPrefix_le x j).trans (by omega)
  rw [ellDiam_eq_zero_of_card_le hcard, mul_zero]
  exact dist_pos.2 fun h ↦ absurd (hinj h) (Fin.ne_of_lt hij)

/-- Monotonicity in the factor: if `α₁ ≤ α₂` and `x` is an `(α₂, k)`-sequence, then `x` is an
`(α₁, k)`-sequence. -/
theorem IsAlphaKSeq.mono_factor {α₁ α₂ : ℝ} {k m : ℕ} {x : Fin m → E}
    (hle : α₁ ≤ α₂) (hx : IsAlphaKSeq α₂ k x) : IsAlphaKSeq α₁ k x := by
  rw [isAlphaKSeq_iff]
  intro j hj i hij
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (ellDiam_nonneg _ _))
    (isAlphaKSeq_iff.1 hx j hj i hij)

/-! ### Pigeonhole Step-Back and Exponential Chain (`main.tex:610-612`) -/

/-- **Step-back claim** (`main.tex:610`): in an `(α, k)`-sequence `x : Fin n → E` with `1 < α`
and `2 ≤ k`, for every index `m` with `k ≤ m.val`, there exists an earlier index `i` with
`0 < i.val`, `i.val < m.val`, `m.val - i.val ≤ k - 1`, and
`α * seqMinDist x i < seqMinDist x m`. -/
theorem exists_step_back {α : ℝ} {k n : ℕ} {x : Fin n → E}
    (hα : 1 < α) (hk : 2 ≤ k) (hx : IsAlphaKSeq α k x) {m : Fin n} (hm : k ≤ m.val) :
    ∃ i : Fin n, 0 < i.val ∧ i.val < m.val ∧ m.val - i.val ≤ k - 1 ∧
      α * seqMinDist x i < seqMinDist x m := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hk1 : 0 < k - 1 := by omega
  obtain ⟨P, hP⟩ := exists_opt_kPartition hk1 (seqPrefix x m)
  -- Consider the `k` indices `m - k, m - k + 1, ..., m - 1` preceding `m`.
  let g : Fin k → Fin n := fun t ↦ ⟨m.val - k + t.val, by omega⟩
  have hg_lt : ∀ t : Fin k, (g t).val < m.val := fun t ↦ by simp only [g]; omega
  have hg_mem : ∀ t : Fin k, x (g t) ∈ seqPrefix x m := fun t ↦
    (mem_seqPrefix_iff x m (x (g t))).2 ⟨g t, hg_lt t, rfl⟩
  let cls : Fin k → Fin (k - 1) := fun t ↦ ((P.mem_iff (x (g t))).1 (hg_mem t)).choose
  have hcls : ∀ t : Fin k, x (g t) ∈ P.clusters (cls t) :=
    fun t ↦ ((P.mem_iff (x (g t))).1 (hg_mem t)).choose_spec
  have hcard_lt : Fintype.card (Fin (k - 1)) < Fintype.card (Fin k) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨t₁, t₂, htne, hclseq⟩ := Fintype.exists_ne_map_eq_of_card_lt cls hcard_lt
  -- Order `t₁, t₂` as `a < b`.
  have hex : ∃ a b : Fin k, a.val < b.val ∧ cls a = cls b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne htne) with hlt | hgt
    · exact ⟨t₁, t₂, hlt, hclseq⟩
    · exact ⟨t₂, t₁, hgt, hclseq.symm⟩
  rcases hex with ⟨a, b, hab, hclab⟩
  refine ⟨g b, ?_, hg_lt b, ?_, ?_⟩
  · simp only [g]; omega
  · simp only [g]; omega
  · have hga_lt_gb : (g a).val < (g b).val := by simp only [g]; omega
    have hdist_le : seqMinDist x (g b) ≤ dist (x (g a)) (x (g b)) := seqMinDist_le x hga_lt_gb
    have hmem_a : x (g a) ∈ P.clusters (cls b) := hclab ▸ hcls a
    have hmem_b : x (g b) ∈ P.clusters (cls b) := hcls b
    have hdiam : dist (x (g a)) (x (g b)) ≤ ellDiam (k - 1) (seqPrefix x m) := by
      rw [← hP]
      have hmem_diam :=
        Metric.dist_le_diam_of_mem (P.clusters (cls b)).finite_toSet.isBounded hmem_a hmem_b
      exact hmem_diam.trans (diam_cluster_le_partitionDiam P (cls b))
    have hstrict := mul_ellDiam_lt_seqMinDist hx (show 0 < m.val by omega)
    calc α * seqMinDist x (g b)
        ≤ α * ellDiam (k - 1) (seqPrefix x m) :=
          mul_le_mul_of_nonneg_left (hdist_le.trans hdiam) hα0.le
      _ < seqMinDist x m := hstrict

/-- Auxiliary strong-induction builder for the exponentially growing chain (`main.tex:612`):
starting from any index `m` with `0 < m.val`, produces a strictly increasing list of indices ending
at `m` whose first index is `< k`, with each step at most `k - 1` and `seqMinDist` growing by a
factor strictly exceeding `α`. -/
private theorem exists_exp_chain_to {α : ℝ} {k n : ℕ} {x : Fin n → E}
    (hα : 1 < α) (hk : 2 ≤ k) (hx : IsAlphaKSeq α k x) :
    ∀ m : Fin n, 0 < m.val →
      ∃ (r : ℕ) (hr : 0 < r) (idx : Fin r → Fin n),
        StrictMono idx ∧
        (∀ j : Fin r, 0 < (idx j).val) ∧
        (idx ⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ = m) ∧
        (m.val ≤ (r - 1) * (k - 1) + (k - 1)) ∧
        (∀ (j : Fin r) (hj : j.val + 1 < r),
          α * seqMinDist x (idx j) < seqMinDist x (idx ⟨j.val + 1, hj⟩)) := by
  intro m
  induction hm_val : m.val using Nat.strong_induction_on generalizing m with
  | ind v ih =>
    intro hm_pos
    by_cases hvk : v < k
    · refine ⟨1, Nat.one_pos, fun _ ↦ m, fun a b hab ↦ absurd hab (by omega),
        fun _ ↦ hm_val.symm ▸ hm_pos, rfl, by omega, fun j hj ↦ by omega⟩
    · have hkm : k ≤ m.val := by omega
      obtain ⟨i, hi_pos, him, hstep, hgrow⟩ := exists_step_back hα hk hx hkm
      have hiv : i.val < v := hm_val ▸ him
      obtain ⟨r, hr_pos, idx, hmono, hpos, hlast, hbound, hchain⟩ := ih i.val hiv i rfl hi_pos
      let idx' : Fin (r + 1) → Fin n := fun j ↦
        if h : j.val < r then idx ⟨j.val, h⟩ else m
      refine ⟨r + 1, Nat.succ_pos r, idx', ?_, ?_, ?_, ?_, ?_⟩
      · intro a b hab
        by_cases hb : b.val < r
        · have ha : a.val < r := lt_trans hab hb
          simp only [idx', ha, hb, ↓reduceDIte]
          exact hmono (show (⟨a.val, ha⟩ : Fin r) < ⟨b.val, hb⟩ from hab)
        · have ha : a.val < r := by omega
          simp only [idx', ha, hb, ↓reduceDIte]
          have hle : (idx ⟨a.val, ha⟩).val ≤
              (idx ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩).val := by
            by_cases heq : a.val = r - 1
            · exact le_of_eq (congrArg (fun t ↦ (idx t).val) (Fin.ext heq))
            · exact le_of_lt (hmono (show (⟨a.val, ha⟩ : Fin r) <
                ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩ from Fin.mk_lt_mk.2 (by omega)))
          rw [hlast] at hle
          exact Fin.lt_def.2 (lt_of_le_of_lt hle him)
      · intro j
        by_cases hj : j.val < r
        · simp only [idx', hj, ↓reduceDIte]
          exact hpos ⟨j.val, hj⟩
        · simp only [idx', hj, ↓reduceDIte]
          exact hm_val.symm ▸ hm_pos
      · simp [idx']
      · simp only [Nat.add_sub_cancel]
        have : r * (k - 1) = (r - 1) * (k - 1) + (k - 1) := by
          cases r with
          | zero => omega
          | succ r' => simp [Nat.succ_mul]
        omega
      · intro j hj
        by_cases hj1 : j.val + 1 < r
        · have hj0 : j.val < r := Nat.lt_of_succ_lt hj1
          simp only [idx', hj0, hj1, ↓reduceDIte]
          exact hchain ⟨j.val, hj0⟩ hj1
        · have hj_eq : j.val = r - 1 := by omega
          have hj0 : j.val < r := by omega
          simp only [idx', hj0, hj1, ↓reduceDIte]
          have hidx_eq : idx ⟨j.val, hj0⟩ = i := by
            rw [← hlast]
            exact congrArg idx (Fin.ext hj_eq)
          rw [hidx_eq]
          exact hgrow

/-- **Exponential chain lemma** (`main.tex:612`): from any `(α, k)`-sequence `x : Fin n → E` with
`1 < α`, `2 ≤ k`, and `2 ≤ n`, extract a strictly increasing chain of length `r ≥ 1` such that
`n ≤ r * (k - 1) + 1` (and `n - k ≤ (r - 1) * (k - 1)`) and `seqMinDist` grows strictly by a
factor `> α` at every step. -/
theorem exists_exp_chain {α : ℝ} {k n : ℕ} {x : Fin n → E}
    (hα : 1 < α) (hk : 2 ≤ k) (hn : 2 ≤ n) (hx : IsAlphaKSeq α k x) :
    ∃ (r : ℕ) (idx : Fin r → Fin n),
      0 < r ∧
      StrictMono idx ∧
      (∀ j : Fin r, 0 < (idx j).val) ∧
      n ≤ r * (k - 1) + 1 ∧
      (∀ (j : Fin r) (hj : j.val + 1 < r),
        α * seqMinDist x (idx j) < seqMinDist x (idx ⟨j.val + 1, hj⟩)) := by
  have hm_pos : 0 < (⟨n - 1, by omega⟩ : Fin n).val := by simp; omega
  obtain ⟨r, hr_pos, idx, hmono, hpos, _, hbound, hchain⟩ :=
    exists_exp_chain_to hα hk hx ⟨n - 1, by omega⟩ hm_pos
  refine ⟨r, idx, hr_pos, hmono, hpos, ?_, hchain⟩
  simp only at hbound
  have hmul : (r - 1) * (k - 1) + (k - 1) = r * (k - 1) := by
    cases r with
    | zero => omega
    | succ r' => simp [Nat.succ_mul]
  omega

/-- Iterated growth along a chain where each step multiplies `f` by strictly more than `α > 0`. -/
private theorem pow_mul_lt_of_step_gt {α : ℝ} {r : ℕ} {f : Fin r → ℝ}
    (hα : 0 < α) (hstep : ∀ (j : Fin r) (hj : j.val + 1 < r), α * f j < f ⟨j.val + 1, hj⟩) :
    ∀ {a b : Fin r}, a.val < b.val → α ^ (b.val - a.val) * f a < f b := by
  intro a b hab
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d + 1 := ⟨b.val - a.val - 1, by omega⟩
  induction d generalizing b with
  | zero =>
    have hdiff : b.val - a.val = 1 := by omega
    rw [hdiff, pow_one]
    have hlt : a.val + 1 < r := by omega
    have hb_eq : b = ⟨a.val + 1, hlt⟩ := Fin.ext (by omega)
    rw [hb_eq]
    exact hstep a hlt
  | succ d' ih =>
    have hprev_lt : a.val + d' + 1 < r := by omega
    let prev : Fin r := ⟨a.val + d' + 1, hprev_lt⟩
    have hih := ih (b := prev) (by dsimp [prev]; omega) (by dsimp [prev])
    have hnext := hstep prev (by dsimp [prev]; omega)
    have hb_eq : b = ⟨prev.val + 1, by dsimp [prev]; omega⟩ := Fin.ext (by dsimp [prev]; omega)
    rw [hb_eq]
    have hdiff : prev.val - a.val = d' + 1 := by dsimp [prev]; omega
    have hdiff2 : (prev.val + 1) - a.val = (d' + 1) + 1 := by dsimp [prev]; omega
    rw [hdiff] at hih
    rw [hdiff2, pow_succ', mul_assoc]
    exact lt_trans (mul_lt_mul_of_pos_left hih hα) hnext

/-! ### Lemma `lem_diameter` (`main.tex:320-322, 607-626`) -/

/-- **Lemma `lem_diameter` (sharp ceiling form, `main.tex:624`)**: if `1 < α < β` and `2 ≤ k`,
every `(α, k)`-sequence `x : Fin n → E` has a `(β, k)`-subsequence of length
`⌊n / (k * ⌈log_α β⌉)⌋`. -/
theorem exists_beta_subseq_ceil {α β : ℝ} {k n : ℕ} {x : Fin n → E}
    (hα : 1 < α) (hαβ : α < β) (hk : 2 ≤ k) (hx : IsAlphaKSeq α k x) :
    ∃ (m : ℕ) (sub : Fin m → Fin n),
      StrictMono sub ∧
      m = Nat.floor ((n : ℝ) / ((k : ℝ) * (Nat.ceil (Real.logb α β) : ℝ))) ∧
      IsAlphaKSeq β k (x ∘ sub) := by
  set s : ℕ := Nat.ceil (Real.logb α β)
  have hlog_gt_one : 1 < Real.logb α β := by
    rw [← Real.logb_self_eq_one hα]
    exact Real.logb_lt_logb hα (lt_trans zero_lt_one hα) hαβ
  have hs_ge_two : 2 ≤ s := by
    have h1 : (1 : ℝ) < (s : ℝ) := lt_of_lt_of_le hlog_gt_one (Nat.le_ceil _)
    have h1' : (1 : ℕ) < s := by exact_mod_cast h1
    omega
  set m : ℕ := Nat.floor ((n : ℝ) / ((k : ℝ) * (s : ℝ)))
  by_cases hm0 : m = 0
  · refine ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a, hm0.symm, isAlphaKSeq_iff.2 fun j ↦ Fin.elim0 j⟩
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    have hks_pos : (0 : ℝ) < (k : ℝ) * (s : ℝ) := by positivity
    have hm_le_div : (m : ℝ) ≤ (n : ℝ) / ((k : ℝ) * (s : ℝ)) :=
      Nat.floor_le (div_nonneg (Nat.cast_nonneg n) hks_pos.le)
    have hmks_le_n : m * k * s ≤ n := by
      have h1 : (m : ℝ) * ((k : ℝ) * (s : ℝ)) ≤ (n : ℝ) := (le_div_iff₀ hks_pos).1 hm_le_div
      have h2 : ((m * k * s : ℕ) : ℝ) ≤ (n : ℝ) := by
        calc ((m * k * s : ℕ) : ℝ) = (m : ℝ) * ((k : ℝ) * (s : ℝ)) := by push_cast; ring
          _ ≤ (n : ℝ) := h1
      exact_mod_cast h2
    have hn_ge_two : 2 ≤ n := by
      have : 1 * 2 * 2 ≤ m * k * s :=
        Nat.mul_le_mul (Nat.mul_le_mul hm_pos hk) hs_ge_two
      omega
    obtain ⟨r, idx, hr_pos, hidx_mono, hidx_pos, hr_bound, hchain⟩ :=
      exists_exp_chain hα hk hn_ge_two hx
    -- `n ≤ r * (k - 1) + 1 ≤ r * k`, so `m * s ≤ r`.
    have hn_le_rk : n ≤ r * k := by
      have h1 : r * (k - 1) + 1 ≤ r * k := by
        cases r with
        | zero => omega
        | succ r' =>
          have hmul : (r' + 1) * (k - 1) + (r' + 1) * 1 = (r' + 1) * (k - 1 + 1) :=
            (Nat.mul_add (r' + 1) (k - 1) 1).symm
          rw [mul_one, Nat.sub_add_cancel (by omega)] at hmul
          omega
      omega
    have hms_le_r : m * s ≤ r := by
      have : m * s * k ≤ r * k := by nlinarith
      exact Nat.le_of_mul_le_mul_right this (by omega)
    -- Select indices `idx ((t + 1) * s - 1)` for `t : Fin m`.
    let pick : Fin m → Fin r := fun t ↦ ⟨(t.val + 1) * s - 1, by
      have ht : t.val + 1 ≤ m := t.isLt
      have hprod : (t.val + 1) * s ≤ m * s := Nat.mul_le_mul_right s ht
      have hpos : 0 < (t.val + 1) * s := Nat.mul_pos (Nat.succ_pos _) (by omega)
      omega⟩
    have hpick_mono : StrictMono pick := by
      intro a b hab
      simp only [pick, Fin.lt_def]
      have h1 : (a.val + 1) * s < (b.val + 1) * s :=
        Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ hab) (by omega)
      have h2 : 0 < (a.val + 1) * s := Nat.mul_pos (Nat.succ_pos _) (by omega)
      omega
    refine ⟨m, idx ∘ pick, hidx_mono.comp hpick_mono, rfl, ?_⟩
    rw [isAlphaKSeq_iff]
    intro j hj i hij
    -- Let `pj = pick j`, `prev = pj - (s - 1)` so `idx (pick i) < idx prev`.
    have hprev_lt : (j.val + 1) * s - s < r := by
      have h1 : (j.val + 1) * s ≤ m * s := Nat.mul_le_mul_right s j.isLt
      omega
    let prev : Fin r := ⟨(j.val + 1) * s - s, hprev_lt⟩
    have hprev_lt_pj : prev.val < (pick j).val := by
      simp only [prev, pick]
      have h1 : (j.val + 1) * s ≥ s := Nat.le_mul_of_pos_left s (Nat.succ_pos _)
      omega
    have hdiff : (pick j).val - prev.val = s - 1 := by
      simp only [prev, pick]
      have h1 : (j.val + 1) * s ≥ s := Nat.le_mul_of_pos_left s (Nat.succ_pos _)
      omega
    have hα0 : 0 < α := lt_trans zero_lt_one hα
    have hpow_gt : α ^ (s - 1) * seqMinDist x (idx prev) < seqMinDist x (idx (pick j)) := by
      have h := pow_mul_lt_of_step_gt hα0 hchain hprev_lt_pj
      rwa [hdiff] at h
    -- `β / α ≤ α ^ (s - 1)`.
    have hbeta_div_le : β / α ≤ α ^ (s - 1) := by
      have hceil : Real.logb α β ≤ (s : ℝ) := Nat.le_ceil _
      have hrpow : β ≤ α ^ (s : ℝ) := by
        rw [← Real.rpow_logb hα0 hα.ne' (lt_trans (lt_trans zero_lt_one hα) hαβ)]
        exact Real.rpow_le_rpow_of_exponent_le hα.le hceil
      rw [Real.rpow_natCast] at hrpow
      rw [div_le_iff₀ hα0]
      have hs_eq : α ^ (s - 1) * α = α ^ s := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      rwa [hs_eq]
    have hdiam_lt : α * ellDiam (k - 1) (seqPrefix x (idx prev)) < seqMinDist x (idx prev) :=
      mul_ellDiam_lt_seqMinDist hx (hidx_pos prev)
    -- Every `x (idx (pick a))` with `a < j` lies in `seqPrefix x (idx prev)`.
    have hsub_pref : seqPrefix (x ∘ (idx ∘ pick)) j ⊆ seqPrefix x (idx prev) := by
      intro y hy
      rw [mem_seqPrefix_iff] at hy ⊢
      rcases hy with ⟨a, ha, rfl⟩
      have hpa_lt : (pick a).val < prev.val := by
        simp only [pick, prev]
        have h1 : (a.val + 1) * s ≤ j.val * s := Nat.mul_le_mul_right s ha
        have h2 : (j.val + 1) * s - s = j.val * s := by
          rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
        have h3 : 0 < (a.val + 1) * s := Nat.mul_pos (Nat.succ_pos _) (by omega)
        omega
      exact ⟨idx (pick a), hidx_mono hpa_lt, rfl⟩
    have hdiam_mono :
        ellDiam (k - 1) (seqPrefix (x ∘ (idx ∘ pick)) j) ≤
          ellDiam (k - 1) (seqPrefix x (idx prev)) :=
      ellDiam_mono (by omega) hsub_pref
    have hmin_le : seqMinDist x (idx (pick j)) ≤ dist (x (idx (pick i))) (x (idx (pick j))) :=
      seqMinDist_le x (hidx_mono (hpick_mono hij))
    have hβ_pos : 0 < β := lt_trans (lt_trans zero_lt_one hα) hαβ
    have hstep1 : β * ellDiam (k - 1) (seqPrefix x (idx prev)) <
        (β / α) * seqMinDist x (idx prev) := by
      have h := mul_lt_mul_of_pos_left hdiam_lt (div_pos hβ_pos hα0)
      rwa [← mul_assoc, div_mul_cancel₀ β hα0.ne'] at h
    have hstep2 : (β / α) * seqMinDist x (idx prev) ≤
        α ^ (s - 1) * seqMinDist x (idx prev) :=
      mul_le_mul_of_nonneg_right hbeta_div_le (seqMinDist_nonneg x (idx prev))
    calc β * ellDiam (k - 1) (seqPrefix (x ∘ (idx ∘ pick)) j)
        ≤ β * ellDiam (k - 1) (seqPrefix x (idx prev)) :=
          mul_le_mul_of_nonneg_left hdiam_mono hβ_pos.le
      _ < α ^ (s - 1) * seqMinDist x (idx prev) := lt_of_lt_of_le hstep1 hstep2
      _ < seqMinDist x (idx (pick j)) := hpow_gt
      _ ≤ dist ((x ∘ (idx ∘ pick)) i) ((x ∘ (idx ∘ pick)) j) := hmin_le

/-- **Lemma `lem_diameter` / `lem:cahnge_factor_in_seq`** (`main.tex:320-322`):
if `1 < α < β` and `2 ≤ k`, every `(α, k)`-sequence `x : Fin n → E` has a `(β, k)`-subsequence
of length at least `⌊n / (2 * k * log_α β)⌋`. -/
theorem exists_beta_subseq {α β : ℝ} {k n : ℕ} {x : Fin n → E}
    (hα : 1 < α) (hαβ : α < β) (hk : 2 ≤ k) (hx : IsAlphaKSeq α k x) :
    ∃ (m : ℕ) (sub : Fin m → Fin n),
      StrictMono sub ∧
      Nat.floor ((n : ℝ) / (2 * (k : ℝ) * Real.logb α β)) ≤ m ∧
      IsAlphaKSeq β k (x ∘ sub) := by
  obtain ⟨m, sub, hmono, hm, hseq⟩ := exists_beta_subseq_ceil hα hαβ hk hx
  refine ⟨m, sub, hmono, ?_, hseq⟩
  rw [hm]
  apply Nat.floor_mono
  have hlog_gt_one : 1 < Real.logb α β := by
    rw [← Real.logb_self_eq_one hα]
    exact Real.logb_lt_logb hα (lt_trans zero_lt_one hα) hαβ
  have hceil_lt : (Nat.ceil (Real.logb α β) : ℝ) ≤ 2 * Real.logb α β := by
    have hlt := Nat.ceil_lt_add_one (le_of_lt (lt_trans zero_lt_one hlog_gt_one))
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (Nat.ceil (Real.logb α β) : ℝ) :=
    lt_of_lt_of_le (lt_trans zero_lt_one hlog_gt_one) (Nat.le_ceil _)
  have hden_le : (k : ℝ) * (Nat.ceil (Real.logb α β) : ℝ) ≤ 2 * (k : ℝ) * Real.logb α β := by
    nlinarith
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (mul_pos hk_pos hs_pos) hden_le

end AlphaKBasic

/-! ### Lemma `lem:asp_ratio`: Sharp Repairs and Counterexample (`main.tex:661-669`) -/

section AspectRatioBounds

/-- **Sharp repair of Lemma `lem:asp_ratio`** (`main.tex:661-669`):
if `X` is covered by `k` component subsets `X_comp : Fin k → Finset E` (with `2 ≤ k`) and
`k ^ 2 < onlineCenterMeasure k X`, then there exists `i : Fin k` with `2 ≤ (X_comp i).card`
and `aspectRatio (X_comp i) > 2 ^ ((OC_k(X) - k^2) / (k * (k - 1)))`. -/
theorem exists_component_aspectRatio_gt_of_oc_gt_sq {E : Type*} [MetricSpace E]
    {k : ℕ} (hk : 2 ≤ k) {X : Finset E} (X_comp : Fin k → Finset E)
    (hcov : ∀ x ∈ X, ∃ i : Fin k, x ∈ X_comp i)
    (hoc : k ^ 2 < onlineCenterMeasure k X) :
    ∃ i : Fin k, 2 ≤ (X_comp i).card ∧
      (2 : ℝ) ^ (((onlineCenterMeasure k X : ℝ) - (k : ℝ) ^ 2) /
        ((k : ℝ) * ((k : ℝ) - 1))) < aspectRatio (X_comp i) := by
  classical
  set M := onlineCenterMeasure k X
  obtain ⟨x, hx_mem, hx_seq⟩ := exists_max_two_k_seq k X
  -- Assign each sequence index `t : Fin M` to a component `comp t` containing `x t`.
  let comp : Fin M → Fin k := fun t ↦ (hcov (x t) (hx_mem t)).choose
  have hcomp : ∀ t : Fin M, x t ∈ X_comp (comp t) := fun t ↦ (hcov (x t) (hx_mem t)).choose_spec
  -- By pigeonhole, some component `i` contains strictly more than `k` indices, and in fact
  -- `k * |S_i| ≥ M`.
  let fiber (i : Fin k) : Finset (Fin M) := Finset.univ.filter fun t ↦ comp t = i
  have hsum_fib : ∑ i : Fin k, (fiber i).card = M := by
    have hpart : Finset.univ.biUnion fiber = (Finset.univ : Finset (Fin M)) := by
      ext t
      simp [fiber]
    calc ∑ i : Fin k, (fiber i).card
        = (Finset.univ.biUnion fiber).card := by
          symm
          apply Finset.card_biUnion
          intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro t ha hb
          simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact hab (ha.symm.trans hb)
      _ = (Finset.univ : Finset (Fin M)).card := by rw [hpart]
      _ = M := by simp
  have hex_i : ∃ i : Fin k, M ≤ k * (fiber i).card := by
    by_contra hall
    push Not at hall
    have hlt : ∑ i : Fin k, k * (fiber i).card < ∑ _i : Fin k, M :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (fun i _ ↦ hall i)
    rw [← Finset.mul_sum, hsum_fib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨i, hi_mul⟩ := hex_i
  set m := (fiber i).card
  have hm_gt_k : k < m := by
    by_contra hle
    have : k * m ≤ k * k := Nat.mul_le_mul_left k (not_lt.1 hle)
    have : M ≤ k ^ 2 := by nlinarith
    omega
  -- Order `fiber i` strictly increasingly as `emb : Fin m ↪o Fin M`.
  let emb : Fin m ↪o Fin M := (fiber i).orderEmbOfFin rfl
  let y : Fin m → E := x ∘ emb
  have hy_seq : IsAlphaKSeq 2 k y := hx_seq.subseq (by norm_num) hk emb.strictMono
  have hy_mem : ∀ t : Fin m, y t ∈ X_comp i := fun t ↦ by
    have hmem : emb t ∈ fiber i := (fiber i).orderEmbOfFin_mem rfl t
    have hci : comp (emb t) = i := (Finset.mem_filter.1 hmem).2
    simpa [y, hci] using hcomp (emb t)
  have hm_ge_two : 2 ≤ m := by omega
  have hcard_Xi : 2 ≤ (X_comp i).card := by
    have hinj := hy_seq.injective (by norm_num)
    let f : Fin m ↪ X_comp i :=
      ⟨fun t ↦ ⟨y t, hy_mem t⟩, fun _ _ h ↦ hinj (congrArg Subtype.val h)⟩
    have hle : m ≤ (X_comp i).card := by simpa using Fintype.card_le_of_embedding f
    omega
  -- Extract an exponential chain of length `r` inside `y`.
  obtain ⟨r, idx, hr_pos, hidx_mono, hidx_pos, hr_bound, hchain⟩ :=
    exists_exp_chain (by norm_num : (1 : ℝ) < 2) hk hm_ge_two hy_seq
  have hr_ge_two : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    rw [hr1, one_mul] at hr_bound
    omega
  let j0 : Fin r := ⟨0, hr_pos⟩
  let j1 : Fin r := ⟨r - 1, by omega⟩
  have hj01 : j0.val < j1.val := by simp [j0, j1]; omega
  have hgrow := pow_mul_lt_of_step_gt (by norm_num : (0 : ℝ) < 2) hchain hj01
  have hdiff : j1.val - j0.val = r - 1 := by simp [j0, j1]
  rw [hdiff] at hgrow
  -- Realize `seqMinDist y (idx j0)` and `seqMinDist y (idx j1)` as distances between points in
  -- `X_comp i`.
  obtain ⟨a0, ha0_lt, ha0_eq⟩ := exists_eq_seqMinDist y (hidx_pos j0)
  obtain ⟨a1, ha1_lt, ha1_eq⟩ := exists_eq_seqMinDist y (hidx_pos j1)
  have hy_inj := hy_seq.injective (by norm_num)
  have hne0 : y a0 ≠ y (idx j0) := fun h ↦ absurd (hy_inj h) (Fin.ne_of_lt ha0_lt)
  have hd0_pos : 0 < seqMinDist y (idx j0) := by
    rw [← ha0_eq]
    exact dist_pos.2 hne0
  have hratio_gt : (2 : ℝ) ^ (r - 1) < seqMinDist y (idx j1) / seqMinDist y (idx j0) :=
    (lt_div_iff₀ hd0_pos).2 hgrow
  have hratio_le_asp : seqMinDist y (idx j1) / seqMinDist y (idx j0) ≤ aspectRatio (X_comp i) :=
    div_le_aspectRatio hcard_Xi (hy_mem a1) (hy_mem (idx j1)) (hy_mem a0) (hy_mem (idx j0))
      hne0 (seqMinDist_nonneg y (idx j1)) (le_of_eq ha1_eq.symm) (le_of_eq ha0_eq)
  -- Compare exponents: `(M - k^2) / (k * (k - 1)) ≤ r - 1`.
  have hexp_le : ((M : ℝ) - (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) - 1)) ≤ ((r - 1 : ℕ) : ℝ) := by
    have hden_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by
      have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    rw [div_le_iff₀ hden_pos]
    have h1 : m - k ≤ (r - 1) * (k - 1) := by
      have hmul : (r - 1) * (k - 1) + (k - 1) = r * (k - 1) := by
        cases r with
        | zero => omega
        | succ r' => simp [Nat.succ_mul]
      omega
    have h2 : M - k ^ 2 ≤ k * (m - k) := by
      rw [Nat.mul_sub_left_distrib]
      have : k * k = k ^ 2 := by ring
      omega
    have h3 : M - k ^ 2 ≤ (r - 1) * (k * (k - 1)) := by
      calc M - k ^ 2 ≤ k * (m - k) := h2
        _ ≤ k * ((r - 1) * (k - 1)) := Nat.mul_le_mul_left k h1
        _ = (r - 1) * (k * (k - 1)) := by ring
    have h3R : ((M - k ^ 2 : ℕ) : ℝ) ≤ (((r - 1) * (k * (k - 1)) : ℕ) : ℝ) := by exact_mod_cast h3
    rw [Nat.cast_sub (le_of_lt hoc), Nat.cast_pow, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at h3R
    exact h3R
  have hpow_le : (2 : ℝ) ^ (((M : ℝ) - (k : ℝ) ^ 2) / ((k : ℝ) * ((k : ℝ) - 1))) ≤
      (2 : ℝ) ^ (r - 1) := by
    rw [← Real.rpow_natCast (2 : ℝ) (r - 1)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  exact ⟨i, hcard_Xi, lt_of_le_of_lt hpow_le (lt_of_lt_of_le hratio_gt hratio_le_asp)⟩

/-- **Literal exponent form of Lemma `lem:asp_ratio`** when `k ^ 3 ≤ onlineCenterMeasure k X`:
there exists `i : Fin k` with `2 ≤ (X_comp i).card` and
`2 ^ (OC_k(X) / k^2) < aspectRatio (X_comp i)`. -/
theorem exists_component_aspectRatio_gt_of_oc_ge_cube {E : Type*} [MetricSpace E]
    {k : ℕ} (hk : 2 ≤ k) {X : Finset E} (X_comp : Fin k → Finset E)
    (hcov : ∀ x ∈ X, ∃ i : Fin k, x ∈ X_comp i)
    (hoc : k ^ 3 ≤ onlineCenterMeasure k X) :
    ∃ i : Fin k, 2 ≤ (X_comp i).card ∧
      (2 : ℝ) ^ ((onlineCenterMeasure k X : ℝ) / (k : ℝ) ^ 2) < aspectRatio (X_comp i) := by
  have hk2_lt_k3 : k ^ 2 < k ^ 3 := by
    have : k ^ 3 = k ^ 2 * k := by ring
    have hpos : 0 < k ^ 2 := by positivity
    nlinarith
  obtain ⟨i, hcard, hasp⟩ :=
    exists_component_aspectRatio_gt_of_oc_gt_sq hk X_comp hcov (lt_of_lt_of_le hk2_lt_k3 hoc)
  refine ⟨i, hcard, lt_of_le_of_lt ?_ hasp⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hocR : (k : ℝ) ^ 3 ≤ (onlineCenterMeasure k X : ℝ) := by exact_mod_cast hoc
  have hden1 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
  rw [div_le_div_iff₀ hden1 hden2]
  nlinarith

/-- Logarithmic upper bound on `onlineCenterMeasure k X` from a uniform upper bound `M ≥ 1` on
component aspect ratios (for Section 6, `thm:asp_ratio_bound`). -/
theorem onlineCenterMeasure_le_of_aspectRatio_le {E : Type*} [MetricSpace E]
    {k : ℕ} (hk : 2 ≤ k) {X : Finset E} (X_comp : Fin k → Finset E)
    (hcov : ∀ x ∈ X, ∃ i : Fin k, x ∈ X_comp i)
    {M : ℝ} (hM : 1 ≤ M) (hasp : ∀ i : Fin k, 2 ≤ (X_comp i).card → aspectRatio (X_comp i) ≤ M) :
    (onlineCenterMeasure k X : ℝ) ≤
      (k : ℝ) ^ 2 + (k : ℝ) * ((k : ℝ) - 1) * Real.logb 2 M := by
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogM_nonneg : 0 ≤ Real.logb 2 M := Real.logb_nonneg (by norm_num) hM
  by_cases hoc : k ^ 2 < onlineCenterMeasure k X
  · obtain ⟨i, hcard, hgt⟩ := exists_component_aspectRatio_gt_of_oc_gt_sq hk X_comp hcov hoc
    have hlt : (2 : ℝ) ^ (((onlineCenterMeasure k X : ℝ) - (k : ℝ) ^ 2) /
        ((k : ℝ) * ((k : ℝ) - 1))) < M := lt_of_lt_of_le hgt (hasp i hcard)
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) _) hlt
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hden_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) - 1) := by nlinarith
    have hmul : (onlineCenterMeasure k X : ℝ) - (k : ℝ) ^ 2 <
        (k : ℝ) * ((k : ℝ) - 1) * Real.logb 2 M := by
      have := (div_lt_iff₀ hden_pos).1 hlog
      linarith
    linarith
  · have hle : (onlineCenterMeasure k X : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast not_lt.1 hoc
    have hterm : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) * Real.logb 2 M :=
      mul_nonneg (by nlinarith) hlogM_nonneg
    linarith

/-- **Counterexample to the literal statement of Lemma `lem:asp_ratio`** (`main.tex:661-663`):
with `k = 2` and `X = {0, 1, 4, 15} ⊆ ℝ¹` partitioned into `X₁ = {0, 1}` and `X₂ = {4, 15}`,
we have `onlineCenterMeasure 2 X = 4 ≥ 1` and both components have cardinality `2` (so aspect
ratios are well-defined and positive), yet `aspectRatio Xᵢ = 1 < 2 = 2 ^ (OC_2(X) / 2^2)` for
every component `i`. -/
theorem counterexample_lem_asp_ratio :
    ∃ (X : Finset (EuclideanSpace ℝ (Fin 1)))
      (X_comp : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1))),
      (∀ x ∈ X, ∃ i : Fin 2, x ∈ X_comp i) ∧
      (∀ i : Fin 2, 2 ≤ (X_comp i).card) ∧
      1 ≤ onlineCenterMeasure 2 X ∧
      ∀ i : Fin 2, aspectRatio (X_comp i) <
        (2 : ℝ) ^ ((onlineCenterMeasure 2 X : ℝ) / (2 : ℝ) ^ 2) := by
  classical
  let pt (a : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ a)
  have hdist : ∀ a b : ℝ, dist (pt a) (pt b) = |a - b| := fun a b ↦ by
    rw [EuclideanSpace.dist_eq]
    simp [pt, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hpt_inj : Function.Injective pt := fun a b h ↦ by
    have : (pt a).ofLp 0 = (pt b).ofLp 0 := congrArg (fun v ↦ v.ofLp 0) h
    simpa [pt] using this
  let X₁ : Finset (EuclideanSpace ℝ (Fin 1)) := {pt 0, pt 1}
  let X₂ : Finset (EuclideanSpace ℝ (Fin 1)) := {pt 4, pt 15}
  let X : Finset (EuclideanSpace ℝ (Fin 1)) := {pt 0, pt 1, pt 4, pt 15}
  let X_comp : Fin 2 → Finset (EuclideanSpace ℝ (Fin 1)) := ![X₁, X₂]
  have h01 : pt 0 ≠ pt 1 := fun h ↦ by linarith [hpt_inj h]
  have h415 : pt 4 ≠ pt 15 := fun h ↦ by linarith [hpt_inj h]
  -- Show `pt 0, pt 1, pt 4, pt 15` is a `(2, 2)`-sequence.
  let seq : Fin 4 → EuclideanSpace ℝ (Fin 1) := ![pt 0, pt 1, pt 4, pt 15]
  have hseq : IsAlphaKSeq 2 2 seq := by
    rw [isAlphaKSeq_iff]
    intro j hj i hij
    fin_cases j
    · exact absurd hj (by decide)
    · -- `j = 1`, `seqPrefix seq 1 = {pt 0}`, `ellDiam 1 {pt 0} = 0`.
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
      subst hi0
      have hcard : (seqPrefix seq 1).card ≤ 1 := card_seqPrefix_le seq 1
      change 2 * ellDiam 1 (seqPrefix seq 1) < dist (seq 0) (seq 1)
      rw [ellDiam_eq_zero_of_card_le hcard, mul_zero]
      change 0 < dist (pt 0) (pt 1)
      rw [hdist]
      norm_num
    · -- `j = 2`, `seqPrefix seq 2 ⊆ {pt 0, pt 1}` has diameter `≤ 1`, while `dist ≥ 3 > 2`.
      change 2 * ellDiam 1 (seqPrefix seq 2) < dist (seq i) (seq 2)
      have hdiam_le : ellDiam 1 (seqPrefix seq 2) ≤ 1 := by
        refine ellDiam_le_of_cover (by norm_num) (fun _ ↦ {pt 0, pt 1}) ?_ ?_
        · intro y hy
          rw [mem_seqPrefix_iff] at hy
          rcases hy with ⟨a, ha, rfl⟩
          refine ⟨0, ?_⟩
          fin_cases a <;> simp [seq] at ha ⊢
        · intro _
          apply Metric.diam_le_of_forall_dist_le (by norm_num)
          intro x hx y hy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rw [hdist] <;> norm_num
      have hd_ge : (3 : ℝ) ≤ dist (seq i) (seq 2) := by
        fin_cases i
        · change (3 : ℝ) ≤ dist (pt 0) (pt 4); rw [hdist]; norm_num
        · change (3 : ℝ) ≤ dist (pt 1) (pt 4); rw [hdist]; norm_num
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
      linarith
    · -- `j = 3`, `seqPrefix seq 3 ⊆ {pt 0, pt 1, pt 4}` has diameter `≤ 4`, while `dist ≥ 11 > 8`.
      change 2 * ellDiam 1 (seqPrefix seq 3) < dist (seq i) (seq 3)
      have hdiam_le : ellDiam 1 (seqPrefix seq 3) ≤ 4 := by
        refine ellDiam_le_of_cover (by norm_num) (fun _ ↦ {pt 0, pt 1, pt 4}) ?_ ?_
        · intro y hy
          rw [mem_seqPrefix_iff] at hy
          rcases hy with ⟨a, ha, rfl⟩
          refine ⟨0, ?_⟩
          fin_cases a <;> simp [seq] at ha ⊢
        · intro _
          apply Metric.diam_le_of_forall_dist_le (by norm_num)
          intro x hx y hy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
            rw [hdist] <;> norm_num
      have hd_ge : (11 : ℝ) ≤ dist (seq i) (seq 3) := by
        fin_cases i
        · change (11 : ℝ) ≤ dist (pt 0) (pt 15); rw [hdist]; norm_num
        · change (11 : ℝ) ≤ dist (pt 1) (pt 15); rw [hdist]; norm_num
        · change (11 : ℝ) ≤ dist (pt 4) (pt 15); rw [hdist]; norm_num
        · exact absurd hij (by decide)
      linarith
  have hoc_ge_four : 4 ≤ onlineCenterMeasure 2 X := by
    apply length_le_onlineCenterMeasure (x := seq) _ hseq
    intro i
    fin_cases i <;> simp [seq, X]
  have hasp_pair : ∀ a b : ℝ, a ≠ b →
      aspectRatio ({pt a, pt b} : Finset (EuclideanSpace ℝ (Fin 1))) = 1 := by
    intro a b hab
    have hne : pt a ≠ pt b := fun h ↦ hab (hpt_inj h)
    let P : Finset (EuclideanSpace ℝ (Fin 1)) := {pt a, pt b}
    have hdiam : Metric.diam (P : Set (EuclideanSpace ℝ (Fin 1))) = |a - b| := by
      apply le_antisymm
      · apply Metric.diam_le_of_forall_dist_le (abs_nonneg _)
        intro x hx y hy
        simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · rw [dist_self]; exact abs_nonneg _
        · rw [hdist]
        · rw [hdist, abs_sub_comm]
        · rw [dist_self]; exact abs_nonneg _
      · have hle := Metric.dist_le_diam_of_mem P.finite_toSet.isBounded
          (show pt a ∈ (P : Set (EuclideanSpace ℝ (Fin 1))) by simp [P])
          (show pt b ∈ (P : Set (EuclideanSpace ℝ (Fin 1))) by simp [P])
        rwa [hdist] at hle
    have hmin : minPairDist P = |a - b| := by
      have hcardP : 2 ≤ P.card := by simp [P, Finset.card_pair hne]
      obtain ⟨x, hx, y, hy, hxy, hdist_min, _⟩ := exists_minPairDist hcardP
      rw [← hdist_min]
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact hdist a b
      · rw [hdist, abs_sub_comm]
      · exact absurd rfl hxy
    rw [aspectRatio_eq_div]
    change Metric.diam (P : Set (EuclideanSpace ℝ (Fin 1))) / minPairDist P = 1
    rw [hdiam, hmin, div_self (abs_ne_zero.2 (sub_ne_zero.2 hab))]
  refine ⟨X, X_comp, ?_, ?_, by omega, ?_⟩
  · intro x hx
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [X_comp, X₁]⟩
    · exact ⟨0, by simp [X_comp, X₁]⟩
    · exact ⟨1, by simp [X_comp, X₂]⟩
    · exact ⟨1, by simp [X_comp, X₂]⟩
  · intro i
    fin_cases i
    · simp [X_comp, X₁, Finset.card_pair h01]
    · simp [X_comp, X₂, Finset.card_pair h415]
  · intro i
    have hexp_ge_one : (1 : ℝ) ≤ (onlineCenterMeasure 2 X : ℝ) / (2 : ℝ) ^ 2 := by
      have h4 : (4 : ℝ) ≤ (onlineCenterMeasure 2 X : ℝ) := by exact_mod_cast hoc_ge_four
      linarith
    have hpow_ge_two : (2 : ℝ) ≤ (2 : ℝ) ^ ((onlineCenterMeasure 2 X : ℝ) / (2 : ℝ) ^ 2) := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ (2 : ℝ) ^ ((onlineCenterMeasure 2 X : ℝ) / (2 : ℝ) ^ 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_ge_one
    fin_cases i
    · change aspectRatio ({pt 0, pt 1} : Finset (EuclideanSpace ℝ (Fin 1))) < _
      rw [hasp_pair 0 1 (by norm_num)]
      linarith
    · change aspectRatio ({pt 4, pt 15} : Finset (EuclideanSpace ℝ (Fin 1))) < _
      rw [hasp_pair 4 15 (by norm_num)]
      linarith

end AspectRatioBounds

end Papers.arxiv_2012_14512
