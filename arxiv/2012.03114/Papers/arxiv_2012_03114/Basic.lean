module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Bakharev, A. Enin, K. Kalinin, Yu.
   Petrova, N. Rastegaev, S. Tikhomirov, "Optimal polymer slugs injection profiles",
   arXiv:2012.03114, https://arxiv.org/abs/2012.03114, DOI:
   https://doi.org/10.1016/j.cam.2022.115042. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Algebra.BigOperators.Finset.PartialSum

import PaperLib.Algebra.BigOperators.ByParts
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Problem Statement, Slug Configurations, Injection Profiles, and No-Breakthrough Conditions

Foundational mathematical formalization of the graded viscosity banks (GVB) optimization setup from
Section 2 (`lines 1–80, 118–130`) of F. Bakharev, A. Enin, K. Kalinin, Yu. Petrova, N. Rastegaev,
and S. Tikhomirov, *Optimal polymer slugs injection profiles* (`arXiv:2012.03114`).

## Main declarations

* `Papers.arxiv_2012_03114.mobility`: Darcy mobility $m(c) = k / \mu(c)$ from permeability $k$
  and viscosity $\mu(c)$, with positivity, strict antitone monotonicity, and $C^1$ regularity
  transfer.
* `Papers.arxiv_2012_03114.SlugPartition`, `Papers.arxiv_2012_03114.partitionMesh`,
  `Papers.arxiv_2012_03114.insertPoint`: strictly decreasing concentration partitions
  $c_{\max} = c_0 > c_1 > \dots > c_n = c_{\min}$, partition mesh
  $\delta(\mathbf{c}) = \max_j (c_j - c_{j+1})$, and single-point refinement.
* `Papers.arxiv_2012_03114.SlugConfig`, `Papers.arxiv_2012_03114.cumulTime`,
  `Papers.arxiv_2012_03114.boundaryInjection`,
  `Papers.arxiv_2012_03114.injectionProfile`, `Papers.arxiv_2012_03114.polymerVolume`:
  $n$-configurations $(\mathbf{c}, \mathbf{t})$, cumulative switching times
  $T_j = \sum_{k < j} t_k$, injection boundary function $\mathcal{C}(t)$, inverse injection
  profile $\mathcal{T}(c)$, and total injected polymer mass
  $V(\mathbf{c}, \mathbf{t})$ with exact summation-by-parts and
  integral identities.
* `Papers.arxiv_2012_03114.NoBreakthrough`, `Papers.arxiv_2012_03114.IsOptimalConfig`,
  `Papers.arxiv_2012_03114.equalityCumulTime`, `Papers.arxiv_2012_03114.boundaryVolume`,
  `isBoundaryEquality_of_isOptimalConfig`: no-breakthrough inequalities, optimal
  $n$-configurations, explicit equality solution, and proof of Remark `\ref{rmk1}`.
* `Papers.arxiv_2012_03114.limitingProfile`,
  `Papers.arxiv_2012_03114.limitingProfile_eq_viscosity`: limiting optimal injection profile
  $\mathcal{T}^\infty(c) = 1 - (m(c_{\max}) / m(c))^\beta = 1 - (\mu(c) / \mu(c_{\max}))^\beta$.

## Source correspondence

* `02-ProblemStatement.tex`, Section 2 (`lines 3–78, 120–126`):
  - `lines 3–10`: `mobility`, `mobility_pos`, `mobility_strictAntiOn`, `mobility_contDiffOn`.
  - `lines 19–28`, `\label{02-injection_profile}`: `SlugPartition`, `SlugConfig`, `cumulTime`,
    `boundaryInjection`, `injectionProfile`.
  - `lines 30–35`, `\label{02-volume_function}`: `polymerVolume`, `polymerVolume_eq_sum_sub_mul`,
    `intervalIntegral_injectionProfile`, `polymerVolume_eq_integral_of_zero`.
  - `lines 38–61`, `\label{02-configuration}`: `NoBreakthrough`,
    `IsOptimalConfig`.
  - `lines 63–78`, `\label{Tj-general}`: `equalityCumulTime`, `boundaryVolume`,
    `equalityCumulTime_le_cumulTime`, `mkEqualityConfig`, `isBoundaryEquality_of_isOptimalConfig`.
  - `lines 120–126`, `\label{02-main_theorem}`: `limitingProfile`,
    `limitingProfile_eq_viscosity`.

## Formalization Notes

None for the general configuration setup in this module (note that `\eqref{02-injection_profile}`
defines $\mathcal{T}(c)$ on half-open partition pieces $[c_{j+1}, c_j)$ for $j \ge 1$ and $c_{\max}$
at the right endpoint so interior partition points are not double-counted, matching the partition
selection in `06-New-proof.tex`, line 196; and the integral equality in `\eqref{02-volume_function}`
corresponds to $c_{\min} = 0$, while in general $V = \int_{c_{\min}}^{c_{\max}} \mathcal{T}(c)\,dc +
c_{\min}$).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2012_03114

/-! ### 1. Viscosity and Darcy mobility -/

/-- Darcy mobility function $m(c) = k / \mu(c)$ associated with permeability `k` and viscosity
`μ`. -/
noncomputable def mobility (k : ℝ) (μ : ℝ → ℝ) (c : ℝ) : ℝ :=
  k / μ c

/-- Definitional unfolding of `mobility`. -/
theorem mobility_def (k : ℝ) (μ : ℝ → ℝ) (c : ℝ) :
    mobility k μ c = k / μ c := rfl

@[simp, grind =]
theorem mobility_apply (k : ℝ) (μ : ℝ → ℝ) (c : ℝ) :
    mobility k μ c = k / μ c := rfl

/-- Positivity of `mobility k μ` on a set `s` where `0 < k` and `0 < μ`. -/
theorem mobility_pos {k : ℝ} {μ : ℝ → ℝ} {s : Set ℝ} (hk : 0 < k)
    (hμ : ∀ c ∈ s, 0 < μ c) : ∀ c ∈ s, 0 < mobility k μ c :=
  fun c hc ↦ div_pos hk (hμ c hc)

/-- Strict antitone monotonicity of `mobility k μ` on `s` when `0 < k`, `0 < μ`, and `μ` is
strictly increasing on `s`. -/
theorem mobility_strictAntiOn {k : ℝ} {μ : ℝ → ℝ} {s : Set ℝ} (hk : 0 < k)
    (hμ_pos : ∀ c ∈ s, 0 < μ c) (hμ_mono : StrictMonoOn μ s) :
    StrictAntiOn (mobility k μ) s := by
  intro a ha b hb hab
  simp only [mobility]
  exact div_lt_div_of_pos_left hk (hμ_pos a ha) (hμ_mono ha hb hab)

/-- $C^1$ regularity of `mobility k μ` on `s` when `μ` is $C^1$ and nonvanishing on `s`. -/
theorem mobility_contDiffOn {k : ℝ} {μ : ℝ → ℝ} {s : Set ℝ}
    (hμ_cd : ContDiffOn ℝ 1 μ s) (hμ_ne : ∀ c ∈ s, μ c ≠ 0) :
    ContDiffOn ℝ 1 (mobility k μ) s :=
  contDiffOn_const.div hμ_cd hμ_ne

/-! ### 2. Concentration partitions, mesh size, and point insertion -/

/-- A concentration partition $c_{\max} = c_0 > c_1 > \dots > c_n = c_{\min}$ of
$[c_{\min}, c_{\max}]$. Note that `Fin (n + 1)` indexes the $n + 1$ values $c_1, \dots, c_{n+1}$
from the paper (shifted to $0$-based indices $0, \dots, n$). -/
@[ext]
structure SlugPartition (c_min c_max : ℝ) (n : ℕ) where
  /-- Concentration levels in strictly decreasing order. -/
  c : Fin (n + 1) → ℝ
  /-- Highest concentration at index `0`. -/
  c_zero : c 0 = c_max
  /-- Lowest concentration at index `Fin.last n`. -/
  c_last : c (Fin.last n) = c_min
  /-- Strict decrease along indices. -/
  strictAnti_c : StrictAnti c

namespace SlugPartition

variable {c_min c_max : ℝ} {n : ℕ}

@[simp]
theorem c_zero_eq (p : SlugPartition c_min c_max n) : p.c 0 = c_max :=
  p.c_zero

@[simp]
theorem c_last_eq (p : SlugPartition c_min c_max n) : p.c (Fin.last n) = c_min :=
  p.c_last

/-- Every concentration level lies in `[c_min, c_max]`. -/
theorem c_mem_Icc (p : SlugPartition c_min c_max n) (i : Fin (n + 1)) :
    p.c i ∈ Set.Icc c_min c_max := by
  refine ⟨?_, ?_⟩
  · calc
      c_min = p.c (Fin.last n) := p.c_last.symm
      _ ≤ p.c i := p.strictAnti_c.antitone (Fin.le_last i)
  · calc
      p.c i ≤ p.c 0 := p.strictAnti_c.antitone (Fin.zero_le i)
      _ = c_max := p.c_zero

/-- Consecutive monotonicity $c_{j+1} \le c_j$. -/
theorem c_succ_le_castSucc (p : SlugPartition c_min c_max n) (j : Fin n) :
    p.c j.succ ≤ p.c j.castSucc :=
  (p.strictAnti_c j.castSucc_lt_succ).le

/-- Every consecutive step $c_j - c_{j+1}$ is strictly positive. -/
theorem sub_succ_pos (p : SlugPartition c_min c_max n) (j : Fin n) :
    0 < p.c j.castSucc - p.c j.succ :=
  sub_pos.mpr (p.strictAnti_c j.castSucc_lt_succ)

/-- A partition with $n \ge 1$ slugs implies $c_{\min} < c_{\max}$. -/
theorem c_min_lt_c_max (p : SlugPartition c_min c_max n) (hn : 1 ≤ n) :
    c_min < c_max := by
  calc
    c_min = p.c (Fin.last n) := p.c_last.symm
    _ < p.c 0 := p.strictAnti_c (Fin.mk_lt_mk.mpr hn)
    _ = c_max := p.c_zero

/-- Uniform $n$-slug partition of $[c_{\min}, c_{\max}]$ for $c_{\min} < c_{\max}$ and $n \ge 1$. -/
noncomputable def uniform (hc : c_min < c_max) (n : ℕ) (hn : 1 ≤ n) :
    SlugPartition c_min c_max n where
  c i := c_max - (i.val : ℝ) / (n : ℝ) * (c_max - c_min)
  c_zero := by simp
  c_last := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    simp [Fin.val_last]
    field_simp
    ring
  strictAnti_c i j hij := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hgap : 0 < c_max - c_min := sub_pos.mpr hc
    have hdiv : (i.val : ℝ) / (n : ℝ) < (j.val : ℝ) / (n : ℝ) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hn_pos
    nlinarith

/-- Mesh size (rank) $\delta(\mathbf{c}) = \max_{0 \le j < n} (c_j - c_{j+1})$ of a partition. -/
noncomputable def partitionMesh (p : SlugPartition c_min c_max n) : ℝ :=
  if h : 0 < n then
    Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      (fun j : Fin n ↦ p.c j.castSucc - p.c j.succ)
  else 0

/-- Definitional unfolding of `partitionMesh` for `1 ≤ n`. -/
theorem partitionMesh_eq_sup' (p : SlugPartition c_min c_max n) (hn : 1 ≤ n) :
    p.partitionMesh =
      Finset.sup' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
        (fun j : Fin n ↦ p.c j.castSucc - p.c j.succ) :=
  dite_eq_left (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)

/-- Every consecutive gap $c_j - c_{j+1}$ is bounded above by `p.partitionMesh`. -/
theorem sub_le_partitionMesh (p : SlugPartition c_min c_max n) (j : Fin n) :
    p.c j.castSucc - p.c j.succ ≤ p.partitionMesh := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ by subst h; exact Fin.elim0 j)
  rw [p.partitionMesh_eq_sup' hn]
  exact Finset.le_sup' (fun k : Fin n ↦ p.c k.castSucc - p.c k.succ) (Finset.mem_univ j)

/-- For $n \ge 1$, the partition mesh is strictly positive. -/
theorem partitionMesh_pos (p : SlugPartition c_min c_max n) (hn : 1 ≤ n) :
    0 < p.partitionMesh :=
  lt_of_lt_of_le (p.sub_succ_pos ⟨0, hn⟩) (p.sub_le_partitionMesh ⟨0, hn⟩)

/-- For $n \ge 1$, some index $k$ attains `p.partitionMesh`. -/
theorem exists_eq_partitionMesh (p : SlugPartition c_min c_max n) (hn : 1 ≤ n) :
    ∃ k : Fin n, p.c k.castSucc - p.c k.succ = p.partitionMesh := by
  rw [p.partitionMesh_eq_sup' hn]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    (fun j : Fin n ↦ p.c j.castSucc - p.c j.succ)
  exact ⟨k, hk.symm⟩

/-- The partition mesh never exceeds $c_{\max} - c_{\min}$. -/
theorem partitionMesh_le (p : SlugPartition c_min c_max n) (hn : 1 ≤ n) :
    p.partitionMesh ≤ c_max - c_min := by
  obtain ⟨k, hk⟩ := p.exists_eq_partitionMesh hn
  rw [← hk]
  have h1 := (p.c_mem_Icc k.castSucc).2
  have h2 := (p.c_mem_Icc k.succ).1
  linarith

/-- Every point $c \in [c_{\min}, c_{\max})$ lies in a unique half-open partition interval
$[c_{j+1}, c_j)$. -/
theorem existsUnique_mem_Ico (p : SlugPartition c_min c_max n) {c : ℝ}
    (hc_min : c_min ≤ c) (hc_max : c < c_max) :
    ∃! j : Fin n, p.c j.succ ≤ c ∧ c < p.c j.castSucc := by
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have h0' : (Fin.last 0 : Fin 1) = 0 := rfl
    have heq : c_min = c_max := by rw [← p.c_last, h0', p.c_zero]
    linarith
  have h_ex : ∃ j : Fin n, p.c j.succ ≤ c ∧ c < p.c j.castSucc := by
    let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ p.c j.succ ≤ c
    have hS : S.Nonempty := by
      refine ⟨⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      have hlast : (⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin n).succ = Fin.last n := by
        ext
        simp [Fin.succ, Fin.val_last]
        omega
      rw [hlast, p.c_last]
      exact hc_min
    let j := S.min' hS
    have hj_mem : p.c j.succ ≤ c := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨j, hj_mem, ?_⟩
    by_cases hj0 : j.val = 0
    · have hj_eq : j.castSucc = 0 := Fin.ext hj0
      rw [hj_eq, p.c_zero]
      exact hc_max
    · let j_prev : Fin n := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
      have hlt : j_prev < j := Fin.mk_lt_mk.mpr (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.one_pos)
      have hnot : j_prev ∉ S := fun hm ↦ not_lt_of_ge (Finset.min'_le S j_prev hm) hlt
      have hj_succ : j_prev.succ = j.castSucc := by
        ext
        simp [j_prev]
        omega
      have hlt_c : c < p.c j_prev.succ := by
        by_contra hle
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hle⟩)
      rwa [hj_succ] at hlt_c
  obtain ⟨j, hj⟩ := h_ex
  refine ⟨j, hj, fun j' hj' ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hle : j'.succ ≤ j.castSucc := Fin.mk_le_mk.mpr hlt
    have hc1 : p.c j.castSucc ≤ p.c j'.succ := p.strictAnti_c.antitone hle
    linarith [hj.2, hj'.1]
  · have hle : j.succ ≤ j'.castSucc := Fin.mk_le_mk.mpr hlt
    have hc1 : p.c j'.castSucc ≤ p.c j.succ := p.strictAnti_c.antitone hle
    linarith [hj'.2, hj.1]

/-- Insert an intermediate concentration `c_tilde` strictly between `p.c k.succ` and
`p.c k.castSucc`. -/
noncomputable def insertPoint (p : SlugPartition c_min c_max n) (k : Fin n) (c_tilde : ℝ)
    (h_lo : p.c k.succ < c_tilde) (h_hi : c_tilde < p.c k.castSucc) :
    SlugPartition c_min c_max (n + 1) where
  c i :=
    if i.val < k.val + 1 then
      p.c ⟨min i.val n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩
    else if i.val = k.val + 1 then c_tilde
    else
      p.c ⟨i.val - 1, Nat.lt_succ_of_le (Nat.pred_le_iff.mpr (Nat.le_of_lt_succ i.isLt))⟩
  c_zero := by
    rw [ite_eq_left (by simp)]
    convert p.c_zero using 2
    ext
    simp
  c_last := by
    rw [ite_eq_right (by simp [Fin.val_last]),
      ite_eq_right (by simp [Fin.val_last]; omega)]
    convert p.c_last using 2
    ext
    simp [Fin.val_last]
  strictAnti_c := by
    intro i j hij
    have hij' : i.val < j.val := hij
    dsimp only
    by_cases hi1 : i.val < k.val + 1 <;> by_cases hj1 : j.val < k.val + 1
    · rw [ite_eq_left hi1, ite_eq_left hj1]
      exact p.strictAnti_c (Fin.mk_lt_mk.mpr (by omega))
    · rw [ite_eq_left hi1, ite_eq_right hj1]
      split_ifs with hj2
      · have hle :
            (⟨min i.val n, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩ : Fin (n + 1)) ≤
              k.castSucc := Fin.mk_le_mk.mpr (by omega)
        exact lt_of_lt_of_le h_hi (p.strictAnti_c.antitone hle)
      · exact p.strictAnti_c (Fin.mk_lt_mk.mpr (by omega))
    · omega
    · rw [ite_eq_right hi1, ite_eq_right hj1]
      split_ifs with hi2 hj2
      all_goals try omega
      · have hle : k.succ ≤
            (⟨j.val - 1,
              Nat.lt_succ_of_le (Nat.pred_le_iff.mpr (Nat.le_of_lt_succ j.isLt))⟩ :
                Fin (n + 1)) :=
          Fin.mk_le_mk.mpr (by omega)
        exact lt_of_le_of_lt (p.strictAnti_c.antitone hle) h_lo
      · exact p.strictAnti_c (Fin.mk_lt_mk.mpr (by omega))

@[simp]
theorem insertPoint_c_lt (p : SlugPartition c_min c_max n) (k : Fin n) (c_tilde : ℝ)
    (h_lo : p.c k.succ < c_tilde) (h_hi : c_tilde < p.c k.castSucc)
    {i : Fin (n + 2)} (hi : i.val < k.val + 1) :
    (p.insertPoint k c_tilde h_lo h_hi).c i =
      p.c ⟨i.val, Nat.lt_trans hi (Nat.succ_lt_succ k.isLt)⟩ := by
  change (if i.val < k.val + 1 then _ else _) = _
  rw [ite_eq_left hi]
  congr 1
  ext
  simp [min_eq_left (by omega : i.val ≤ n)]

@[simp]
theorem insertPoint_c_eq (p : SlugPartition c_min c_max n) (k : Fin n) (c_tilde : ℝ)
    (h_lo : p.c k.succ < c_tilde) (h_hi : c_tilde < p.c k.castSucc)
    {i : Fin (n + 2)} (hi : i.val = k.val + 1) :
    (p.insertPoint k c_tilde h_lo h_hi).c i = c_tilde := by
  change (if i.val < k.val + 1 then _ else if i.val = k.val + 1 then c_tilde else _) = c_tilde
  rw [ite_eq_right (by omega), ite_eq_left hi]

@[simp]
theorem insertPoint_c_gt (p : SlugPartition c_min c_max n) (k : Fin n) (c_tilde : ℝ)
    (h_lo : p.c k.succ < c_tilde) (h_hi : c_tilde < p.c k.castSucc)
    {i : Fin (n + 2)} (hi : k.val + 1 < i.val) :
    (p.insertPoint k c_tilde h_lo h_hi).c i = p.c ⟨i.val - 1, by omega⟩ := by
  change (if i.val < k.val + 1 then _ else if i.val = k.val + 1 then c_tilde else _) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end SlugPartition

/-! ### 3. Injection configurations, profiles, and polymer volume -/

/-- A timed injection configuration $(\mathbf{c}, \mathbf{t})$ on $[c_{\min}, c_{\max}]$ with
$n + 1$ concentration slugs, nonnegative injection durations $t_k \ge 0$, $t_0 > 0$, and total
injection duration $\sum_{k=0}^n t_k = 1$. -/
@[ext]
structure SlugConfig (c_min c_max : ℝ) (n : ℕ) where
  /-- Strictly decreasing concentration levels $c_{\max} = c_0 > \dots > c_n = c_{\min}$. -/
  partition : SlugPartition c_min c_max n
  /-- Injection duration vector $(t_0, \dots, t_n)$. -/
  t : Fin (n + 1) → ℝ
  /-- Nonnegativity of each injection duration. -/
  t_nonneg : ∀ k, 0 ≤ t k
  /-- Strict positivity of the initial slug duration $t_0 > 0$. -/
  t_zero_pos : 0 < t 0
  /-- Total normalized injection time $\sum_k t_k = 1$. -/
  sum_t_eq_one : ∑ k, t k = 1

namespace SlugConfig

variable {c_min c_max : ℝ} {n : ℕ}

/-- Cumulative switching time $T_j = \sum_{i < j} t_i$ for $0 \le j \le n + 1$. -/
def cumulTime (cfg : SlugConfig c_min c_max n) (j : ℕ) : ℝ :=
  TauCeti.prefixSum j cfg.t

/-- Definitional unfolding of `cumulTime`. -/
theorem cumulTime_def (cfg : SlugConfig c_min c_max n) (j : ℕ) :
    cfg.cumulTime j = TauCeti.prefixSum j cfg.t := rfl

@[simp, grind =]
theorem cumulTime_zero (cfg : SlugConfig c_min c_max n) : cfg.cumulTime 0 = 0 :=
  TauCeti.prefixSum_zero cfg.t

/-- Recurrence step `cfg.cumulTime (j.val + 1) = cfg.cumulTime j.val + cfg.t j`. -/
theorem cumulTime_succ (cfg : SlugConfig c_min c_max n) (j : Fin (n + 1)) :
    cfg.cumulTime (j.val + 1) = cfg.cumulTime j.val + cfg.t j :=
  TauCeti.prefixSum_succ j.isLt cfg.t

@[simp, grind =]
theorem cumulTime_one (cfg : SlugConfig c_min c_max n) : cfg.cumulTime 1 = cfg.t 0 := by
  simpa using cfg.cumulTime_succ 0

@[simp]
theorem cumulTime_last (cfg : SlugConfig c_min c_max n) :
    cfg.cumulTime (n + 1) = 1 :=
  (TauCeti.prefixSum_of_le le_rfl cfg.t).trans cfg.sum_t_eq_one

/-- Monotonicity of cumulative switching times `cfg.cumulTime`. -/
theorem cumulTime_mono (cfg : SlugConfig c_min c_max n) : Monotone cfg.cumulTime :=
  TauCeti.monotone_prefixSum cfg.t_nonneg

/-- Nonnegativity of cumulative switching times `cfg.cumulTime j`. -/
theorem cumulTime_nonneg (cfg : SlugConfig c_min c_max n) (j : ℕ) : 0 ≤ cfg.cumulTime j := by
  simpa using cfg.cumulTime_mono (Nat.zero_le j)

/-- Upper bound `cfg.cumulTime j ≤ 1` for cumulative switching times. -/
theorem cumulTime_le_one (cfg : SlugConfig c_min c_max n) (j : ℕ) : cfg.cumulTime j ≤ 1 := by
  rw [cumulTime_def, ← TauCeti.prefixSum_min, ← cfg.cumulTime_last, cumulTime_def]
  exact TauCeti.monotone_prefixSum cfg.t_nonneg (Nat.min_le_right j (n + 1))

/-- Strict positivity of cumulative switching times `cfg.cumulTime j` for `1 ≤ j`. -/
theorem cumulTime_pos (cfg : SlugConfig c_min c_max n) {j : ℕ} (hj : 1 ≤ j) :
    0 < cfg.cumulTime j :=
  lt_of_lt_of_le (by simpa using cfg.t_zero_pos) (cfg.cumulTime_mono hj)

/-- Piecewise-constant boundary concentration $\mathcal{C}(t)$ injected at the well over
$t \in [0, 1]$. -/
noncomputable def boundaryInjection (cfg : SlugConfig c_min c_max n) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1),
    if cfg.cumulTime k.val ≤ t ∧ t < cfg.cumulTime (k.val + 1) then cfg.partition.c k else 0

/-- Definitional unfolding of `boundaryInjection`. -/
theorem boundaryInjection_def (cfg : SlugConfig c_min c_max n) (t : ℝ) :
    cfg.boundaryInjection t =
      ∑ k : Fin (n + 1),
        if cfg.cumulTime k.val ≤ t ∧ t < cfg.cumulTime (k.val + 1) then cfg.partition.c k
        else 0 := rfl

/-- Inverse injection profile $\mathcal{T}(c)$, taking the switching time $T_{j+1}$ on each
half-open concentration interval $[c_{j+1}, c_j)$ (and $T_1$ at $c_{\max}$) and `0` outside
$[c_{\min}, c_{\max}]$. -/
noncomputable def injectionProfile (cfg : SlugConfig c_min c_max n) (c : ℝ) : ℝ :=
  (∑ j : Fin n,
    if cfg.partition.c j.succ ≤ c ∧ c < cfg.partition.c j.castSucc then
      cfg.cumulTime (j.val + 1)
    else 0) +
  if 0 < n ∧ c = c_max then cfg.cumulTime 1 else 0

/-- Definitional unfolding of `injectionProfile`. -/
theorem injectionProfile_def (cfg : SlugConfig c_min c_max n) (c : ℝ) :
    cfg.injectionProfile c =
      (∑ j : Fin n,
        if cfg.partition.c j.succ ≤ c ∧ c < cfg.partition.c j.castSucc then
          cfg.cumulTime (j.val + 1)
        else 0) +
      if 0 < n ∧ c = c_max then cfg.cumulTime 1 else 0 := rfl

/-- Evaluation of `injectionProfile` on the half-open interval $[c_{j+1}, c_j)$. -/
theorem injectionProfile_eq_of_mem_Ico (cfg : SlugConfig c_min c_max n) {c : ℝ} {j : Fin n}
    (hc_lo : cfg.partition.c j.succ ≤ c) (hc_hi : c < cfg.partition.c j.castSucc) :
    cfg.injectionProfile c = cfg.cumulTime (j.val + 1) := by
  have hc_lt_max : c < c_max := by
    have hle : cfg.partition.c j.castSucc ≤ c_max := (cfg.partition.c_mem_Icc j.castSucc).2
    linarith
  rw [injectionProfile_def, ite_eq_right (fun h ↦ hc_lt_max.ne h.2), add_zero]
  rw [Finset.sum_eq_single j]
  · simp [hc_lo, hc_hi]
  · intro i _ hi
    have hj_uniq := cfg.partition.existsUnique_mem_Ico
      (le_trans (cfg.partition.c_mem_Icc j.succ).1 hc_lo) hc_lt_max
    have hfalse : ¬ (cfg.partition.c i.succ ≤ c ∧ c < cfg.partition.c i.castSucc) :=
      fun hm ↦ hi (hj_uniq.unique hm ⟨hc_lo, hc_hi⟩)
    simp [hfalse]
  · simp

/-- Evaluation of `injectionProfile` at $c = c_{\max}$ when $1 \le n$. -/
theorem injectionProfile_c_max (cfg : SlugConfig c_min c_max n) (hn : 1 ≤ n) :
    cfg.injectionProfile c_max = cfg.cumulTime 1 := by
  rw [injectionProfile_def, ite_eq_left ⟨hn, rfl⟩]
  have hzero : (∑ j : Fin n,
      if cfg.partition.c j.succ ≤ c_max ∧ c_max < cfg.partition.c j.castSucc then
        cfg.cumulTime (j.val + 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hle : cfg.partition.c j.castSucc ≤ c_max := (cfg.partition.c_mem_Icc j.castSucc).2
    simp [not_lt_of_ge hle]
  rw [hzero, zero_add]

/-- Nonnegativity of `cfg.injectionProfile c`. -/
theorem injectionProfile_nonneg (cfg : SlugConfig c_min c_max n) (c : ℝ) :
    0 ≤ cfg.injectionProfile c := by
  rw [injectionProfile_def]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) ?_
  · split_ifs <;> [exact cfg.cumulTime_nonneg _; exact le_rfl]
  · split_ifs <;> [exact cfg.cumulTime_nonneg _; exact le_rfl]

/-- Upper bound `cfg.injectionProfile c ≤ 1`. -/
theorem injectionProfile_le_one (cfg : SlugConfig c_min c_max n) (c : ℝ) :
    cfg.injectionProfile c ≤ 1 := by
  rcases lt_or_ge c c_min with hc_lo | hc_min
  · rw [injectionProfile_def]
    have h0 : (∑ j : Fin n,
        if cfg.partition.c j.succ ≤ c ∧ c < cfg.partition.c j.castSucc then
          cfg.cumulTime (j.val + 1) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦
        not_le_of_gt (lt_of_lt_of_le hc_lo (cfg.partition.c_mem_Icc j.succ).1) h.1
    have hlt_max : c < c_max := by
      rcases eq_or_ne n 0 with rfl | hn0
      · have heq : c_min = c_max := by
          have : (Fin.last 0 : Fin 1) = 0 := rfl
          rw [← cfg.partition.c_last, this, cfg.partition.c_zero]
        linarith
      · exact lt_trans hc_lo (cfg.partition.c_min_lt_c_max (Nat.pos_of_ne_zero hn0))
    rw [h0, ite_eq_right (fun h ↦ hlt_max.ne h.2), add_zero]
    exact zero_le_one
  · rcases lt_trichotomy c c_max with hc_lt | rfl | hc_gt
    · obtain ⟨j, hj, _⟩ := cfg.partition.existsUnique_mem_Ico hc_min hc_lt
      rw [cfg.injectionProfile_eq_of_mem_Ico hj.1 hj.2]
      exact cfg.cumulTime_le_one _
    · by_cases hn : 0 < n
      · rw [cfg.injectionProfile_c_max hn]
        exact cfg.cumulTime_le_one _
      · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst hn0
        simp [injectionProfile_def]
    · rw [injectionProfile_def]
      have h0 : (∑ j : Fin n,
          if cfg.partition.c j.succ ≤ c ∧ c < cfg.partition.c j.castSucc then
            cfg.cumulTime (j.val + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦
          not_lt_of_ge (le_trans (cfg.partition.c_mem_Icc j.castSucc).2 hc_gt.le) h.2
      rw [h0, ite_eq_right (fun h ↦ hc_gt.ne' h.2), add_zero]
      exact zero_le_one

/-- Exact interval integral of the step function `injectionProfile` over $[c_{\min}, c_{\max}]$. -/
theorem intervalIntegral_injectionProfile (cfg : SlugConfig c_min c_max n) (hn : 1 ≤ n) :
    ∫ c in c_min..c_max, cfg.injectionProfile c =
      ∑ j : Fin n, (cfg.partition.c j.castSucc - cfg.partition.c j.succ) *
        cfg.cumulTime (j.val + 1) := by
  let g : ℝ → ℝ := fun c ↦ ∑ j : Fin n,
    Set.indicator (Set.Ico (cfg.partition.c j.succ) (cfg.partition.c j.castSucc))
      (fun _ ↦ cfg.cumulTime (j.val + 1)) c
  have hle : c_min ≤ c_max := (cfg.partition.c_min_lt_c_max hn).le
  have hint_eq :
      ∫ c in c_min..c_max, cfg.injectionProfile c = ∫ c in c_min..c_max, g c := by
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun c hc ↦ ?_
    rw [injectionProfile_def, ite_eq_right (fun h ↦ hc.2.ne h.2), add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Set.indicator, Set.mem_Ico]
  have hint_sum :
      ∫ c in c_min..c_max, g c =
        ∑ j : Fin n, ∫ c in c_min..c_max,
          Set.indicator (Set.Ico (cfg.partition.c j.succ) (cfg.partition.c j.castSucc))
            (fun _ ↦ cfg.cumulTime (j.val + 1)) c :=
    intervalIntegral.integral_finsetSum fun j _ ↦
      intervalIntegrable_iff.mpr
        ((intervalIntegrable_const (c := cfg.cumulTime (j.val + 1))
          (a := c_min) (b := c_max) (μ := MeasureTheory.volume)).def'.indicator
            measurableSet_Ico)
  rw [hint_eq, hint_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hab : cfg.partition.c j.succ ≤ cfg.partition.c j.castSucc :=
    cfg.partition.c_succ_le_castSucc j
  have hsub : Set.Ico (cfg.partition.c j.succ) (cfg.partition.c j.castSucc) ⊆
      Set.Icc c_min c_max := fun c hc ↦
    ⟨le_trans (cfg.partition.c_mem_Icc j.succ).1 hc.1,
      le_trans hc.2.le (cfg.partition.c_mem_Icc j.castSucc).2⟩
  rw [intervalIntegral.integral_of_le hle,
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc,
    MeasureTheory.setIntegral_indicator measurableSet_Ico,
    Set.inter_eq_right.mpr hsub,
    MeasureTheory.setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico_of_le hab, mul_comm]

/-- Total amount of injected polymer $V(\mathbf{c}, \mathbf{t}) = \sum_{k=0}^n c_k t_k$. -/
def polymerVolume (cfg : SlugConfig c_min c_max n) : ℝ :=
  ∑ k : Fin (n + 1), cfg.partition.c k * cfg.t k

/-- Definitional unfolding of `polymerVolume`. -/
theorem polymerVolume_def (cfg : SlugConfig c_min c_max n) :
    cfg.polymerVolume = ∑ k : Fin (n + 1), cfg.partition.c k * cfg.t k := rfl

/-- Summation-by-parts identity for total injected polymer:
$V(\mathbf{c}, \mathbf{t}) = \sum_{j=0}^{n-1} (c_j - c_{j+1}) T_{j+1} + c_{\min}$. -/
theorem polymerVolume_eq_sum_sub_mul (cfg : SlugConfig c_min c_max n) :
    cfg.polymerVolume =
      (∑ j : Fin n, (cfg.partition.c j.castSucc - cfg.partition.c j.succ) *
        cfg.cumulTime (j.val + 1)) + c_min := by
  have h := TauCeti.sum_univ_by_parts cfg.partition.c cfg.t
  simp only [smul_eq_mul, cfg.partition.c_last, cfg.sum_t_eq_one, mul_one] at h
  rw [polymerVolume_def, h, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cfg.cumulTime_def]
  ring

/-- Total polymer volume equals the integral of the injection profile plus $c_{\min}$. -/
theorem polymerVolume_eq_integral_add (cfg : SlugConfig c_min c_max n) (hn : 1 ≤ n) :
    cfg.polymerVolume = (∫ c in c_min..c_max, cfg.injectionProfile c) + c_min := by
  rw [cfg.polymerVolume_eq_sum_sub_mul, cfg.intervalIntegral_injectionProfile hn]

/-- When $c_{\min} = 0$, $V(\mathbf{c}, \mathbf{t}) = \int_0^{c_{\max}} \mathcal{T}(c)\,dc$. -/
theorem polymerVolume_eq_integral_of_zero {c_max : ℝ} (cfg : SlugConfig 0 c_max n) (hn : 1 ≤ n) :
    cfg.polymerVolume = ∫ c in (0 : ℝ)..c_max, cfg.injectionProfile c := by
  rw [cfg.polymerVolume_eq_integral_add hn, add_zero]

/-- Lower bound `c_min ≤ cfg.polymerVolume`. -/
theorem c_min_le_polymerVolume (cfg : SlugConfig c_min c_max n) :
    c_min ≤ cfg.polymerVolume := by
  calc
    c_min = ∑ k : Fin (n + 1), c_min * cfg.t k := by
      rw [← Finset.mul_sum, cfg.sum_t_eq_one, mul_one]
    _ ≤ ∑ k : Fin (n + 1), cfg.partition.c k * cfg.t k :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_right (cfg.partition.c_mem_Icc k).1 (cfg.t_nonneg k)

/-- Upper bound `cfg.polymerVolume ≤ c_max`. -/
theorem polymerVolume_le_c_max (cfg : SlugConfig c_min c_max n) :
    cfg.polymerVolume ≤ c_max := by
  calc
    ∑ k : Fin (n + 1), cfg.partition.c k * cfg.t k
      ≤ ∑ k : Fin (n + 1), c_max * cfg.t k :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (cfg.partition.c_mem_Icc k).2 (cfg.t_nonneg k)
    _ = c_max := by rw [← Finset.mul_sum, cfg.sum_t_eq_one, mul_one]

end SlugConfig

/-! ### 4. No-breakthrough conditions, optimal configurations, and Remark `rmk1` -/

section Breakthrough

variable {c_min c_max : ℝ} {n : ℕ}

/-- Previous mixing-zone trailing velocity $v_j^b$ with $v_0^b = 1$ (`02-ProblemStatement.tex`,
line 43). -/
noncomputable def prevBackVel (vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n)
    (j : Fin n) : ℝ :=
  if j.val = 0 then 1
  else vb (p.c ⟨j.val - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)⟩)
    (p.c j.castSucc)

/-- Definitional unfolding of `prevBackVel`. -/
theorem prevBackVel_def (vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n) (j : Fin n) :
    prevBackVel vb p j =
      if j.val = 0 then 1
      else vb (p.c ⟨j.val - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)⟩)
        (p.c j.castSucc) := rfl

@[simp, grind =]
theorem prevBackVel_zero (vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n) (hn : 0 < n) :
    prevBackVel vb p ⟨0, hn⟩ = 1 := by
  simp [prevBackVel]

@[simp, grind =]
theorem prevBackVel_succ (vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n) (j : ℕ)
    (hj : j + 1 < n) :
    prevBackVel vb p ⟨j + 1, hj⟩ =
      vb (p.c ⟨j, Nat.lt_succ_of_lt (Nat.lt_trans (Nat.lt_succ_self j) hj)⟩)
        (p.c ⟨j + 1, Nat.lt_succ_of_lt hj⟩) := by
  simp [prevBackVel]

/-- Strict positivity of `prevBackVel vb p j` when trailing velocities are strictly positive. -/
theorem prevBackVel_pos {vb : ℝ → ℝ → ℝ} (p : SlugPartition c_min c_max n) (j : Fin n)
    (hvb : ∀ i : Fin n, 0 < vb (p.c i.castSucc) (p.c i.succ)) :
    0 < prevBackVel vb p j := by
  rw [prevBackVel_def]
  split_ifs with hj
  · exact zero_lt_one
  · let i : Fin n := ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩
    have h1 := hvb i
    have hi1 : i.castSucc = ⟨j.val - 1,
        Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)⟩ := rfl
    have hi2 : i.succ = j.castSucc := by
      ext
      simp [i, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
    rwa [← hi1, ← hi2]

/-- No-breakthrough inequalities:
$v_j^b (1 - T_j) \ge v_{j+1}^f (1 - T_{j+1})$ for all $j \in \{0, \dots, n - 1\}$ with
$v_0^b = 1$ and $T_0 = 0$. -/
def NoBreakthrough (vf vb : ℝ → ℝ → ℝ) (cfg : SlugConfig c_min c_max n) : Prop :=
  ∀ j : Fin n,
    prevBackVel vb cfg.partition j * (1 - cfg.cumulTime j.val) ≥
      vf (cfg.partition.c j.castSucc) (cfg.partition.c j.succ) *
        (1 - cfg.cumulTime (j.val + 1))

/-- Definitional unfolding of `NoBreakthrough`. -/
theorem noBreakthrough_def (vf vb : ℝ → ℝ → ℝ) (cfg : SlugConfig c_min c_max n) :
    NoBreakthrough vf vb cfg ↔
      ∀ j : Fin n,
        prevBackVel vb cfg.partition j * (1 - cfg.cumulTime j.val) ≥
          vf (cfg.partition.c j.castSucc) (cfg.partition.c j.succ) *
            (1 - cfg.cumulTime (j.val + 1)) := Iff.rfl

/-- An $n$-configuration is optimal if it satisfies `NoBreakthrough` and minimizes `polymerVolume`
among all $n$-configurations satisfying `NoBreakthrough`. -/
def IsOptimalConfig (vf vb : ℝ → ℝ → ℝ) (cfg : SlugConfig c_min c_max n) : Prop :=
  NoBreakthrough vf vb cfg ∧
    ∀ cfg' : SlugConfig c_min c_max n, NoBreakthrough vf vb cfg' →
      cfg.polymerVolume ≤ cfg'.polymerVolume

/-- Definitional unfolding of `IsOptimalConfig`. -/
theorem isOptimalConfig_def (vf vb : ℝ → ℝ → ℝ) (cfg : SlugConfig c_min c_max n) :
    IsOptimalConfig vf vb cfg ↔
      (NoBreakthrough vf vb cfg ∧
        ∀ cfg' : SlugConfig c_min c_max n, NoBreakthrough vf vb cfg' →
          cfg.polymerVolume ≤ cfg'.polymerVolume) := Iff.rfl

/-- Explicit switching times $T_j = 1 - \prod_{k=0}^{j-1} \frac{v_k^b}{v_{k+1}^f}$ solving the
boundary-equality system. -/
noncomputable def equalityCumulTime (vf vb : ℝ → ℝ → ℝ)
    (p : SlugPartition c_min c_max n) (j : ℕ) : ℝ :=
  1 - ∏ k : Fin n,
    if k.val < j then prevBackVel vb p k / vf (p.c k.castSucc) (p.c k.succ) else 1

/-- Definitional unfolding of `equalityCumulTime`. -/
theorem equalityCumulTime_def (vf vb : ℝ → ℝ → ℝ)
    (p : SlugPartition c_min c_max n) (j : ℕ) :
    equalityCumulTime vf vb p j =
      1 - ∏ k : Fin n,
        if k.val < j then prevBackVel vb p k / vf (p.c k.castSucc) (p.c k.succ) else 1 := rfl

@[simp, grind =]
theorem equalityCumulTime_zero (vf vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n) :
    equalityCumulTime vf vb p 0 = 0 := by
  simp [equalityCumulTime]

/-- Multiplicative recurrence for `1 - equalityCumulTime vf vb p (j.val + 1)`. -/
theorem equalityCumulTime_succ (vf vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n)
    (j : Fin n) :
    1 - equalityCumulTime vf vb p (j.val + 1) =
      (prevBackVel vb p j / vf (p.c j.castSucc) (p.c j.succ)) *
        (1 - equalityCumulTime vf vb p j.val) := by
  simp only [equalityCumulTime, sub_sub_cancel]
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j),
    ite_eq_left (Nat.lt_succ_self j.val),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j),
    ite_eq_right (lt_irrefl j.val), one_mul]
  congr 1
  refine Finset.prod_congr rfl fun k hk ↦ ?_
  have hne : k.val ≠ j.val :=
    fun h ↦ (Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr (Fin.ext h))
  have hiff : k.val < j.val + 1 ↔ k.val < j.val := by omega
  simp [hiff]

/-- Equality-case polymer volume $V(\mathbf{c}, \mathbf{t}(\mathbf{c}))$ determined solely by the
concentration partition `p`. -/
noncomputable def boundaryVolume (vf vb : ℝ → ℝ → ℝ)
    (p : SlugPartition c_min c_max n) : ℝ :=
  (∑ j : Fin n,
    (p.c j.castSucc - p.c j.succ) * equalityCumulTime vf vb p (j.val + 1)) + c_min

/-- Definitional unfolding of `boundaryVolume`. -/
theorem boundaryVolume_def (vf vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n) :
    boundaryVolume vf vb p =
      (∑ j : Fin n,
        (p.c j.castSucc - p.c j.succ) * equalityCumulTime vf vb p (j.val + 1)) + c_min := rfl

/-- Any configuration satisfying the no-breakthrough inequalities has cumulative times bounded below
by `equalityCumulTime`. -/
theorem equalityCumulTime_le_cumulTime {vf vb : ℝ → ℝ → ℝ}
    (cfg : SlugConfig c_min c_max n) (hnb : NoBreakthrough vf vb cfg)
    (hvf : ∀ j : Fin n, 0 < vf (cfg.partition.c j.castSucc) (cfg.partition.c j.succ))
    (hvb : ∀ j : Fin n, 0 < vb (cfg.partition.c j.castSucc) (cfg.partition.c j.succ)) :
    ∀ j ≤ n, equalityCumulTime vf vb cfg.partition j ≤ cfg.cumulTime j := by
  intro j hj
  induction j with
  | zero => simp
  | succ k ih =>
    have hk : k < n := hj
    let kFin : Fin n := ⟨k, hk⟩
    have ihk : equalityCumulTime vf vb cfg.partition k ≤ cfg.cumulTime k := ih (Nat.le_of_lt hk)
    have hprev_nonneg : 0 ≤ prevBackVel vb cfg.partition kFin :=
      (prevBackVel_pos cfg.partition kFin hvb).le
    have hnbk := hnb kFin
    have hvf_pos := hvf kFin
    have h1 : 1 - cfg.cumulTime (k + 1) ≤
        (prevBackVel vb cfg.partition kFin /
          vf (cfg.partition.c kFin.castSucc) (cfg.partition.c kFin.succ)) *
            (1 - cfg.cumulTime k) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hvf_pos]
      nlinarith
    have h2 : (prevBackVel vb cfg.partition kFin /
          vf (cfg.partition.c kFin.castSucc) (cfg.partition.c kFin.succ)) *
            (1 - cfg.cumulTime k) ≤
        (prevBackVel vb cfg.partition kFin /
          vf (cfg.partition.c kFin.castSucc) (cfg.partition.c kFin.succ)) *
            (1 - equalityCumulTime vf vb cfg.partition k) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hprev_nonneg hvf_pos.le)
    have heq := equalityCumulTime_succ vf vb cfg.partition kFin
    linarith

/-- Total polymer volume of any no-breakthrough configuration is bounded below by the
boundary-equality volume `boundaryVolume`. -/
theorem boundaryVolume_le_polymerVolume {vf vb : ℝ → ℝ → ℝ}
    (cfg : SlugConfig c_min c_max n) (hnb : NoBreakthrough vf vb cfg)
    (hvf : ∀ j : Fin n, 0 < vf (cfg.partition.c j.castSucc) (cfg.partition.c j.succ))
    (hvb : ∀ j : Fin n, 0 < vb (cfg.partition.c j.castSucc) (cfg.partition.c j.succ)) :
    boundaryVolume vf vb cfg.partition ≤ cfg.polymerVolume := by
  rw [boundaryVolume_def, cfg.polymerVolume_eq_sum_sub_mul]
  exact add_le_add (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left
      (equalityCumulTime_le_cumulTime cfg hnb hvf hvb (j.val + 1) j.isLt)
      (cfg.partition.sub_succ_pos j).le) le_rfl

/-- Injection duration tuple `t` realizing the equality cumulative times `equalityCumulTime`. -/
noncomputable def equalityTimes (vf vb : ℝ → ℝ → ℝ)
    (p : SlugPartition c_min c_max n) (k : Fin (n + 1)) : ℝ :=
  if k.val < n then
    equalityCumulTime vf vb p (k.val + 1) - equalityCumulTime vf vb p k.val
  else
    1 - equalityCumulTime vf vb p n

/-- Partial sums of `equalityTimes` reproduce `equalityCumulTime` up to index `n`. -/
theorem prefixSum_equalityTimes (vf vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n)
    {m : ℕ} (hm : m ≤ n) :
    TauCeti.prefixSum m (equalityTimes vf vb p) = equalityCumulTime vf vb p m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.prefixSum_succ (Nat.lt_succ_of_lt hm), ih (Nat.le_of_lt hm),
      equalityTimes, Fin.val_mk, ite_eq_left (Nat.lt_of_succ_le hm)]
    ring

/-- Construct an equality `SlugConfig` from a partition `p` once admissibility of
`equalityCumulTime` is verified. -/
noncomputable def mkEqualityConfig (vf vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n)
    (hn : 1 ≤ n)
    (hpos1 : 0 < equalityCumulTime vf vb p 1)
    (hmono : ∀ j : Fin n, equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1))
    (hle_n : equalityCumulTime vf vb p n ≤ 1) :
    SlugConfig c_min c_max n where
  partition := p
  t := equalityTimes vf vb p
  t_nonneg k := by
    simp only [equalityTimes]
    split_ifs with hk
    · exact sub_nonneg.mpr (hmono ⟨k.val, hk⟩)
    · exact sub_nonneg.mpr hle_n
  t_zero_pos := by
    have h0 : 0 < n := hn
    simpa [equalityTimes, h0] using hpos1
  sum_t_eq_one := by
    rw [Fin.sum_univ_castSucc]
    have hinit :
        ∑ i : Fin n, equalityTimes vf vb p i.castSucc =
          TauCeti.prefixSum n (equalityTimes vf vb p) :=
      (TauCeti.prefixSum_eq_sum_castLE (Nat.le_succ n) (equalityTimes vf vb p)).symm
    rw [hinit, prefixSum_equalityTimes vf vb p le_rfl]
    simp [equalityTimes, Fin.val_last]

@[simp]
theorem partition_mkEqualityConfig (vf vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n)
    (hn : 1 ≤ n) (hpos1 : 0 < equalityCumulTime vf vb p 1)
    (hmono : ∀ j : Fin n, equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1))
    (hle_n : equalityCumulTime vf vb p n ≤ 1) :
    (mkEqualityConfig vf vb p hn hpos1 hmono hle_n).partition = p := rfl

@[simp]
theorem cumulTime_mkEqualityConfig (vf vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n)
    (hn : 1 ≤ n)
    (hpos1 : 0 < equalityCumulTime vf vb p 1)
    (hmono : ∀ j : Fin n, equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1))
    (hle_n : equalityCumulTime vf vb p n ≤ 1)
    {j : ℕ} (hj : j ≤ n) :
    (mkEqualityConfig vf vb p hn hpos1 hmono hle_n).cumulTime j =
      equalityCumulTime vf vb p j := by
  rw [SlugConfig.cumulTime_def]
  exact prefixSum_equalityTimes vf vb p hj

/-- Any admissible equality configuration constructed via `mkEqualityConfig` satisfies
`NoBreakthrough` whenever the leading velocities on partition intervals are nonzero. -/
theorem mkEqualityConfig_noBreakthrough (vf vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n)
    (hn : 1 ≤ n)
    (hpos1 : 0 < equalityCumulTime vf vb p 1)
    (hmono : ∀ j : Fin n, equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1))
    (hle_n : equalityCumulTime vf vb p n ≤ 1)
    (hvf : ∀ j : Fin n, vf (p.c j.castSucc) (p.c j.succ) ≠ 0) :
    NoBreakthrough vf vb (mkEqualityConfig vf vb p hn hpos1 hmono hle_n) := by
  intro j
  rw [partition_mkEqualityConfig,
    cumulTime_mkEqualityConfig vf vb p hn hpos1 hmono hle_n (Nat.le_of_lt j.isLt),
    cumulTime_mkEqualityConfig vf vb p hn hpos1 hmono hle_n j.isLt,
    equalityCumulTime_succ vf vb p j]
  have hne : vf (p.c j.castSucc) (p.c j.succ) ≠ 0 := hvf j
  have heq : vf (p.c j.castSucc) (p.c j.succ) *
      ((prevBackVel vb p j / vf (p.c j.castSucc) (p.c j.succ)) *
        (1 - equalityCumulTime vf vb p j.val)) =
      prevBackVel vb p j * (1 - equalityCumulTime vf vb p j.val) := by
    field_simp
  exact le_of_eq heq

@[simp]
theorem mkEqualityConfig_polymerVolume (vf vb : ℝ → ℝ → ℝ) (p : SlugPartition c_min c_max n)
    (hn : 1 ≤ n)
    (hpos1 : 0 < equalityCumulTime vf vb p 1)
    (hmono : ∀ j : Fin n, equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1))
    (hle_n : equalityCumulTime vf vb p n ≤ 1) :
    (mkEqualityConfig vf vb p hn hpos1 hmono hle_n).polymerVolume = boundaryVolume vf vb p := by
  rw [SlugConfig.polymerVolume_eq_sum_sub_mul, boundaryVolume_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partition_mkEqualityConfig,
    cumulTime_mkEqualityConfig vf vb p hn hpos1 hmono hle_n j.isLt]

/-- For an optimal $n$-configuration, the switching times and volume coincide with the boundary
equality solution `equalityCumulTime` and `boundaryVolume`. -/
theorem isBoundaryEquality_of_isOptimalConfig {vf vb : ℝ → ℝ → ℝ}
    (cfg : SlugConfig c_min c_max n) (hn : 1 ≤ n) (hopt : IsOptimalConfig vf vb cfg)
    (hvf : ∀ j : Fin n, 0 < vf (cfg.partition.c j.castSucc) (cfg.partition.c j.succ))
    (hvb : ∀ j : Fin n, 0 < vb (cfg.partition.c j.castSucc) (cfg.partition.c j.succ))
    (hpos1 : 0 < equalityCumulTime vf vb cfg.partition 1)
    (hmono : ∀ j : Fin n,
      equalityCumulTime vf vb cfg.partition j.val ≤
        equalityCumulTime vf vb cfg.partition (j.val + 1))
    (hle_n : equalityCumulTime vf vb cfg.partition n ≤ 1) :
    (∀ j : Fin n, cfg.cumulTime (j.val + 1) = equalityCumulTime vf vb cfg.partition (j.val + 1)) ∧
      cfg.polymerVolume = boundaryVolume vf vb cfg.partition := by
  let cfgEq := mkEqualityConfig vf vb cfg.partition hn hpos1 hmono hle_n
  have hnbEq : NoBreakthrough vf vb cfgEq :=
    mkEqualityConfig_noBreakthrough vf vb cfg.partition hn hpos1 hmono hle_n fun j ↦ (hvf j).ne'
  have hle : cfg.polymerVolume ≤ boundaryVolume vf vb cfg.partition := by
    simpa [cfgEq, mkEqualityConfig_polymerVolume] using hopt.2 cfgEq hnbEq
  have hge : boundaryVolume vf vb cfg.partition ≤ cfg.polymerVolume :=
    boundaryVolume_le_polymerVolume cfg hopt.1 hvf hvb
  have hvol : cfg.polymerVolume = boundaryVolume vf vb cfg.partition := le_antisymm hle hge
  refine ⟨fun j ↦ ?_, hvol⟩
  have hsum_zero :
      ∑ i : Fin n, (cfg.partition.c i.castSucc - cfg.partition.c i.succ) *
        (cfg.cumulTime (i.val + 1) - equalityCumulTime vf vb cfg.partition (i.val + 1)) = 0 := by
    have hdiff : cfg.polymerVolume - boundaryVolume vf vb cfg.partition = 0 := sub_eq_zero.mpr hvol
    rw [cfg.polymerVolume_eq_sum_sub_mul, boundaryVolume_def] at hdiff
    have hcalc :
        ∑ i : Fin n, (cfg.partition.c i.castSucc - cfg.partition.c i.succ) *
          (cfg.cumulTime (i.val + 1) - equalityCumulTime vf vb cfg.partition (i.val + 1)) =
        ((∑ i : Fin n, (cfg.partition.c i.castSucc - cfg.partition.c i.succ) *
          cfg.cumulTime (i.val + 1)) + c_min) -
        ((∑ i : Fin n, (cfg.partition.c i.castSucc - cfg.partition.c i.succ) *
          equalityCumulTime vf vb cfg.partition (i.val + 1)) + c_min) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    linarith
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ (cfg.partition.c i.castSucc - cfg.partition.c i.succ) *
        (cfg.cumulTime (i.val + 1) - equalityCumulTime vf vb cfg.partition (i.val + 1)) := by
    intro i _
    exact mul_nonneg (cfg.partition.sub_succ_pos i).le
      (sub_nonneg.mpr (equalityCumulTime_le_cumulTime cfg hopt.1 hvf hvb (i.val + 1) i.isLt))
  have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hj_zero with hc | ht
  · exact absurd hc (cfg.partition.sub_succ_pos j).ne'
  · exact sub_eq_zero.mp ht

end Breakthrough

/-! ### 5. Limiting optimal injection profile -/

/-- Limiting optimal injection profile $\mathcal{T}^\infty(c) = 1 - (m(c_{\max}) / m(c))^\beta$. -/
noncomputable def limitingProfile (m : ℝ → ℝ) (c_max β c : ℝ) : ℝ :=
  1 - (m c_max / m c) ^ β

/-- Definitional unfolding of `limitingProfile`. -/
theorem limitingProfile_def (m : ℝ → ℝ) (c_max β c : ℝ) :
    limitingProfile m c_max β c = 1 - (m c_max / m c) ^ β := rfl

/-- Viscosity form of `limitingProfile`:
$1 - (m(c_{\max}) / m(c))^\beta = 1 - (\mu(c) / \mu(c_{\max}))^\beta$ for $m = k / \mu$ with
$k \ne 0$ and $\mu \ne 0$. -/
theorem limitingProfile_eq_viscosity {k : ℝ} {μ : ℝ → ℝ} {c_max β c : ℝ}
    (hk : k ≠ 0) (hμc : μ c ≠ 0) (hμmax : μ c_max ≠ 0) :
    limitingProfile (mobility k μ) c_max β c = 1 - (μ c / μ c_max) ^ β := by
  simp only [limitingProfile, mobility]
  congr 2
  field_simp

end Papers.arxiv_2012_03114
