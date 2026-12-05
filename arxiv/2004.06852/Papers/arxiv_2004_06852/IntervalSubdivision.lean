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

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite Interval Subdivisions

Minimal pure-Mathlib finite interval subdivisions `IntervalSubdivision a b` supporting the
mesh-limit Riemann-sum local fractional integral in `Papers.arxiv_2004_06852.FractalCalculus`
for Zaroni Robles, José E. Sanabria, and Rainier V. Sánchez C., *On a Generalization of Strongly
$\eta$-Convex Functions via Fractal Sets* (`arXiv:2004.06852v1`).

## Main declarations

- `Papers.arxiv_2004_06852.IntervalSubdivision`: finite monotone subdivision `pts : Fin (n + 1) → ℝ`
  of `[a, b]` with `0 < n` cells, `pts 0 = a`, and `pts (Fin.last n) = b`.
- `Papers.arxiv_2004_06852.IntervalSubdivision.uniform`: uniform `n`-cell subdivision of `[a, b]`.
- `Papers.arxiv_2004_06852.IntervalSubdivision.mesh`: mesh `max_i (pts (i + 1) - pts i)` and
  convergence `tendsto_mesh_uniform` to `0`.
- `Papers.arxiv_2004_06852.IntervalSubdivision.cellIdx`: canonical closed-cell index selector for
  `t ∈ Set.Icc a b`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2004_06852

/-- A finite subdivision of the closed real interval `[a, b]`, consisting of `n ≥ 1` cells cut out
by a monotone node family `pts : Fin (n + 1) → ℝ` with `pts 0 = a` and `pts (Fin.last n) = b`. -/
@[ext]
structure IntervalSubdivision (a b : ℝ) where
  /-- Number of cells in the subdivision. -/
  n : ℕ
  /-- Every subdivision has at least one cell (`0 < n`). -/
  hn : 0 < n
  /-- Node family `t_0 ≤ t_1 ≤ … ≤ t_n` in `ℝ`. -/
  pts : Fin (n + 1) → ℝ
  /-- Monotonicity of the node family `pts`. -/
  monotone : Monotone pts
  /-- Left endpoint condition `pts 0 = a`. -/
  pts_zero : pts 0 = a
  /-- Right endpoint condition `pts (Fin.last n) = b`. -/
  pts_last : pts (Fin.last n) = b

namespace IntervalSubdivision

attribute [simp] pts_zero pts_last

variable {a b : ℝ}

/-- Existence of a finite subdivision of `[a, b]` implies `a ≤ b`. -/
theorem hab (P : IntervalSubdivision a b) : a ≤ b :=
  calc a = P.pts 0 := P.pts_zero.symm
    _ ≤ P.pts (Fin.last P.n) := P.monotone (Fin.zero_le _)
    _ = b := P.pts_last

/-- Every node `P.pts i` of a subdivision of `[a, b]` lies in `Set.Icc a b`. -/
theorem pts_mem_Icc (P : IntervalSubdivision a b) (i : Fin (P.n + 1)) : P.pts i ∈ Icc a b :=
  ⟨P.pts_zero.symm.trans_le (P.monotone (Fin.zero_le i)),
    (P.monotone (Fin.le_last i)).trans_eq P.pts_last⟩

/-- Consecutive nodes of `P` satisfy `P.pts i.castSucc ≤ P.pts i.succ`. -/
theorem pts_castSucc_le_succ (P : IntervalSubdivision a b) (i : Fin P.n) :
    P.pts i.castSucc ≤ P.pts i.succ :=
  P.monotone (Fin.castSucc_le_succ i)

/-- Every cell length `P.pts i.succ - P.pts i.castSucc` is nonnegative. -/
theorem sub_nonneg_pts (P : IntervalSubdivision a b) (i : Fin P.n) :
    0 ≤ P.pts i.succ - P.pts i.castSucc :=
  sub_nonneg.mpr (P.pts_castSucc_le_succ i)

/-- Every `t ∈ Set.Icc a b` belongs to at least one closed cell `[P.pts i.castSucc, P.pts i.succ]`
of `P`. -/
theorem exists_mem_Icc (P : IntervalSubdivision a b) {t : ℝ} (ht : t ∈ Icc a b) :
    ∃ i : Fin P.n, t ∈ Icc (P.pts i.castSucc) (P.pts i.succ) := by
  classical
  let S : Finset (Fin (P.n + 1)) := Finset.univ.filter fun j ↦ P.pts j ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.pts_zero.trans_le ht.1⟩⟩
  let j := S.max' hS
  have hj_le : P.pts j ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  by_cases hj_last : j = Fin.last P.n
  · have htb : t = b := le_antisymm ht.2 (P.pts_last.symm.trans_le (hj_last ▸ hj_le))
    let i : Fin P.n := ⟨P.n - 1, Nat.sub_lt P.hn Nat.one_pos⟩
    have hi_succ : i.succ = Fin.last P.n := Fin.ext (by
      change (P.n - 1) + 1 = P.n
      have := P.hn
      omega)
    refine ⟨i, ?_, ?_⟩
    · exact (P.pts_mem_Icc i.castSucc).2.trans_eq htb.symm
    · exact htb.trans_le ((congrArg P.pts hi_succ).trans P.pts_last).symm.le
  · have hj_lt : (j : ℕ) < P.n := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) fun h ↦
      hj_last (Fin.ext h)
    let i : Fin P.n := ⟨j, hj_lt⟩
    have hi_cs : i.castSucc = j := Fin.ext rfl
    refine ⟨i, hi_cs.symm ▸ hj_le, ?_⟩
    by_contra hnot
    have hle : P.pts i.succ ≤ t := le_of_not_ge hnot
    have hmem : i.succ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have hmax := S.le_max' i.succ hmem
    have hlt : j < i.succ := by
      rw [Fin.lt_def, Fin.val_succ]
      change (j : ℕ) < (j : ℕ) + 1
      exact Nat.lt_succ_self _
    exact lt_irrefl _ (hlt.trans_le hmax)

/-- The uniform `n`-cell subdivision of `[a, b]` (`a ≤ b`, `0 < n`) with nodes
`a + i * ((b - a) / n)`. -/
@[expose]
noncomputable def uniform (hab : a ≤ b) (n : ℕ) (hn : 0 < n) : IntervalSubdivision a b where
  n := n
  hn := hn
  pts i := a + (i : ℝ) * ((b - a) / (n : ℝ))
  monotone i j hij := by
    have hstep : 0 ≤ (b - a) / (n : ℝ) := div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hstep) a
  pts_zero := by simp
  pts_last := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [Fin.val_last, mul_div_cancel₀ _ hn0]

/-- Cell count of `IntervalSubdivision.uniform`. -/
@[simp]
theorem uniform_n (hab : a ≤ b) (n : ℕ) (hn : 0 < n) : (uniform hab n hn).n = n := rfl

/-- Evaluation of node `i` of `IntervalSubdivision.uniform`. -/
@[simp]
theorem uniform_pts (hab : a ≤ b) (n : ℕ) (hn : 0 < n) (i : Fin (n + 1)) :
    (uniform hab n hn).pts i = a + (i : ℝ) * ((b - a) / (n : ℝ)) := rfl

/-- The mesh `max_{0 ≤ i < P.n} (P.pts i.succ - P.pts i.castSucc)` of a finite subdivision `P`. -/
@[expose]
def mesh (P : IntervalSubdivision a b) : ℝ :=
  have : Nonempty (Fin P.n) := ⟨⟨0, P.hn⟩⟩
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc

/-- Explicit unfolding of `IntervalSubdivision.mesh`. -/
theorem mesh_def (P : IntervalSubdivision a b) :
    P.mesh =
      let _ : Nonempty (Fin P.n) := ⟨⟨0, P.hn⟩⟩
      Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin P.n ↦ P.pts i.succ - P.pts i.castSucc := rfl

/-- Every cell length `P.pts i.succ - P.pts i.castSucc` is bounded above by `P.mesh`. -/
theorem sub_le_mesh (P : IntervalSubdivision a b) (i : Fin P.n) :
    P.pts i.succ - P.pts i.castSucc ≤ P.mesh := by
  rw [mesh_def]
  exact Finset.le_sup' (fun j : Fin P.n ↦ P.pts j.succ - P.pts j.castSucc) (Finset.mem_univ i)

/-- Upper-bound characterization of `P.mesh ≤ c`. -/
theorem mesh_le_iff (P : IntervalSubdivision a b) {c : ℝ} :
    P.mesh ≤ c ↔ ∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc ≤ c := by
  rw [mesh_def]
  simp

/-- The mesh of any finite subdivision `P` is nonnegative. -/
theorem mesh_nonneg (P : IntervalSubdivision a b) : 0 ≤ P.mesh :=
  (P.sub_nonneg_pts ⟨0, P.hn⟩).trans (P.sub_le_mesh ⟨0, P.hn⟩)

/-- The mesh of `IntervalSubdivision.uniform hab n hn` equals `(b - a) / n`. -/
@[simp]
theorem mesh_uniform (hab : a ≤ b) (n : ℕ) (hn : 0 < n) :
    (uniform hab n hn).mesh = (b - a) / (n : ℝ) := by
  have hcell : ∀ i : Fin n,
      (uniform hab n hn).pts i.succ - (uniform hab n hn).pts i.castSucc = (b - a) / (n : ℝ) := by
    intro i
    simp only [uniform_pts, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  exact le_antisymm ((mesh_le_iff _).mpr fun i ↦ (hcell i).le)
    ((hcell ⟨0, hn⟩).symm.trans_le ((uniform hab n hn).sub_le_mesh ⟨0, hn⟩))

/-- The meshes of the uniform `(k + 1)`-cell subdivisions of `[a, b]` converge to `0` as `k → ∞`. -/
theorem tendsto_mesh_uniform (hab : a ≤ b) :
    Tendsto (fun k : ℕ ↦ (uniform hab (k + 1) (Nat.succ_pos k)).mesh) atTop (𝓝 0) := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa only [mesh_uniform, Nat.cast_add, Nat.cast_one, div_eq_mul_inv, mul_zero] using
    (tendsto_const_nhds (x := b - a)).mul hinv

/-- Canonical cell index `i : Fin P.n` selecting the least closed cell containing `t` when
`t ∈ Set.Icc a b` (and `⟨0, P.hn⟩` otherwise). -/
noncomputable def cellIdx (P : IntervalSubdivision a b) (t : ℝ) : Fin P.n := by
  classical
  let S := Finset.univ.filter fun i : Fin P.n ↦ P.pts i.castSucc ≤ t ∧ t ≤ P.pts i.succ
  exact if h : S.Nonempty then S.min' h else ⟨0, P.hn⟩

/-- When `t ∈ Set.Icc a b`, `t` lies in the cell indexed by `P.cellIdx t`. -/
theorem mem_Icc_cellIdx (P : IntervalSubdivision a b) {t : ℝ} (ht : t ∈ Icc a b) :
    t ∈ Icc (P.pts (P.cellIdx t).castSucc) (P.pts (P.cellIdx t).succ) := by
  classical
  obtain ⟨i, hi⟩ := P.exists_mem_Icc ht
  let S := Finset.univ.filter fun j : Fin P.n ↦ P.pts j.castSucc ≤ t ∧ t ≤ P.pts j.succ
  have hS : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hmem := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have heq : P.cellIdx t = S.min' hS := by simp only [cellIdx, S, hS, ↓reduceDIte]
  rwa [heq]

end IntervalSubdivision

end Papers.arxiv_2004_06852
