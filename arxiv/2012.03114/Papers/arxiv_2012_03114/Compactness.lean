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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2012_03114.Basic

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness, Existence of Optimal Configurations, Mesh Decay, and Convergence

General variational and asymptotic infrastructure shared by the transverse flow equilibrium (TFE)
and generalized Koval models in Sections 2–4 of F. Bakharev, A. Enin, K. Kalinin, Yu. Petrova,
N. Rastegaev, and S. Tikhomirov, *Optimal polymer slugs injection profiles* (`arXiv:2012.03114`).

## Main declarations

* `Papers.arxiv_2012_03114.orderedPairSet`, `Papers.arxiv_2012_03114.antitonePartitionSet`,
  `Papers.arxiv_2012_03114.isCompact_antitonePartitionSet`: compact sets of ordered concentration
  pairs
  and weakly decreasing concentration partitions.
* `Papers.arxiv_2012_03114.tupleBoundaryVolume`,
`Papers.arxiv_2012_03114.continuousOn_tupleBoundaryVolume`,
  `Papers.arxiv_2012_03114.exists_isOptimalConfig_of_step_gain`: continuous extension of
  `boundaryVolume`, exact boundary duplicate collapse to strict partitions of smaller rank, and
  existence of optimal $n$-configurations whenever strict refinement decreases boundary volume.
* `Papers.arxiv_2012_03114.gapPairMax`, `Papers.arxiv_2012_03114.gapMinGain`,
  `Papers.arxiv_2012_03114.continuousOn_gapMinGain`,
  `Papers.arxiv_2012_03114.monotoneOn_gapMinGain`,
  `Papers.arxiv_2012_03114.gapMinGain_pos`: compactness-based positive, continuous, non-decreasing
  gain
  function $\varphi$ used in `\label{lm2}`.
* `Papers.arxiv_2012_03114.partitionMesh_tendsto_zero_of_gain`: abstract mesh-decay theorem
  `\delta(\mathbf{c}^n) \to 0`.
* `Papers.arxiv_2012_03114.polymerGain`, `Papers.arxiv_2012_03114.limitingPolymerVolume`,
  `Papers.arxiv_2012_03114.limitingPolymerGain`,
  `Papers.arxiv_2012_03114.tendsto_polymerVolume_of_tendsto`,
  `Papers.arxiv_2012_03114.tendsto_polymerGain_of_tendsto`: dominated-convergence limit of optimal
  polymer volumes and relative polymer mass gains.

## Source correspondence

* `02-ProblemStatement.tex`, Section 2 (`lines 59–71`):
  existence of optimal $n$-configurations (`exists_isOptimalConfig_of_step_gain`).
* `06-New-proof.tex`, Section 3 (`lines 10–19, 70–79, 157–193`):
  - `lines 70–79`, `\label{lm-varphi}`: `gapPairMax`, `gapMinGain`, `continuousOn_gapMinGain`,
    `monotoneOn_gapMinGain`, `gapMinGain_pos`.
  - `lines 157–193`, `\label{lm3}`: `partitionMesh_tendsto_zero_of_gain`.
* `05-NumericalSolution.tex`, Section 4 (`lines 8–16`):
  `polymerGain`, `limitingPolymerVolume`, `limitingPolymerGain`, `tendsto_polymerVolume_of_tendsto`,
  `tendsto_polymerGain_of_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2012_03114

/-! ### 1. Ordered pairs, weakly decreasing simplices, and existence of optima -/

/-- Closed triangle `{(a, b) | c_min ≤ b ∧ b ≤ a ∧ a ≤ c_max}` of ordered concentrations. -/
def orderedPairSet (c_min c_max : ℝ) : Set (ℝ × ℝ) :=
  {p | c_min ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ c_max}

/-- Definitional unfolding of `orderedPairSet`. -/
theorem mem_orderedPairSet_iff {c_min c_max : ℝ} {p : ℝ × ℝ} :
    p ∈ orderedPairSet c_min c_max ↔ c_min ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ c_max := Iff.rfl

/-- Closedness of `orderedPairSet c_min c_max`. -/
theorem isClosed_orderedPairSet (c_min c_max : ℝ) :
    IsClosed (orderedPairSet c_min c_max) := by
  have h1 : IsClosed {p : ℝ × ℝ | c_min ≤ p.2} := isClosed_le continuous_const continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | p.2 ≤ p.1} := isClosed_le continuous_snd continuous_fst
  have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ c_max} := isClosed_le continuous_fst continuous_const
  exact h1.inter (h2.inter h3)

/-- Compactness of `orderedPairSet c_min c_max`. -/
theorem isCompact_orderedPairSet (c_min c_max : ℝ) :
    IsCompact (orderedPairSet c_min c_max) := by
  have hc : IsCompact (Set.Icc c_min c_max) := isCompact_Icc
  refine (hc.prod hc).of_isClosed_subset
    (isClosed_orderedPairSet c_min c_max) fun p hp ↦ ?_
  exact ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩

/-- Closed simplex of weakly decreasing partitions `c : Fin (n + 1) → ℝ` with endpoints `c_max`
and `c_min`. -/
def antitonePartitionSet (c_min c_max : ℝ) (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {c | c 0 = c_max ∧ c (Fin.last n) = c_min ∧ Antitone c}

/-- Definitional unfolding of `antitonePartitionSet`. -/
theorem mem_antitonePartitionSet_iff {c_min c_max : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ} :
    c ∈ antitonePartitionSet c_min c_max n ↔
      c 0 = c_max ∧ c (Fin.last n) = c_min ∧ Antitone c := Iff.rfl

/-- Closedness of `antitonePartitionSet c_min c_max n`. -/
theorem isClosed_antitonePartitionSet (c_min c_max : ℝ) (n : ℕ) :
    IsClosed (antitonePartitionSet c_min c_max n) := by
  have h0 : IsClosed {c : Fin (n + 1) → ℝ | c 0 = c_max} :=
    isClosed_eq (continuous_apply 0) continuous_const
  have h1 : IsClosed {c : Fin (n + 1) → ℝ | c (Fin.last n) = c_min} :=
    isClosed_eq (continuous_apply (Fin.last n)) continuous_const
  have h2 : IsClosed {c : Fin (n + 1) → ℝ | Antitone c} := by
    have heq : {c : Fin (n + 1) → ℝ | Antitone c} =
        ⋂ p : {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2},
          {c : Fin (n + 1) → ℝ | c p.1.2 ≤ c p.1.1} := by
      ext c
      simp [Antitone]
    rw [heq]
    exact isClosed_iInter fun p ↦ isClosed_le (continuous_apply p.1.2) (continuous_apply p.1.1)
  exact h0.inter (h1.inter h2)

/-- Compactness of `antitonePartitionSet c_min c_max n`. -/
theorem isCompact_antitonePartitionSet (c_min c_max : ℝ) (n : ℕ) :
    IsCompact (antitonePartitionSet c_min c_max n) := by
  refine (isCompact_univ_pi fun _ : Fin (n + 1) ↦ isCompact_Icc (a := c_min) (b := c_max))
    |>.of_isClosed_subset (isClosed_antitonePartitionSet c_min c_max n) fun c hc i _ ↦ ?_
  exact ⟨hc.2.1 ▸ hc.2.2 (Fin.le_last i), hc.1 ▸ hc.2.2 (Fin.zero_le i)⟩

/-- Embedding of a strict partition `p : SlugPartition c_min c_max n` into
`antitonePartitionSet c_min c_max n`. -/
theorem SlugPartition.c_mem_antitonePartitionSet {c_min c_max : ℝ} {n : ℕ}
    (p : SlugPartition c_min c_max n) :
    p.c ∈ antitonePartitionSet c_min c_max n :=
  ⟨p.c_zero, p.c_last, p.strictAnti_c.antitone⟩

/-- Nonemptiness of `antitonePartitionSet c_min c_max n` for `c_min < c_max` and `1 ≤ n`. -/
theorem nonempty_antitonePartitionSet {c_min c_max : ℝ} (hc : c_min < c_max) (n : ℕ)
    (hn : 1 ≤ n) :
    (antitonePartitionSet c_min c_max n).Nonempty :=
  ⟨(SlugPartition.uniform hc n hn).c, (SlugPartition.uniform hc n hn).c_mem_antitonePartitionSet⟩

/-- Tuple version of `prevBackVel` defined on arbitrary concentration vectors `Fin (n + 1) → ℝ`. -/
noncomputable def tuplePrevBackVel (vb : ℝ → ℝ → ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ)
    (j : Fin n) : ℝ :=
  if j.val = 0 then 1
  else vb (c ⟨j.val - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt)⟩)
    (c j.castSucc)

/-- Tuple version of `equalityCumulTime` defined on arbitrary concentration vectors
`Fin (n + 1) → ℝ`. -/
noncomputable def tupleEqualityCumulTime (vf vb : ℝ → ℝ → ℝ) (n : ℕ) (c : Fin (n + 1) → ℝ)
    (j : ℕ) : ℝ :=
  1 - ∏ k : Fin n,
    if k.val < j then tuplePrevBackVel vb n c k / vf (c k.castSucc) (c k.succ) else 1

/-- Continuous extension of `boundaryVolume` to arbitrary concentration vectors
`Fin (n + 1) → ℝ`. -/
noncomputable def tupleBoundaryVolume (c_min : ℝ) (vf vb : ℝ → ℝ → ℝ) (n : ℕ)
    (c : Fin (n + 1) → ℝ) : ℝ :=
  (∑ j : Fin n,
    (c j.castSucc - c j.succ) * tupleEqualityCumulTime vf vb n c (j.val + 1)) + c_min

@[simp]
theorem tuplePrevBackVel_eq (vb : ℝ → ℝ → ℝ) {c_min c_max : ℝ} {n : ℕ}
    (p : SlugPartition c_min c_max n) (j : Fin n) :
    tuplePrevBackVel vb n p.c j = prevBackVel vb p j := rfl

@[simp]
theorem tupleEqualityCumulTime_eq (vf vb : ℝ → ℝ → ℝ) {c_min c_max : ℝ} {n : ℕ}
    (p : SlugPartition c_min c_max n) (j : ℕ) :
    tupleEqualityCumulTime vf vb n p.c j = equalityCumulTime vf vb p j := rfl

@[simp]
theorem tupleBoundaryVolume_eq (vf vb : ℝ → ℝ → ℝ) {c_min c_max : ℝ} {n : ℕ}
    (p : SlugPartition c_min c_max n) :
    tupleBoundaryVolume c_min vf vb n p.c = boundaryVolume vf vb p := rfl

/-- Ordered consecutive or weakly ordered concentration pair `(c a, c b)` lies in
`orderedPairSet c_min c_max`. -/
theorem antitonePartitionSet_pair_mem {c_min c_max : ℝ} {n : ℕ} {c : Fin (n + 1) → ℝ}
    (hc : c ∈ antitonePartitionSet c_min c_max n) {a b : Fin (n + 1)} (hab : a ≤ b) :
    (c a, c b) ∈ orderedPairSet c_min c_max :=
  ⟨hc.2.1 ▸ hc.2.2 (Fin.le_last b), hc.2.2 hab, hc.1 ▸ hc.2.2 (Fin.zero_le a)⟩

/-- Continuity of `tupleBoundaryVolume c_min vf vb n` on `antitonePartitionSet c_min c_max n`. -/
theorem continuousOn_tupleBoundaryVolume {c_min c_max : ℝ} (n : ℕ) {vf vb : ℝ → ℝ → ℝ}
    (hvf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vf p.1 p.2) (orderedPairSet c_min c_max))
    (hvb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vb p.1 p.2) (orderedPairSet c_min c_max))
    (hvf_ne : ∀ p ∈ orderedPairSet c_min c_max, vf p.1 p.2 ≠ 0) :
    ContinuousOn (tupleBoundaryVolume c_min vf vb n) (antitonePartitionSet c_min c_max n) := by
  have hpair : ∀ {a b : Fin (n + 1)}, a ≤ b →
      ContinuousOn (fun c : Fin (n + 1) → ℝ ↦ (c a, c b))
        (antitonePartitionSet c_min c_max n) := by
    intro a b _
    exact ((continuous_apply a).continuousOn).prodMk ((continuous_apply b).continuousOn)
  have hvf_coord : ∀ k : Fin n,
      ContinuousOn (fun c : Fin (n + 1) → ℝ ↦ vf (c k.castSucc) (c k.succ))
        (antitonePartitionSet c_min c_max n) := fun k ↦
    hvf_cont.comp (hpair (Fin.castSucc_le_succ k))
      fun c hc ↦ antitonePartitionSet_pair_mem hc (Fin.castSucc_le_succ k)
  have hvb_coord : ∀ k : Fin n,
      ContinuousOn (fun c : Fin (n + 1) → ℝ ↦ tuplePrevBackVel vb n c k)
        (antitonePartitionSet c_min c_max n) := by
    intro k
    by_cases hk : k.val = 0
    · simpa [tuplePrevBackVel, hk] using continuousOn_const
    · have hk_le : (⟨k.val - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ :
          Fin (n + 1)) ≤ k.castSucc := Fin.mk_le_mk.mpr (Nat.sub_le _ _)
      have hsub : ContinuousOn (fun c : Fin (n + 1) → ℝ ↦
          vb (c ⟨k.val - 1, Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩)
            (c k.castSucc)) (antitonePartitionSet c_min c_max n) :=
        hvb_cont.comp (hpair hk_le) fun c hc ↦ antitonePartitionSet_pair_mem hc hk_le
      simpa [tuplePrevBackVel, hk] using hsub
  have hfactor : ∀ (j : ℕ) (k : Fin n),
      ContinuousOn (fun c : Fin (n + 1) → ℝ ↦
        if k.val < j then tuplePrevBackVel vb n c k / vf (c k.castSucc) (c k.succ) else 1)
        (antitonePartitionSet c_min c_max n) := by
    intro j k
    by_cases hkj : k.val < j
    · have hdiv : ContinuousOn (fun c : Fin (n + 1) → ℝ ↦
          tuplePrevBackVel vb n c k / vf (c k.castSucc) (c k.succ))
          (antitonePartitionSet c_min c_max n) :=
        (hvb_coord k).div (hvf_coord k) fun c hc ↦
          hvf_ne _ (antitonePartitionSet_pair_mem hc (Fin.castSucc_le_succ k))
      simpa [hkj] using hdiv
    · simpa [hkj] using continuousOn_const
  have htime : ∀ j : ℕ,
      ContinuousOn (fun c : Fin (n + 1) → ℝ ↦ tupleEqualityCumulTime vf vb n c j)
        (antitonePartitionSet c_min c_max n) := by
    intro j
    exact continuousOn_const.sub (continuousOn_finsetProd Finset.univ fun k _ ↦ hfactor j k)
  refine (continuousOn_finsetSum Finset.univ fun j _ ↦ ?_).add continuousOn_const
  exact (((continuous_apply j.castSucc).continuousOn.sub
    (continuous_apply j.succ).continuousOn)).mul (htime (j.val + 1))

private def eraseDupTuple {m : ℕ} (c : Fin (m + 2) → ℝ) (k : Fin (m + 1))
    (i : Fin (m + 1)) : ℝ :=
  if i.val ≤ k.val then c i.castSucc else c i.succ

private lemma eraseDupTuple_eq_of_le {m : ℕ} (c : Fin (m + 2) → ℝ) (k : Fin (m + 1))
    {i : Fin (m + 1)} (hi : i.val ≤ k.val) :
    eraseDupTuple c k i = c i.castSucc := by
  simp [eraseDupTuple, hi]

private lemma eraseDupTuple_eq_of_gt {m : ℕ} (c : Fin (m + 2) → ℝ) (k : Fin (m + 1))
    {i : Fin (m + 1)} (hi : k.val < i.val) :
    eraseDupTuple c k i = c i.succ := by
  simp [eraseDupTuple, not_le_of_gt hi]

private lemma eraseDupTuple_mem {c_min c_max : ℝ} {m : ℕ} {c : Fin (m + 2) → ℝ}
    (hc : c ∈ antitonePartitionSet c_min c_max (m + 1)) {k : Fin (m + 1)}
    (heq : c k.castSucc = c k.succ) :
    eraseDupTuple c k ∈ antitonePartitionSet c_min c_max m := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eraseDupTuple_eq_of_le c k (Nat.zero_le _)]
    exact hc.1
  · by_cases hkm : m ≤ k.val
    · have hkm_eq : k.val = m := le_antisymm (Nat.le_of_lt_succ k.isLt) hkm
      rw [eraseDupTuple_eq_of_le c k (by simp [hkm])]
      have h1 : (Fin.last m).castSucc = k.castSucc := Fin.ext (by simp [hkm_eq])
      have h2 : k.succ = Fin.last (m + 1) := Fin.ext (by simp [hkm_eq])
      rw [h1, heq, h2]
      exact hc.2.1
    · rw [eraseDupTuple_eq_of_gt c k (by simp [Fin.val_last]; omega)]
      exact hc.2.1
  · intro i j hij
    dsimp only [eraseDupTuple]
    by_cases hi : i.val ≤ k.val <;> by_cases hj : j.val ≤ k.val
    · rw [ite_eq_left hi, ite_eq_left hj]
      exact hc.2.2 hij
    · rw [ite_eq_left hi, ite_eq_right hj]
      exact hc.2.2 (Fin.mk_le_mk.mpr (by omega))
    · omega
    · rw [ite_eq_right hi, ite_eq_right hj]
      exact hc.2.2 (Fin.mk_le_mk.mpr (by omega))

private lemma eraseDupTuple_prevBackVel_lt {m : ℕ} (vb : ℝ → ℝ → ℝ) (c : Fin (m + 2) → ℝ)
    (k : Fin (m + 1)) {j : Fin m} (hj : j.val < k.val) :
    tuplePrevBackVel vb m (eraseDupTuple c k) j = tuplePrevBackVel vb (m + 1) c j.castSucc := by
  by_cases h0 : j.val = 0
  · have h0' : j.castSucc.val = 0 := by simpa using h0
    simp [tuplePrevBackVel, h0]
  · have h0' : j.castSucc.val ≠ 0 := by simpa using h0
    simp only [tuplePrevBackVel, h0, h0', ↓reduceIte]
    rw [eraseDupTuple_eq_of_le c k (Nat.le_trans (Nat.sub_le _ _) (le_of_lt hj)),
      eraseDupTuple_eq_of_le c k (by simpa using le_of_lt hj)]
    rfl

private lemma eraseDupTuple_equalityCumulTime {c_min c_max : ℝ} {m : ℕ} {c : Fin (m + 2) → ℝ}
    (hc : c ∈ antitonePartitionSet c_min c_max (m + 1)) {vf vb : ℝ → ℝ → ℝ}
    (hvf1 : ∀ x ∈ Set.Icc c_min c_max, vf x x = 1)
    (hvb1 : ∀ x ∈ Set.Icc c_min c_max, vb x x = 1)
    {k : Fin (m + 1)} (heq : c k.castSucc = c k.succ) (j : Fin m) :
    tupleEqualityCumulTime vf vb m (eraseDupTuple c k) (j.val + 1) =
      if j.val < k.val then tupleEqualityCumulTime vf vb (m + 1) c (j.val + 1)
      else tupleEqualityCumulTime vf vb (m + 1) c (j.val + 2) := by
  have hk_mem : c k.castSucc ∈ Set.Icc c_min c_max :=
    ⟨hc.2.1 ▸ hc.2.2 (Fin.le_last _), hc.1 ▸ hc.2.2 (Fin.zero_le _)⟩
  have hvf_diag : vf (c k.castSucc) (c k.succ) = 1 := by
    rw [← heq]
    exact hvf1 _ hk_mem
  have hvb_diag : vb (c k.castSucc) (c k.succ) = 1 := by
    rw [← heq]
    exact hvb1 _ hk_mem
  let L : ℕ := if j.val < k.val then j.val + 1 else j.val + 2
  let F' : Fin m → ℝ := fun r ↦
    if r.val < j.val + 1 then
      tuplePrevBackVel vb m (eraseDupTuple c k) r /
        vf (eraseDupTuple c k r.castSucc) (eraseDupTuple c k r.succ)
    else 1
  let F : Fin (m + 1) → ℝ := fun s ↦
    if s.val < L then tuplePrevBackVel vb (m + 1) c s / vf (c s.castSucc) (c s.succ) else 1
  have hmatch_lt : ∀ {r : Fin m}, r.val < k.val → F' r = F r.castSucc := by
    intro r hr
    dsimp only [F', F]
    have hiff : r.val < j.val + 1 ↔ r.castSucc.val < L := by
      dsimp only [L]
      simp only [Fin.val_castSucc]
      split_ifs <;> omega
    by_cases h1 : r.val < j.val + 1
    · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1),
        eraseDupTuple_prevBackVel_lt vb c k hr,
        eraseDupTuple_eq_of_le c k (by simpa using le_of_lt hr),
        eraseDupTuple_eq_of_le c k (by simpa using Nat.succ_le_of_lt hr)]
      rfl
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
  have hmatch_gt : ∀ {r : Fin m}, k.val < r.val → F' r = F r.succ := by
    intro r hr
    have hjk : ¬ j.val < k.val ∨ j.val + 1 ≤ r.val := by
      by_cases h : j.val < k.val <;> [right; left] <;> omega
    have hiff : r.val < j.val + 1 ↔ r.succ.val < L := by
      dsimp only [L]
      rcases hjk with hjk | hge
      · rw [ite_eq_right hjk, Fin.val_succ]
        omega
      · have h1 : ¬ r.val < j.val + 1 := by omega
        have h2 : ¬ r.succ.val < if j.val < k.val then j.val + 1 else j.val + 2 := by
          simp only [Fin.val_succ]
          split_ifs <;> omega
        exact iff_of_false h1 h2
    dsimp only [F', F]
    by_cases h1 : r.val < j.val + 1
    · have hvb_eq : tuplePrevBackVel vb m (eraseDupTuple c k) r =
          tuplePrevBackVel vb (m + 1) c r.succ := by
        have hr0 : r.val ≠ 0 := by omega
        have hrs0 : (r.succ : Fin (m + 1)).val ≠ 0 := by simp
        simp only [tuplePrevBackVel, hr0, hrs0, ↓reduceIte]
        rw [eraseDupTuple_eq_of_gt c k (show k.val < r.castSucc.val by simpa using hr)]
        by_cases hrk1 : r.val = k.val + 1
        · rw [eraseDupTuple_eq_of_le c k (by dsimp; omega)]
          have hi1 : (⟨r.val - 1, Nat.lt_succ_of_lt
              (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt)⟩ : Fin (m + 1)).castSucc =
              k.castSucc := Fin.ext (by simp [hrk1])
          have hi2 : (⟨(r.succ : Fin (m + 1)).val - 1, Nat.lt_succ_of_lt
              (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.succ.isLt)⟩ : Fin (m + 2)) =
              k.succ := Fin.ext (by simp [hrk1])
          congr 1
          rw [hi1, hi2, heq]
        · rw [eraseDupTuple_eq_of_gt c k (by dsimp; omega)]
          congr 1
          exact congrArg c (Fin.ext (by simp; omega))
      rw [ite_eq_left h1, ite_eq_left (hiff.mp h1), hvb_eq,
        eraseDupTuple_eq_of_gt c k (by simpa using hr),
        eraseDupTuple_eq_of_gt c k (by simp only [Fin.val_succ]; omega)]
      rfl
    · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]
  have hmatch_eq : ∀ {r : Fin m} (hr : r.val = k.val),
      F' r = F k * F ⟨k.val + 1, Nat.succ_lt_succ (lt_of_eq_of_lt hr.symm r.isLt)⟩ := by
    intro r hr
    let k1 : Fin (m + 1) := ⟨k.val + 1, Nat.succ_lt_succ (lt_of_eq_of_lt hr.symm r.isLt)⟩
    have hFk : F k = if k.val < L then tuplePrevBackVel vb (m + 1) c k else 1 := by
      dsimp only [F]
      rw [hvf_diag, div_one]
    have hFk1 : F k1 = if k.val + 1 < L then 1 / vf (c k1.castSucc) (c k1.succ) else 1 := by
      dsimp only [F]
      have hk1_val : k1.val = k.val + 1 := rfl
      rw [hk1_val]
      split_ifs
      · have hk1 : ¬ k1.val = 0 := by simp [k1]
        simp only [tuplePrevBackVel, hk1, ↓reduceIte]
        have hi : (⟨k1.val - 1, Nat.lt_succ_of_lt
            (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k1.isLt)⟩ : Fin (m + 2)) =
            k.castSucc := Fin.ext (by simp [k1])
        have hj' : k1.castSucc = k.succ := Fin.ext (by simp [k1])
        rw [hi, hj', hvb_diag]
      · rfl
    by_cases hjk : j.val < k.val
    · have h1 : ¬ r.val < j.val + 1 := by omega
      have hL : L = j.val + 1 := ite_eq_left hjk
      have h2 : ¬ k.val < L := by rw [hL]; omega
      have h3 : ¬ k.val + 1 < L := by rw [hL]; omega
      dsimp only [F']
      rw [ite_eq_right h1, hFk, ite_eq_right h2, hFk1, ite_eq_right h3, one_mul]
    · have h1 : r.val < j.val + 1 := by omega
      have hL : L = j.val + 2 := ite_eq_right hjk
      have h2 : k.val < L := by rw [hL]; omega
      have h3 : k.val + 1 < L := by rw [hL]; omega
      dsimp only [F']
      rw [ite_eq_left h1, hFk, ite_eq_left h2, hFk1, ite_eq_left h3]
      have hpb : tuplePrevBackVel vb m (eraseDupTuple c k) r =
          tuplePrevBackVel vb (m + 1) c k := by
        by_cases hk0 : k.val = 0
        · have hr0 : r.val = 0 := hr.trans hk0
          simp [tuplePrevBackVel, hr0, hk0]
        · have hr0 : r.val ≠ 0 := by omega
          simp only [tuplePrevBackVel, hr0, hk0, ↓reduceIte]
          rw [eraseDupTuple_eq_of_le c k (by dsimp; omega),
            eraseDupTuple_eq_of_le c k (by simpa using le_of_eq hr)]
          have hi1 : (⟨r.val - 1, Nat.lt_succ_of_lt
              (Nat.lt_of_le_of_lt (Nat.sub_le _ _) r.isLt)⟩ : Fin (m + 1)).castSucc =
              ⟨k.val - 1, Nat.lt_succ_of_lt
                (Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt)⟩ := Fin.ext (by simp [hr])
          have hi2 : r.castSucc.castSucc = k.castSucc := Fin.ext (by simp [hr])
          rw [hi1, hi2]
      have hv1 : eraseDupTuple c k r.castSucc = c k1.castSucc := by
        rw [eraseDupTuple_eq_of_le c k (by simpa using le_of_eq hr)]
        have hcs : r.castSucc.castSucc = k.castSucc := Fin.ext (by simp [hr])
        have hk1cs : k1.castSucc = k.succ := Fin.ext (by simp [k1])
        rw [hcs, hk1cs, heq]
      have hv2 : eraseDupTuple c k r.succ = c k1.succ := by
        rw [eraseDupTuple_eq_of_gt c k (by simp only [Fin.val_succ]; omega)]
        exact congrArg c (Fin.ext (by simp [k1, hr]))
      rw [hpb, hv1, hv2]
      ring
  have hprod : ∏ r : Fin m, F' r = ∏ s : Fin (m + 1), F s := by
    by_cases hkm : k.val < m
    · let kFin : Fin m := ⟨k.val, hkm⟩
      let k1 : Fin (m + 1) := ⟨k.val + 1, Nat.succ_lt_succ hkm⟩
      have hk_ne : k1 ≠ k := fun h ↦ by have := congr_arg Fin.val h; simp [k1] at this
      have hsplit1 : ∏ r : Fin m, F' r = F' kFin * ∏ r ∈ Finset.univ.erase kFin, F' r := by
        rw [← Finset.mul_prod_erase Finset.univ F' (Finset.mem_univ kFin)]
      have hsplit2 : ∏ s : Fin (m + 1), F s =
          F k * (F k1 * ∏ s ∈ (Finset.univ.erase k).erase k1, F s) := by
        rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ k),
          ← Finset.mul_prod_erase (Finset.univ.erase k) F
            (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩)]
      rw [hsplit1, hsplit2, hmatch_eq (r := kFin) rfl, mul_assoc]
      congr 2
      refine Finset.prod_bij (fun r _ ↦ if r.val < k.val then r.castSucc else r.succ)
        ?_ ?_ ?_ ?_
      · intro r hr
        have hne : r ≠ kFin := (Finset.mem_erase.mp hr).1
        have hrk : r.val ≠ k.val := fun h ↦ hne (Fin.ext h)
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨?_, ?_, Finset.mem_univ _⟩
        · split_ifs with hlt <;> intro h
          · have h1 := congr_arg Fin.val h
            simp only [k1, Fin.val_castSucc] at h1
            omega
          · have h1 := congr_arg Fin.val h
            simp only [k1, Fin.val_succ] at h1
            omega
        · split_ifs with hlt <;> intro h
          · exact hrk (by simpa using congr_arg Fin.val h)
          · have h1 := congr_arg Fin.val h
            simp only [Fin.val_succ] at h1
            omega
      · intro r₁ _ r₂ _ h
        split_ifs at h with h1 h2 <;> apply Fin.ext <;> have hval := congr_arg Fin.val h <;>
          simp only [Fin.val_castSucc, Fin.val_succ] at hval <;> omega
      · intro s hs
        rw [Finset.mem_erase, Finset.mem_erase] at hs
        have hs1 : s.val ≠ k.val := fun h ↦ hs.2.1 (Fin.ext h)
        have hs2 : s.val ≠ k.val + 1 := fun h ↦ hs.1 (Fin.ext (by simp [k1, h]))
        rcases lt_trichotomy s.val k.val with hlt | heq' | hgt
        · refine ⟨⟨s.val, by omega⟩, Finset.mem_erase.mpr
            ⟨fun h ↦ hs1 (by simpa [kFin] using congr_arg Fin.val h), Finset.mem_univ _⟩, ?_⟩
          simp [hlt]
        · exact absurd heq' hs1
        · have hs_ge : k.val + 2 ≤ s.val := by omega
          refine ⟨⟨s.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
          · intro h
            have := congr_arg Fin.val h
            simp [kFin] at this
            omega
          · rw [ite_eq_right (by simp; omega)]
            ext
            simp
            omega
      · intro r hr
        have hrk : r.val ≠ k.val := fun h ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h)
        rcases lt_or_gt_of_ne hrk with hlt | hgt
        · rw [ite_eq_left hlt]
          exact hmatch_lt hlt
        · rw [ite_eq_right (not_lt_of_gt hgt)]
          exact hmatch_gt hgt
    · have hk_eq : k.val = m := by have := k.isLt; omega
      have hjk_all : ∀ j' : Fin m, j'.val < k.val := fun j' ↦ by omega
      have hk_last : k = Fin.last m := Fin.ext (by simp [hk_eq])
      rw [Fin.prod_univ_castSucc (f := F)]
      have hF_last : F (Fin.last m) = 1 := by
        dsimp only [F, L]
        rw [ite_eq_right]
        simp only [Fin.val_last]
        split_ifs with hjk <;> omega
      rw [hF_last, mul_one]
      exact Finset.prod_congr rfl fun r _ ↦ hmatch_lt (hjk_all r)
  by_cases hjk : j.val < k.val
  · have hL : L = j.val + 1 := ite_eq_left hjk
    rw [ite_eq_left hjk]
    change 1 - ∏ r : Fin m, F' r = 1 - ∏ s : Fin (m + 1), _
    have hFeq : ∀ s, (if s.val < j.val + 1 then
        tuplePrevBackVel vb (m + 1) c s / vf (c s.castSucc) (c s.succ) else 1) = F s := by
      intro s
      simp [F, hL]
    simp_rw [hFeq]
    exact congr_arg (1 - ·) hprod
  · have hL : L = j.val + 2 := ite_eq_right hjk
    rw [ite_eq_right hjk]
    change 1 - ∏ r : Fin m, F' r = 1 - ∏ s : Fin (m + 1), _
    have hFeq : ∀ s, (if s.val < j.val + 2 then
        tuplePrevBackVel vb (m + 1) c s / vf (c s.castSucc) (c s.succ) else 1) = F s := by
      intro s
      simp [F, hL]
    simp_rw [hFeq]
    exact congr_arg (1 - ·) hprod

private lemma eraseDupTuple_boundaryVolume {c_min c_max : ℝ} {m : ℕ} {c : Fin (m + 2) → ℝ}
    (hc : c ∈ antitonePartitionSet c_min c_max (m + 1)) {vf vb : ℝ → ℝ → ℝ}
    (hvf1 : ∀ x ∈ Set.Icc c_min c_max, vf x x = 1)
    (hvb1 : ∀ x ∈ Set.Icc c_min c_max, vb x x = 1)
    {k : Fin (m + 1)} (heq : c k.castSucc = c k.succ) :
    tupleBoundaryVolume c_min vf vb m (eraseDupTuple c k) =
      tupleBoundaryVolume c_min vf vb (m + 1) c := by
  simp only [tupleBoundaryVolume]
  congr 1
  rw [Fin.sum_univ_succAbove _ k]
  have hzero :
      (c k.castSucc - c k.succ) * tupleEqualityCumulTime vf vb (m + 1) c (k.val + 1) = 0 := by
    rw [heq, sub_self, zero_mul]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hT := eraseDupTuple_equalityCumulTime hc hvf1 hvb1 heq j
  by_cases hjk : j.val < k.val
  · have hsucc_above : k.succAbove j = j.castSucc := Fin.succAbove_of_castSucc_lt k j hjk
    rw [hsucc_above, hT, ite_eq_left hjk,
      eraseDupTuple_eq_of_le c k (show j.castSucc.val ≤ k.val by simpa using le_of_lt hjk),
      eraseDupTuple_eq_of_le c k (show j.succ.val ≤ k.val by simp; omega)]
    rfl
  · have hjk_le : k.val ≤ j.val := le_of_not_gt hjk
    have hsucc_above : k.succAbove j = j.succ := Fin.succAbove_of_le_castSucc k j hjk_le
    rw [hsucc_above, hT, ite_eq_right hjk,
      eraseDupTuple_eq_of_gt c k (show k.val < j.succ.val by simp; omega)]
    rcases eq_or_lt_of_le hjk_le with hjk_eq | hjk_lt
    · rw [eraseDupTuple_eq_of_le c k (show j.castSucc.val ≤ k.val by simp [hjk_eq])]
      have hc_eq : c j.castSucc.castSucc = c j.succ.castSucc := by
        have h1 : j.castSucc.castSucc = k.castSucc := Fin.ext (by simp [hjk_eq])
        have h2 : j.succ.castSucc = k.succ := Fin.ext (by simp [hjk_eq])
        rw [h1, heq, h2]
      change (c j.castSucc.castSucc - c j.succ.succ) * _ = (c j.succ.castSucc - c j.succ.succ) * _
      simp [hc_eq, Fin.val_succ]
    · rw [eraseDupTuple_eq_of_gt c k (show k.val < j.castSucc.val by simpa using hjk_lt)]
      simp [Fin.val_succ]

private lemma exists_strict_collapse {c_min c_max : ℝ} (hc_lt : c_min < c_max)
    {vf vb : ℝ → ℝ → ℝ}
    (hvf1 : ∀ x ∈ Set.Icc c_min c_max, vf x x = 1)
    (hvb1 : ∀ x ∈ Set.Icc c_min c_max, vb x x = 1) :
    ∀ n : ℕ, 1 ≤ n → ∀ c ∈ antitonePartitionSet c_min c_max n,
      ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
        ∃ q : SlugPartition c_min c_max m,
          boundaryVolume vf vb q = tupleBoundaryVolume c_min vf vb n c := by
  intro n
  induction n with
  | zero => intro h0; exact absurd h0 (by omega)
  | succ m ih =>
    intro _ c hc
    by_cases hstrict : StrictAnti c
    · refine ⟨m + 1, Nat.succ_pos m, le_rfl, ⟨c, hc.1, hc.2.1, hstrict⟩, ?_⟩
      exact (tupleBoundaryVolume_eq vf vb _).symm
    · have hdup : ∃ k : Fin (m + 1), c k.castSucc = c k.succ := by
        by_contra hno
        push Not at hno
        refine hstrict fun i j hij ↦ ?_
        have hle : c j ≤ c i := hc.2.2 hij.le
        refine lt_of_le_of_ne hle fun heq_ij ↦ ?_
        let k : Fin (m + 1) := ⟨i.val, Nat.lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
        have h1 : c k.succ ≤ c k.castSucc := hc.2.2 (Fin.castSucc_le_succ k)
        have h2 : c j ≤ c k.succ := hc.2.2 (Fin.mk_le_mk.mpr (by omega))
        have h3 : c k.castSucc = c i := rfl
        exact hno k (le_antisymm (by linarith) h1)
      obtain ⟨k, hk⟩ := hdup
      have hm_pos : 1 ≤ m := by
        by_contra hm0
        have hmz : m = 0 := Nat.eq_zero_of_not_pos hm0
        subst hmz
        have h0' : k.castSucc = 0 := Fin.ext (by simp)
        have h1' : k.succ = Fin.last 1 := Fin.ext (by simp)
        have h_eq : c_max = c_min := by rw [← hc.1, ← h0', hk, h1', hc.2.1]
        linarith
      obtain ⟨m', hm'_pos, hm'_le, q, hq⟩ :=
        ih hm_pos (eraseDupTuple c k) (eraseDupTuple_mem hc hk)
      refine ⟨m', hm'_pos, hm'_le.trans (Nat.le_succ m), q, ?_⟩
      exact hq.trans (eraseDupTuple_boundaryVolume hc hvf1 hvb1 hk)

/-- Existence of an optimal `n`-configuration whenever `vf, vb` are continuous, positive, equal to
`1` on the diagonal, induce admissible equality switching times on all strict partitions, and
refining any strict `m`-partition (`m ≥ 1`) strictly reduces `boundaryVolume`. -/
theorem exists_isOptimalConfig_of_step_gain {c_min c_max : ℝ} (hc : c_min < c_max)
    {n : ℕ} (hn : 1 ≤ n) {vf vb : ℝ → ℝ → ℝ}
    (hvf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vf p.1 p.2) (orderedPairSet c_min c_max))
    (hvb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ vb p.1 p.2) (orderedPairSet c_min c_max))
    (hvf_pos : ∀ p ∈ orderedPairSet c_min c_max, 0 < vf p.1 p.2)
    (hvb_pos : ∀ p ∈ orderedPairSet c_min c_max, 0 < vb p.1 p.2)
    (hvf1 : ∀ x ∈ Set.Icc c_min c_max, vf x x = 1)
    (hvb1 : ∀ x ∈ Set.Icc c_min c_max, vb x x = 1)
    (hadm : ∀ (m : ℕ), 1 ≤ m → ∀ p : SlugPartition c_min c_max m,
      0 < equalityCumulTime vf vb p 1 ∧
        (∀ j : Fin m, equalityCumulTime vf vb p j.val ≤ equalityCumulTime vf vb p (j.val + 1)) ∧
        equalityCumulTime vf vb p m ≤ 1)
    (hstep : ∀ (m : ℕ), 1 ≤ m → ∀ p : SlugPartition c_min c_max m,
      ∃ p' : SlugPartition c_min c_max (m + 1),
        boundaryVolume vf vb p' < boundaryVolume vf vb p) :
    ∃ cfg : SlugConfig c_min c_max n, IsOptimalConfig vf vb cfg := by
  have hvf_ne : ∀ p ∈ orderedPairSet c_min c_max, vf p.1 p.2 ≠ 0 :=
    fun p hp ↦ (hvf_pos p hp).ne'
  obtain ⟨c_star, hc_mem, hc_min⟩ := (isCompact_antitonePartitionSet c_min c_max n).exists_isMinOn
    (nonempty_antitonePartitionSet hc n hn)
    (continuousOn_tupleBoundaryVolume n hvf_cont hvb_cont hvf_ne)
  obtain ⟨m, hm_pos, hm_le, q, hq⟩ := exists_strict_collapse hc hvf1 hvb1 n hn c_star hc_mem
  have hmono_chain : ∀ n' : ℕ, m ≤ n' → ∃ p : SlugPartition c_min c_max n',
      boundaryVolume vf vb p ≤ boundaryVolume vf vb q ∧
        (m < n' → boundaryVolume vf vb p < boundaryVolume vf vb q) := by
    intro n' hn'
    induction n', hn' using Nat.le_induction with
    | base => exact ⟨q, le_rfl, fun h ↦ absurd h (lt_irrefl m)⟩
    | succ d hd ih =>
      obtain ⟨p, hp_le, _⟩ := ih
      obtain ⟨p', hp'⟩ := hstep d (hm_pos.trans hd) p
      exact ⟨p', hp'.le.trans hp_le, fun _ ↦ lt_of_lt_of_le hp' hp_le⟩
  have hm_eq : m = n := by
    by_contra hne
    have hlt : m < n := lt_of_le_of_ne hm_le hne
    obtain ⟨p_n, _, hp_strict⟩ := hmono_chain n hm_le
    have hp_le : tupleBoundaryVolume c_min vf vb n c_star ≤
        tupleBoundaryVolume c_min vf vb n p_n.c := hc_min p_n.c_mem_antitonePartitionSet
    rw [tupleBoundaryVolume_eq] at hp_le
    linarith [hp_strict hlt, hq]
  subst hm_eq
  obtain ⟨hpos1, hmono, hle_n⟩ := hadm m hn q
  let cfgOpt := mkEqualityConfig vf vb q hn hpos1 hmono hle_n
  refine ⟨cfgOpt, mkEqualityConfig_noBreakthrough vf vb q hn hpos1 hmono hle_n ?_, ?_⟩
  · intro j
    exact hvf_ne _ (antitonePartitionSet_pair_mem q.c_mem_antitonePartitionSet
      (Fin.castSucc_le_succ j))
  · intro cfg' hnb'
    rw [mkEqualityConfig_polymerVolume]
    have h1 : boundaryVolume vf vb q ≤ tupleBoundaryVolume c_min vf vb m cfg'.partition.c :=
      hq ▸ hc_min cfg'.partition.c_mem_antitonePartitionSet
    rw [tupleBoundaryVolume_eq] at h1
    have h2 : boundaryVolume vf vb cfg'.partition ≤ cfg'.polymerVolume :=
      boundaryVolume_le_polymerVolume cfg' hnb'
        (fun j ↦ hvf_pos _ (antitonePartitionSet_pair_mem
          cfg'.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j)))
        (fun j ↦ hvb_pos _ (antitonePartitionSet_pair_mem
          cfg'.partition.c_mem_antitonePartitionSet (Fin.castSucc_le_succ j)))
    exact h1.trans h2

/-! ### 2. Compactness-based positive gain function `gapMinGain` -/

/-- Closed pyramid `{(a, x, b) | c_min ≤ b ∧ b ≤ x ∧ x ≤ a ∧ a ≤ c_max}` of ordered triples. -/
def orderedTripleSet (c_min c_max : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {t | c_min ≤ t.2.2 ∧ t.2.2 ≤ t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 ≤ c_max}

/-- Closedness of `orderedTripleSet c_min c_max`. -/
theorem isClosed_orderedTripleSet (c_min c_max : ℝ) :
    IsClosed (orderedTripleSet c_min c_max) := by
  have h1 : IsClosed {t : ℝ × ℝ × ℝ | c_min ≤ t.2.2} :=
    isClosed_le continuous_const continuous_snd.snd
  have h2 : IsClosed {t : ℝ × ℝ × ℝ | t.2.2 ≤ t.2.1} :=
    isClosed_le continuous_snd.snd continuous_snd.fst
  have h3 : IsClosed {t : ℝ × ℝ × ℝ | t.2.1 ≤ t.1} :=
    isClosed_le continuous_snd.fst continuous_fst
  have h4 : IsClosed {t : ℝ × ℝ × ℝ | t.1 ≤ c_max} :=
    isClosed_le continuous_fst continuous_const
  exact h1.inter (h2.inter (h3.inter h4))

/-- Compactness of `orderedTripleSet c_min c_max`. -/
theorem isCompact_orderedTripleSet (c_min c_max : ℝ) :
    IsCompact (orderedTripleSet c_min c_max) := by
  have hc : IsCompact (Set.Icc c_min c_max) := isCompact_Icc
  refine (hc.prod (hc.prod hc)).of_isClosed_subset
    (isClosed_orderedTripleSet c_min c_max) fun t ht ↦ ?_
  refine ⟨⟨ht.1.trans (ht.2.1.trans ht.2.2.1), ht.2.2.2⟩,
    ⟨ht.1.trans ht.2.1, ht.2.2.1.trans ht.2.2.2⟩,
    ⟨ht.1, ht.2.1.trans (ht.2.2.1.trans ht.2.2.2)⟩⟩

/-- Maximum refinement gain $\max_{\tilde{c} \in [b, a]} \Delta(a, \tilde{c}, b)$ parameterized
via $[0, 1]$. -/
noncomputable def gapPairMax (Δ : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup ((fun s : ℝ ↦ Δ a ((1 - s) * a + s * b) b) '' Set.Icc 0 1)

/-- Compactness lower-bound gain function
$\varphi(d) = \frac{1}{2} \min_{a - b \ge d} \max_{\tilde{c} \in [b, a]} \Delta(a, \tilde{c}, b)$.
-/
noncomputable def gapMinGain (c_min c_max : ℝ) (Δ : ℝ → ℝ → ℝ → ℝ) (d : ℝ) : ℝ :=
  (1 / 2) * sInf ((fun p : ℝ × ℝ ↦ gapPairMax Δ p.1 p.2) ''
    {p ∈ orderedPairSet c_min c_max | d ≤ p.1 - p.2})

private lemma convex_comb_mem_orderedTripleSet {c_min c_max : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ orderedPairSet c_min c_max) {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    (p.1, (1 - s) * p.1 + s * p.2, p.2) ∈ orderedTripleSet c_min c_max := by
  refine ⟨hp.1, ?_, ?_, hp.2.2⟩
  · nlinarith [hp.2.1, hs.1, hs.2]
  · nlinarith [hp.2.1, hs.1, hs.2]

private lemma gapPairMax_attained {c_min c_max : ℝ} {Δ : ℝ → ℝ → ℝ → ℝ}
    (hΔ_cont : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ Δ t.1 t.2.1 t.2.2)
      (orderedTripleSet c_min c_max))
    {a b : ℝ} (hp : (a, b) ∈ orderedPairSet c_min c_max) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1,
      Δ a ((1 - s) * a + s * b) b = gapPairMax Δ a b ∧
        ∀ s' ∈ Set.Icc (0 : ℝ) 1, Δ a ((1 - s') * a + s' * b) b ≤ gapPairMax Δ a b := by
  let g : ℝ → ℝ := fun s ↦ Δ a ((1 - s) * a + s * b) b
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
    have hmap : Continuous (fun s : ℝ ↦ (a, (1 - s) * a + s * b, b)) :=
      continuous_const.prodMk
        ((((continuous_const.sub continuous_id').mul continuous_const).add
          (continuous_id'.mul continuous_const)).prodMk continuous_const)
    exact hΔ_cont.comp hmap.continuousOn fun s hs ↦ convex_comb_mem_orderedTripleSet hp hs
  obtain ⟨s, hs_mem, hs_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    hg_cont
  have hsup : g s = gapPairMax Δ a b := by
    rw [gapPairMax]
    refine le_antisymm ?_ (csSup_le (Set.Nonempty.image g ⟨0, left_mem_Icc.mpr zero_le_one⟩) ?_)
    · exact le_csSup (isCompact_Icc.image_of_continuousOn hg_cont).bddAbove
        (Set.mem_image_of_mem g hs_mem)
    · rintro y ⟨s', hs', rfl⟩
      exact hs_max hs'
  refine ⟨s, hs_mem, hsup, fun s' hs' ↦ ?_⟩
  rw [← hsup]
  exact hs_max hs'

/-- Continuity of `p ↦ gapPairMax Δ p.1 p.2` on `orderedPairSet c_min c_max`. -/
theorem continuousOn_gapPairMax {c_min c_max : ℝ} {Δ : ℝ → ℝ → ℝ → ℝ}
    (hΔ_cont : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ Δ t.1 t.2.1 t.2.2)
      (orderedTripleSet c_min c_max)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gapPairMax Δ p.1 p.2) (orderedPairSet c_min c_max) := by
  let K : Set ((ℝ × ℝ) × ℝ) := orderedPairSet c_min c_max ×ˢ Set.Icc 0 1
  have hK_comp : IsCompact K := (isCompact_orderedPairSet c_min c_max).prod isCompact_Icc
  let h : (ℝ × ℝ) × ℝ → ℝ := fun q ↦ Δ q.1.1 ((1 - q.2) * q.1.1 + q.2 * q.1.2) q.1.2
  have hh_cont : ContinuousOn h K := by
    have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ ↦
        (q.1.1, (1 - q.2) * q.1.1 + q.2 * q.1.2, q.1.2)) :=
      continuous_fst.fst.prodMk
        ((((continuous_const.sub continuous_snd).mul continuous_fst.fst).add
          (continuous_snd.mul continuous_fst.snd)).prodMk continuous_fst.snd)
    exact hΔ_cont.comp hmap.continuousOn fun q hq ↦
      convex_comb_mem_orderedTripleSet hq.1 hq.2
  have hh_uc : UniformContinuousOn h K := hK_comp.uniformContinuousOn_of_continuous hh_cont
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hh_uc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun q hq hdist ↦ ?_⟩
  obtain ⟨s₁, hs₁, hmax₁, hle₁⟩ := gapPairMax_attained hΔ_cont hp
  obtain ⟨s₂, hs₂, hmax₂, hle₂⟩ := gapPairMax_attained hΔ_cont hq
  have hd₁ : dist (q, s₁) (p, s₁) < δ := by simpa [Prod.dist_eq] using hdist
  have hd₂ : dist (p, s₂) (q, s₂) < δ := by simpa [Prod.dist_eq, dist_comm] using hdist
  have h1 := hδ (q, s₁) ⟨hq, hs₁⟩ (p, s₁) ⟨hp, hs₁⟩ hd₁
  have h2 := hδ (p, s₂) ⟨hp, hs₂⟩ (q, s₂) ⟨hq, hs₂⟩ hd₂
  rw [Real.dist_eq] at h1 h2 ⊢
  have h_upper : gapPairMax Δ q.1 q.2 - gapPairMax Δ p.1 p.2 < ε := by
    calc gapPairMax Δ q.1 q.2 - gapPairMax Δ p.1 p.2
        = h (q, s₂) - gapPairMax Δ p.1 p.2 := by rw [← hmax₂]
      _ ≤ h (q, s₂) - h (p, s₂) := sub_le_sub_left (hle₁ s₂ hs₂) _
      _ ≤ |h (p, s₂) - h (q, s₂)| := by rw [abs_sub_comm]; exact le_abs_self _
      _ < ε / 2 := h2
      _ < ε := half_lt_self hε
  have h_lower : gapPairMax Δ p.1 p.2 - gapPairMax Δ q.1 q.2 < ε := by
    calc gapPairMax Δ p.1 p.2 - gapPairMax Δ q.1 q.2
        = h (p, s₁) - gapPairMax Δ q.1 q.2 := by rw [← hmax₁]
      _ ≤ h (p, s₁) - h (q, s₁) := sub_le_sub_left (hle₂ s₁ hs₁) _
      _ ≤ |h (q, s₁) - h (p, s₁)| := by rw [abs_sub_comm]; exact le_abs_self _
      _ < ε / 2 := h1
      _ < ε := half_lt_self hε
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma gap_feasible_nonempty {c_min c_max d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d ≤ c_max - c_min) :
    {p ∈ orderedPairSet c_min c_max | d ≤ p.1 - p.2}.Nonempty := by
  refine ⟨(c_min + d, c_min), ⟨le_rfl, by linarith, by linarith⟩, by linarith⟩

private lemma isCompact_gap_feasible (c_min c_max d : ℝ) :
    IsCompact {p ∈ orderedPairSet c_min c_max | d ≤ p.1 - p.2} := by
  refine (isCompact_orderedPairSet c_min c_max).of_isClosed_subset
    ((isClosed_orderedPairSet c_min c_max).inter
      (isClosed_le continuous_const (continuous_fst.sub continuous_snd)))
    fun p hp ↦ hp.1

private lemma gapMinGain_attained {c_min c_max d : ℝ} {Δ : ℝ → ℝ → ℝ → ℝ}
    (hΔ_cont : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ Δ t.1 t.2.1 t.2.2)
      (orderedTripleSet c_min c_max))
    (hd0 : 0 ≤ d) (hd1 : d ≤ c_max - c_min) :
    ∃ p ∈ {p ∈ orderedPairSet c_min c_max | d ≤ p.1 - p.2},
      (1 / 2) * gapPairMax Δ p.1 p.2 = gapMinGain c_min c_max Δ d ∧
        ∀ q ∈ {q ∈ orderedPairSet c_min c_max | d ≤ q.1 - q.2},
          2 * gapMinGain c_min c_max Δ d ≤ gapPairMax Δ q.1 q.2 := by
  let S := {p ∈ orderedPairSet c_min c_max | d ≤ p.1 - p.2}
  have hS_ne : S.Nonempty := gap_feasible_nonempty hd0 hd1
  have hS_comp : IsCompact S := isCompact_gap_feasible c_min c_max d
  have hψ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ gapPairMax Δ p.1 p.2) S :=
    (continuousOn_gapPairMax hΔ_cont).mono fun _ hp ↦ hp.1
  obtain ⟨p, hp_mem, hp_min⟩ := hS_comp.exists_isMinOn hS_ne hψ_cont
  have hinf : gapPairMax Δ p.1 p.2 =
      sInf ((fun q : ℝ × ℝ ↦ gapPairMax Δ q.1 q.2) ''
        {p ∈ orderedPairSet c_min c_max | d ≤ p.1 - p.2}) := by
    refine le_antisymm ?_ ?_
    · exact le_csInf (hS_ne.image _) fun y ⟨q, hq, hy⟩ ↦ hy ▸ hp_min hq
    · exact csInf_le (hS_comp.image_of_continuousOn hψ_cont).bddBelow
        (Set.mem_image_of_mem _ hp_mem)
  refine ⟨p, hp_mem, ?_, fun q hq ↦ ?_⟩
  · rw [gapMinGain, hinf]
  · calc
      2 * gapMinGain c_min c_max Δ d
          = 2 * ((1 / 2) * gapPairMax Δ p.1 p.2) := by rw [gapMinGain, hinf]
      _ = gapPairMax Δ p.1 p.2 := by ring
      _ ≤ gapPairMax Δ q.1 q.2 := hp_min hq

/-- Non-decreasing monotonicity of `gapMinGain c_min c_max Δ` on `[0, c_max - c_min]`. -/
theorem monotoneOn_gapMinGain {c_min c_max : ℝ} {Δ : ℝ → ℝ → ℝ → ℝ}
    (hΔ_cont : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ Δ t.1 t.2.1 t.2.2)
      (orderedTripleSet c_min c_max)) :
    MonotoneOn (gapMinGain c_min c_max Δ) (Set.Icc 0 (c_max - c_min)) := by
  intro d₁ hd₁ d₂ hd₂ hd₁₂
  obtain ⟨p₂, hp₂, hval₂, _⟩ := gapMinGain_attained hΔ_cont hd₂.1 hd₂.2
  obtain ⟨_, _, _, hmin₁⟩ := gapMinGain_attained hΔ_cont hd₁.1 hd₁.2
  have hp₂_in_S₁ : p₂ ∈ {p ∈ orderedPairSet c_min c_max | d₁ ≤ p.1 - p.2} :=
    ⟨hp₂.1, hd₁₂.trans hp₂.2⟩
  linarith [hmin₁ p₂ hp₂_in_S₁, hval₂]

/-- Strict positivity of `gapMinGain c_min c_max Δ` on `(0, c_max - c_min]` whenever `Δ` attains
strictly positive values at some interior point of every nontrivial interval. -/
theorem gapMinGain_pos {c_min c_max : ℝ} {Δ : ℝ → ℝ → ℝ → ℝ}
    (hΔ_cont : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ Δ t.1 t.2.1 t.2.2)
      (orderedTripleSet c_min c_max))
    (hΔ_pos : ∀ a b : ℝ, c_min ≤ b → b < a → a ≤ c_max →
      ∃ c_tilde ∈ Set.Ioo b a, 0 < Δ a c_tilde b) :
    ∀ d ∈ Set.Ioc 0 (c_max - c_min), 0 < gapMinGain c_min c_max Δ d := by
  intro d hd
  obtain ⟨p, hp, hval, _⟩ := gapMinGain_attained hΔ_cont hd.1.le hd.2
  have hba : p.2 < p.1 := by linarith [hp.2, hd.1]
  obtain ⟨c_tilde, hc_tilde, hpos⟩ := hΔ_pos p.1 p.2 hp.1.1 hba hp.1.2.2
  let s : ℝ := (p.1 - c_tilde) / (p.1 - p.2)
  have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (sub_nonneg.mpr hc_tilde.2.le) (sub_pos.mpr hba).le, ?_⟩
    rw [div_le_one (sub_pos.mpr hba)]
    linarith [hc_tilde.1]
  have hcomb : (1 - s) * p.1 + s * p.2 = c_tilde := by
    have hne : p.1 - p.2 ≠ 0 := (sub_pos.mpr hba).ne'
    dsimp only [s]
    field_simp
    ring
  obtain ⟨_, _, _, hle⟩ := gapPairMax_attained hΔ_cont hp.1
  have hmax_pos : 0 < gapPairMax Δ p.1 p.2 := by
    have := hle s hs_mem
    rw [hcomb] at this
    exact lt_of_lt_of_le hpos this
  linarith

/-- Continuity of `gapMinGain c_min c_max Δ` on `[0, c_max - c_min]`. -/
theorem continuousOn_gapMinGain {c_min c_max : ℝ} {Δ : ℝ → ℝ → ℝ → ℝ}
    (hΔ_cont : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ Δ t.1 t.2.1 t.2.2)
      (orderedTripleSet c_min c_max)) :
    ContinuousOn (gapMinGain c_min c_max Δ) (Set.Icc 0 (c_max - c_min)) := by
  have hψ_uc : UniformContinuousOn (fun p : ℝ × ℝ ↦ gapPairMax Δ p.1 p.2)
      (orderedPairSet c_min c_max) :=
    (isCompact_orderedPairSet c_min c_max).uniformContinuousOn_of_continuous
      (continuousOn_gapPairMax hΔ_cont)
  rw [Metric.continuousOn_iff]
  intro d hd ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hψ_uc ε hε
  refine ⟨δ, hδ_pos, fun d' hd' hdd' ↦ ?_⟩
  have hstep : ∀ ⦃x y : ℝ⦄, x ∈ Set.Icc 0 (c_max - c_min) → y ∈ Set.Icc 0 (c_max - c_min) →
      x ≤ y → y - x < δ →
      gapMinGain c_min c_max Δ y - gapMinGain c_min c_max Δ x < ε := by
    intro x y hx hy hxy hdiff
    obtain ⟨p, hp, hval_x, _⟩ := gapMinGain_attained hΔ_cont hx.1 hx.2
    obtain ⟨_, _, _, hmin_y⟩ := gapMinGain_attained hΔ_cont hy.1 hy.2
    by_cases hpy : y ≤ p.1 - p.2
    · have hp_y : p ∈ {q ∈ orderedPairSet c_min c_max | y ≤ q.1 - q.2} := ⟨hp.1, hpy⟩
      have hle := hmin_y p hp_y
      linarith
    · have hgap_pos : 0 < y - (p.1 - p.2) := by linarith
      set gap := y - (p.1 - p.2)
      set t_a := min (c_max - p.1) gap
      set t_b := gap - t_a
      have hta0 : 0 ≤ t_a := le_min (sub_nonneg.mpr hp.1.2.2) hgap_pos.le
      have hta_le : t_a ≤ c_max - p.1 := min_le_left _ _
      have hta_gap : t_a ≤ gap := min_le_right _ _
      have htb0 : 0 ≤ t_b := sub_nonneg.mpr hta_gap
      have htb_le : t_b ≤ p.2 - c_min := by
        dsimp only [t_b, t_a, gap]
        rcases le_total (c_max - p.1) (y - (p.1 - p.2)) with hmin | hmin
        · rw [min_eq_left hmin]
          linarith [hy.2]
        · rw [min_eq_right hmin]
          linarith [hp.1.1]
      let q : ℝ × ℝ := (p.1 + t_a, p.2 - t_b)
      have hq_pair : q ∈ orderedPairSet c_min c_max :=
        ⟨by dsimp [q]; linarith, by dsimp [q]; linarith [hp.1.2.1], by dsimp [q]; linarith⟩
      have hq_diff : y ≤ q.1 - q.2 := by
        dsimp [q, t_b, gap]
        linarith
      have hq_y : q ∈ {r ∈ orderedPairSet c_min c_max | y ≤ r.1 - r.2} := ⟨hq_pair, hq_diff⟩
      have hdist_qp : dist q p < δ := by
        have h1 : dist q.1 p.1 = t_a := by simp [q, abs_of_nonneg hta0]
        have h2 : dist q.2 p.2 = t_b := by simp [q, abs_of_nonneg htb0]
        have hsum : t_a + t_b = y - (p.1 - p.2) := by simp [t_b, gap]
        have hle_sum : t_a + t_b ≤ y - x := by linarith [hp.2]
        have hdist_le : dist q p ≤ max t_a t_b := by rw [Prod.dist_eq, h1, h2]
        exact lt_of_le_of_lt (hdist_le.trans (max_le (by linarith) (by linarith))) hdiff
      have hψ := hδ q hq_pair p hp.1 hdist_qp
      rw [Real.dist_eq] at hψ
      have hdiff_y : gapMinGain c_min c_max Δ y - gapMinGain c_min c_max Δ x ≤
          (1 / 2) * (gapPairMax Δ q.1 q.2 - gapPairMax Δ p.1 p.2) := by
        linarith [hmin_y q hq_y, hval_x]
      linarith [(le_abs_self (gapPairMax Δ q.1 q.2 - gapPairMax Δ p.1 p.2)).trans_lt hψ]
  rw [Real.dist_eq] at hdd' ⊢
  rcases le_total d d' with hdd | hdd
  · have hmono := monotoneOn_gapMinGain hΔ_cont hd hd' hdd
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    exact hstep hd hd' hdd ((le_abs_self _).trans_lt hdd')
  · have hmono := monotoneOn_gapMinGain hΔ_cont hd' hd hdd
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmono)]
    exact hstep hd' hd hdd (by rw [abs_sub_comm] at hdd'; exact (le_abs_self _).trans_lt hdd')

/-- Extract an interior refinement point `c_tilde ∈ (b, a)` achieving at least
`2 * gapMinGain c_min c_max Δ (a - b)` when boundary values vanish. -/
theorem exists_midpoint_ge_two_mul_gapMinGain {c_min c_max : ℝ} {Δ : ℝ → ℝ → ℝ → ℝ}
    (hΔ_cont : ContinuousOn (fun t : ℝ × ℝ × ℝ ↦ Δ t.1 t.2.1 t.2.2)
      (orderedTripleSet c_min c_max))
    (hΔ_pos : ∀ a b : ℝ, c_min ≤ b → b < a → a ≤ c_max →
      ∃ c_tilde ∈ Set.Ioo b a, 0 < Δ a c_tilde b)
    (hzero_l : ∀ a b : ℝ, c_min ≤ b → b < a → a ≤ c_max → Δ a b b = 0)
    (hzero_r : ∀ a b : ℝ, c_min ≤ b → b < a → a ≤ c_max → Δ a a b = 0)
    {a b : ℝ} (hb : c_min ≤ b) (hba : b < a) (ha : a ≤ c_max) :
    ∃ c_tilde ∈ Set.Ioo b a, 2 * gapMinGain c_min c_max Δ (a - b) ≤ Δ a c_tilde b := by
  have hp : (a, b) ∈ orderedPairSet c_min c_max := ⟨hb, hba.le, ha⟩
  obtain ⟨s, hs_mem, hmax, _⟩ := gapPairMax_attained hΔ_cont hp
  let c_tilde : ℝ := (1 - s) * a + s * b
  have hd_mem : a - b ∈ Set.Ioc 0 (c_max - c_min) := ⟨sub_pos.mpr hba, by linarith⟩
  obtain ⟨_, _, _, hmin_all⟩ := gapMinGain_attained hΔ_cont hd_mem.1.le hd_mem.2
  have hmin_le := hmin_all (a, b) ⟨hp, le_rfl⟩
  have hgain_pos : 0 < 2 * gapMinGain c_min c_max Δ (a - b) := by
    linarith [gapMinGain_pos hΔ_cont hΔ_pos (a - b) hd_mem]
  have hΔ_pos' : 0 < Δ a c_tilde b := lt_of_lt_of_le hgain_pos (hmin_le.trans hmax.symm.le)
  have hs0 : 0 < s := by
    by_contra hs0'
    have hse0 : s = 0 := le_antisymm (le_of_not_gt hs0') hs_mem.1
    have hc_eq : c_tilde = a := by simp [c_tilde, hse0]
    rw [hc_eq, hzero_r a b hb hba ha] at hΔ_pos'
    exact lt_irrefl 0 hΔ_pos'
  have hs1 : s < 1 := by
    by_contra hs1'
    have hse1 : s = 1 := le_antisymm hs_mem.2 (le_of_not_gt hs1')
    have hc_eq : c_tilde = b := by simp [c_tilde, hse1]
    rw [hc_eq, hzero_l a b hb hba ha] at hΔ_pos'
    exact lt_irrefl 0 hΔ_pos'
  have hmem : c_tilde ∈ Set.Ioo b a :=
    ⟨by dsimp [c_tilde]; nlinarith, by dsimp [c_tilde]; nlinarith⟩
  exact ⟨c_tilde, hmem, hmin_le.trans hmax.symm.le⟩

/-! ### 3. Abstract Lemma `\ref{lm3}`: partition mesh convergence -/

/-- If optimal $n$-configurations exist for all $n \ge 1$ and satisfy a strict volume-gain step
with a positive non-decreasing modulus `φ`, then their partition meshes converge to `0`. -/
theorem partitionMesh_tendsto_zero_of_gain {c_min c_max : ℝ} (hc : c_min < c_max)
    {vf vb : ℝ → ℝ → ℝ}
    (cfg : ∀ n : ℕ, 1 ≤ n → SlugConfig c_min c_max n)
    (hopt : ∀ n (hn : 1 ≤ n), IsOptimalConfig vf vb (cfg n hn))
    {φ : ℝ → ℝ}
    (hφ_pos : ∀ d ∈ Set.Ioc 0 (c_max - c_min), 0 < φ d)
    (hφ_mono : MonotoneOn φ (Set.Ioc 0 (c_max - c_min)))
    (hstep : ∀ n : ℕ, 1 ≤ n → ∀ cfg' : SlugConfig c_min c_max n,
      IsOptimalConfig vf vb cfg' →
      ∃ cfg'' : SlugConfig c_min c_max (n + 1),
        NoBreakthrough vf vb cfg'' ∧
          cfg''.polymerVolume < cfg'.polymerVolume - φ cfg'.partition.partitionMesh) :
    Tendsto (fun n : ℕ ↦ (cfg (n + 1) (Nat.succ_pos n)).partition.partitionMesh) atTop (𝓝 0) := by
  let V : ℕ → ℝ := fun n ↦ (cfg (n + 1) (Nat.succ_pos n)).polymerVolume
  let δ : ℕ → ℝ := fun n ↦ (cfg (n + 1) (Nat.succ_pos n)).partition.partitionMesh
  have hstep_V : ∀ n : ℕ, V (n + 1) < V n - φ (δ n) := by
    intro n
    obtain ⟨cfg'', hnb'', hvol''⟩ :=
      hstep (n + 1) (Nat.succ_pos n) (cfg (n + 1) (Nat.succ_pos n)) (hopt (n + 1) (Nat.succ_pos n))
    have hopt_le := (hopt (n + 2) (Nat.succ_pos _)).2 cfg'' hnb''
    exact lt_of_le_of_lt hopt_le hvol''
  have hδ_mem : ∀ n : ℕ, δ n ∈ Set.Ioc 0 (c_max - c_min) := fun n ↦
    ⟨(cfg (n + 1) (Nat.succ_pos n)).partition.partitionMesh_pos (Nat.succ_pos n),
      (cfg (n + 1) (Nat.succ_pos n)).partition.partitionMesh_le (Nat.succ_pos n)⟩
  have hV_anti : Antitone V := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hφ0 := hφ_pos (δ n) (hδ_mem n)
    linarith [hstep_V n]
  have hV_bdd : BddBelow (Set.range V) :=
    ⟨c_min, by rintro _ ⟨n, rfl⟩; exact (cfg (n + 1) (Nat.succ_pos n)).c_min_le_polymerVolume⟩
  have hV_lim : Tendsto V atTop (𝓝 (⨅ n : ℕ, V n)) := tendsto_atTop_ciInf hV_anti hV_bdd
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ (hδ_mem n).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hno
  push Not at hno
  let ε' : ℝ := min (ε / 2) (c_max - c_min)
  have hε'_mem : ε' ∈ Set.Ioc 0 (c_max - c_min) :=
    ⟨lt_min (half_pos hε) (sub_pos.mpr hc), min_le_right _ _⟩
  have hφ_eps_pos : 0 < φ ε' := hφ_pos ε' hε'_mem
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hV_lim (φ ε') hφ_eps_pos
  obtain ⟨n, hnN, hdn⟩ := hno N
  have hε'_le_δ : ε' ≤ δ n := by
    have habs : ε ≤ δ n := by
      rwa [Real.dist_eq, sub_zero, abs_of_pos (hδ_pos n)] at hdn
    exact (min_le_left _ _).trans (by linarith)
  have hφ_le := hφ_mono hε'_mem (hδ_mem n) hε'_le_δ
  have hVN := hN n hnN
  rw [Real.dist_eq] at hVN
  have hV_above : V n - (⨅ k : ℕ, V k) < φ ε' := (le_abs_self _).trans_lt hVN
  have hV_succ_ge : (⨅ k : ℕ, V k) ≤ V (n + 1) := ciInf_le hV_bdd (n + 1)
  linarith [hstep_V n]

/-! ### 4. Polymer mass gain and dominated convergence (`05-NumericalSolution.tex`) -/

/-- Relative polymer mass gain $\eta = (V_1 - V) / V_1$ compared to a single-slug configuration
(`05-NumericalSolution.tex`, line 10). -/
noncomputable def polymerGain (V₁ V : ℝ) : ℝ :=
  (V₁ - V) / V₁

/-- Definitional unfolding of `polymerGain`. -/
theorem polymerGain_def (V₁ V : ℝ) : polymerGain V₁ V = (V₁ - V) / V₁ := rfl

/-- Limiting total polymer volume $\int_{c_{\min}}^{c_{\max}} \mathcal{T}^\infty(c)\,dc + c_{\min}$
(`05-NumericalSolution.tex`, lines 14–16). -/
noncomputable def limitingPolymerVolume (m : ℝ → ℝ) (c_min c_max β : ℝ) : ℝ :=
  (∫ c in c_min..c_max, limitingProfile m c_max β c) + c_min

/-- Definitional unfolding of `limitingPolymerVolume`. -/
theorem limitingPolymerVolume_def (m : ℝ → ℝ) (c_min c_max β : ℝ) :
    limitingPolymerVolume m c_min c_max β =
      (∫ c in c_min..c_max, limitingProfile m c_max β c) + c_min := rfl

/-- Limiting relative polymer mass gain $\eta_\infty = (V_1 - V^\infty) / V_1$
(`05-NumericalSolution.tex`, lines 10–16). -/
noncomputable def limitingPolymerGain (m : ℝ → ℝ) (c_min c_max β V₁ : ℝ) : ℝ :=
  polymerGain V₁ (limitingPolymerVolume m c_min c_max β)

/-- Definitional unfolding of `limitingPolymerGain`. -/
theorem limitingPolymerGain_def (m : ℝ → ℝ) (c_min c_max β V₁ : ℝ) :
    limitingPolymerGain m c_min c_max β V₁ =
      polymerGain V₁ (limitingPolymerVolume m c_min c_max β) := rfl

private lemma measurable_injectionProfile {c_min c_max : ℝ} {n : ℕ}
    (cfg : SlugConfig c_min c_max n) : Measurable cfg.injectionProfile := by
  have heq : cfg.injectionProfile = fun c : ℝ ↦
      (∑ j : Fin n,
        (Set.Ico (cfg.partition.c j.succ) (cfg.partition.c j.castSucc)).indicator
          (fun _ ↦ cfg.cumulTime (j.val + 1)) c) +
      ({c_max} : Set ℝ).indicator (fun _ ↦ if 0 < n then cfg.cumulTime 1 else 0) c := by
    ext c
    rw [cfg.injectionProfile_def]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Set.indicator, Set.mem_Ico]
    · by_cases hn : 0 < n <;> by_cases hc : c = c_max <;>
        simp [Set.indicator, hn, hc]
  rw [heq]
  refine Measurable.add ?_ ?_
  · refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    exact measurable_const.indicator measurableSet_Ico
  · exact measurable_const.indicator (measurableSet_singleton c_max)

/-- If optimal injection profiles $\mathcal{T}^n$ converge pointwise on $[c_{\min}, c_{\max}]$ to
$T_\infty$, then the corresponding optimal polymer volumes converge to
$\int_{c_{\min}}^{c_{\max}} T_\infty(c)\,dc + c_{\min}$. -/
theorem tendsto_polymerVolume_of_tendsto {c_min c_max : ℝ} (hc : c_min < c_max)
    {T_inf : ℝ → ℝ} {m : ℕ → ℕ} (hm : ∀ n : ℕ, 1 ≤ m n)
    (cfg : ∀ n : ℕ, SlugConfig c_min c_max (m n))
    (hlim : ∀ c ∈ Set.Icc c_min c_max,
      Tendsto (fun n : ℕ ↦ (cfg n).injectionProfile c) atTop (𝓝 (T_inf c))) :
    Tendsto (fun n : ℕ ↦ (cfg n).polymerVolume) atTop
      (𝓝 ((∫ c in c_min..c_max, T_inf c) + c_min)) := by
  have hint : Tendsto (fun n : ℕ ↦ ∫ c in c_min..c_max, (cfg n).injectionProfile c) atTop
      (𝓝 (∫ c in c_min..c_max, T_inf c)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun n ↦ (measurable_injectionProfile (cfg n)).aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun c _ ↦ ?_)
      intervalIntegrable_const
      (Eventually.of_forall fun c hc_uIoc ↦ hlim c ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg ((cfg n).injectionProfile_nonneg c)]
      exact (cfg n).injectionProfile_le_one c
    · rw [Set.uIoc_of_le hc.le] at hc_uIoc
      exact ⟨hc_uIoc.1.le, hc_uIoc.2⟩
  have hvol_eq : (fun n : ℕ ↦ (cfg n).polymerVolume) =
      fun n : ℕ ↦ (∫ c in c_min..c_max, (cfg n).injectionProfile c) + c_min :=
    funext fun n ↦ (cfg n).polymerVolume_eq_integral_add (hm n)
  rw [hvol_eq]
  exact hint.add tendsto_const_nhds

/-- Limiting convergence of the relative polymer mass gain $\eta_n = (V_1 - V_n) / V_1$. -/
theorem tendsto_polymerGain_of_tendsto {c_min c_max V₁ : ℝ} (hc : c_min < c_max)
    {T_inf : ℝ → ℝ} {m : ℕ → ℕ} (hm : ∀ n : ℕ, 1 ≤ m n)
    (cfg : ∀ n : ℕ, SlugConfig c_min c_max (m n))
    (hlim : ∀ c ∈ Set.Icc c_min c_max,
      Tendsto (fun n : ℕ ↦ (cfg n).injectionProfile c) atTop (𝓝 (T_inf c))) :
    Tendsto (fun n : ℕ ↦ polymerGain V₁ (cfg n).polymerVolume) atTop
      (𝓝 (polymerGain V₁ ((∫ c in c_min..c_max, T_inf c) + c_min))) := by
  simpa only [polymerGain] using
    (tendsto_const_nhds.sub (tendsto_polymerVolume_of_tendsto hc hm cfg hlim)).div_const V₁

end Papers.arxiv_2012_03114
