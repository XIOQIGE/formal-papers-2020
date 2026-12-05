module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongxin Li, Bo Sun, Yue Chen, Zixin Ye,
   Steven H. Low, Adam Wierman, "Learning-Based Predictive Control via Real-Time Aggregate
   Flexibility", arXiv:2012.11261 (updated 2022-05-31), https://arxiv.org/abs/2012.11261, DOI:
   https://doi.org/10.1109/TSG.2021.3094719. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2012_11261.MaxEntropyFeedback

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Penalized Predictive Control: Unconstrained Equivalence, Feasibility, and Optimality

Formalizes the penalized predictive control (PPC) theory driven by maximum entropy feedback (MEF):
the unconstrained penalty equivalence of Lemma 3, the recursive feasibility guarantee of
Corollary V.1, and the tuning-parameter optimality analysis of Theorem V.1 together with the exact
first-order sign condition characterizing existence of positive PPC tuning parameters.

## Main declarations

- Part A (Lemma 3, unconstrained MEF-penalized equivalence):
  `mefDensity_pos_of_mem_positiveCore`, `mem_positiveCore_iff_mefDensity_pos`,
  `penalizedTotalObj_of_mem_positiveCore`, `penalizedTotalObj_of_not_mem_positiveCore`,
  `lemma_connection_inf_positiveCore`, `lemma_connection_isMinOn_positiveCore`,
  `positiveCore_eq_self_of_isOpen`, `lemma_connection_of_eq_positiveCore`,
  `lemma_connection_of_isOpen`, `lemma_connection_inf_of_dense`.
- Part B (Corollary V.1, PPC feasibility):
  `exists_mefDensity_pos`, `mem_positiveCore_of_isPPCTrajectory`, `corollary_feasibility`,
  `corollary_feasibility_of_volume_lt_top`.
- Part C (Theorem V.1, PPC optimality and exact sign characterization):
  `isStrictMinOn_iff_deriv_eq_zero`, `isMinOn_iff_deriv_eq_zero`,
  `costToGoReal_eq_suffix_sum_of_isMinOn`, `isMinOn_cost_add_costToGoReal`,
  `deriv_cost_add_deriv_costToGoReal_eq_zero`, `ppcStageObj_eq_of_mem_posVolSlice`,
  `ppcStageObj_eq_top_of_not_mem_posVolSlice`, `ppcStageObj_unique_min_iff_deriv_eq_zero`,
  `ppcStageObj_unique_min_of_deriv_eq_zero`, `ppcStageObj_last_min_iff`,
  `ppcStageObj_last_unique_min`, `thm_optimality`, `exists_pos_ppc_tuning_iff`.

## Source correspondence

Formalizes `bare_jrnl.tex` (`arXiv:2012.11261`), Section V and
Appendices D–F:
- Lemma 3 (`lemma:connection`, `eq:unconstrained`, L1449–1456; Appendix E `app:proof_connection`,
  L1974–2001),
- Corollary V.1 (`corollary:feasibility`, `eq:PPC`, `alg:PPC`, L1469–1504; Appendix D, L1966–1970),
- Assumption 2 (`ass:2`, L1530–1533), eq. (19) (`eq:sc1`, L1885–1890), and Theorem V.1
  (`thm:optimality`, L1537–1540; Appendix F `app:proof_optimality`, L2003–2051).

## Formalization notes

1. In Lemma 3 (`lemma:connection`), the unconstrained MEF-penalized objective equals the constrained
   offline problem over `positiveCore S` (differing from `S` by a null set); equality with the
   infimum over all of `S` holds under openness (`lemma_connection_of_isOpen`) or density of
   `positiveCore S` with continuous costs (`lemma_connection_inf_of_dense`).
2. In Theorem V.1 (`thm:optimality`), existence of strictly positive tuning parameters `b_t > 0`
   requires the first-order sign alignment `deriv f_t (uStar t) / deriv g_t (uStar t) > 0` (or
   both derivatives zero) at non-terminal steps, which `exists_pos_ppc_tuning_iff` shows is both
   necessary and sufficient; at the terminal step `t + 1 = T`, `g_T` is constant on the feasible
   slice and optimality holds for every `b_T > 0`. See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2012_11261

open MeasureTheory ENNReal Filter
open scoped Topology

public section

/-! ### Internal `EReal` and terminal-slice utilities -/

private lemma ereal_finset_sum_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, ((f i : ℝ) : EReal) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

private lemma ereal_finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (h : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.mpr
      ⟨h a (Finset.mem_insert_self a s), ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩

private noncomputable def erealAddOrderIso (K : ℝ) : EReal ≃o EReal where
  toFun x := x + (K : EReal)
  invFun x := x + ((-K : ℝ) : EReal)
  left_inv x := by
    cases x with
    | bot => simp
    | top => simp
    | coe r => dsimp only; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  right_inv x := by
    cases x with
    | bot => simp
    | top => simp
    | coe r => dsimp only; rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
  map_rel_iff' := by
    intro a b
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
    change a + (K : EReal) ≤ b + (K : EReal) at h
    cases a <;> cases b <;>
      simp only [EReal.bot_add, EReal.top_add_coe, ← EReal.coe_add, EReal.coe_le_coe_iff,
        le_refl, bot_le, le_top, top_le_iff, le_bot_iff] at h ⊢
    all_goals first | exact absurd h (EReal.coe_ne_top _) | exact absurd h (EReal.coe_ne_bot _) |
      exact absurd h top_ne_bot | linarith

private lemma subsequentSet_last_eq_univ_of_nonempty {T : ℕ} {S : Set (Fin T → ℝ)} {t : Fin T}
    (ht : t.1 + 1 = T) {x : Fin (t.1 + 1) → ℝ}
    (hne : (subsequentSet S (t.1 + 1) t.2 x).Nonempty) :
    subsequentSet S (t.1 + 1) t.2 x = Set.univ := by
  have hempty : IsEmpty (Fin (T - (t.1 + 1))) := by rw [ht, Nat.sub_self]; infer_instance
  rcases hne with ⟨w₀, hw₀⟩
  ext w
  simp only [Set.mem_univ, iff_true]
  rwa [Subsingleton.elim w w₀]

private lemma volume_subsequentSet_last_of_nonempty {T : ℕ} {S : Set (Fin T → ℝ)} {t : Fin T}
    (ht : t.1 + 1 = T) {x : Fin (t.1 + 1) → ℝ}
    (hne : (subsequentSet S (t.1 + 1) t.2 x).Nonempty) :
    volume (subsequentSet S (t.1 + 1) t.2 x) = 1 := by
  rw [subsequentSet_last_eq_univ_of_nonempty ht hne]
  have hpi : (Set.univ : Set (Fin (T - (t.1 + 1)) → ℝ)) = Set.univ.pi fun _ ↦ Set.univ := by
    ext; simp
  rw [hpi, volume_pi_pi]
  have hempty : IsEmpty (Fin (T - (t.1 + 1))) := by rw [ht, Nat.sub_self]; infer_instance
  exact Finset.prod_eq_one fun i _ ↦ (hempty.false i).elim

private lemma volume_subsequentSet_last_of_not_nonempty {T : ℕ} {S : Set (Fin T → ℝ)} {t : Fin T}
    {x : Fin (t.1 + 1) → ℝ} (hne : ¬ (subsequentSet S (t.1 + 1) t.2 x).Nonempty) :
    volume (subsequentSet S (t.1 + 1) t.2 x) = 0 := by
  rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]

private lemma measurable_volume_subsequentSet_snoc_slice {T : ℕ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (t : Fin T) (uPrev : Fin t.1 → ℝ) :
    Measurable (fun u : ℝ ↦ volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))) := by
  have hfun : (fun u : ℝ ↦ volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))) =
      (fun x ↦ volume (subsequentSet S (t.1 + 1) t.2 x)) ∘
        (prefixStepEquiv (α := ℝ) t.1).symm ∘ Prod.mk uPrev :=
    funext fun u ↦ by simp [prefixStepEquiv_symm_apply]
  rw [hfun]
  exact (measurable_volume_subsequentSet hS (t.1 + 1) t.2).comp
    ((prefixStepEquiv (α := ℝ) t.1).symm.measurable.comp (measurable_const.prodMk measurable_id))

private lemma continuous_joinVec_snd {T : ℕ} (k : ℕ) (hk : k ≤ T) (uPrev : Fin k → ℝ) :
    Continuous (fun v : Fin (T - k) → ℝ ↦ joinVec k hk (uPrev, v)) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i.1 < k
  · have hfun : (fun v : Fin (T - k) → ℝ ↦ joinVec k hk (uPrev, v) i) = fun _ ↦ uPrev ⟨i.1, hi⟩ :=
      funext fun v ↦ joinVec_apply_lt k hk uPrev v hi
    rw [hfun]; exact continuous_const
  · have hfun : (fun v : Fin (T - k) → ℝ ↦ joinVec k hk (uPrev, v) i) =
        fun v ↦ v ⟨i.1 - k, by omega⟩ :=
      funext fun v ↦ joinVec_apply_ge k hk uPrev v (Nat.le_of_not_lt hi)
    rw [hfun]; exact continuous_apply _

/-! ### Part A: Lemma 3 (`lemma:connection`, `app:proof_connection`) -/

/-- Along any trajectory `u ∈ positiveCore S`, every MEF conditional density factor is strictly
positive. -/
theorem mefDensity_pos_of_mem_positiveCore {T : ℕ} {S : Set (Fin T → ℝ)} {u : Fin T → ℝ}
    (hu : u ∈ positiveCore S) (t : Fin T) :
    0 < mefDensity S t (prefixVec t.1 t.2.le u) (u t) := by
  rcases mem_positiveCore_iff.mp hu with ⟨huS, hcore⟩
  have ht := hcore t
  rw [mefDensity_of_pos_ne_top ht.1 ht.2 (u t), snoc_prefixVec_apply]
  refine div_pos ?_ (ENNReal.toReal_pos ht.1.ne' ht.2)
  by_cases hlt : t.1 + 1 < T
  · have ht' := hcore ⟨t.1 + 1, hlt⟩
    exact ENNReal.toReal_pos ht'.1.ne' ht'.2
  · have hEq : t.1 + 1 = T := by omega
    have hne : (subsequentSet S (t.1 + 1) t.2 (prefixVec (t.1 + 1) t.2 u)).Nonempty :=
      ⟨suffixVec (t.1 + 1) t.2 u, by
        rw [mem_subsequentSet_iff, joinVec_prefixVec_suffixVec]; exact huS⟩
    rw [volume_subsequentSet_last_of_nonempty hEq hne, ENNReal.toReal_one]
    exact zero_lt_one

/-- For `0 < T`, membership in `positiveCore S` is equivalent to strict positivity of all MEF
conditional density factors along the trajectory. -/
theorem mem_positiveCore_iff_mefDensity_pos {T : ℕ} (hT : 0 < T) {S : Set (Fin T → ℝ)}
    {u : Fin T → ℝ} :
    u ∈ positiveCore S ↔ ∀ t : Fin T, 0 < mefDensity S t (prefixVec t.1 t.2.le u) (u t) :=
  ⟨mefDensity_pos_of_mem_positiveCore, mem_positiveCore_of_mefDensity_pos hT⟩

/-- On `positiveCore S`, the MEF-penalized total objective equals the offline cumulative cost plus
the trajectory-independent constant `β * log (volume.real S)`. -/
theorem penalizedTotalObj_of_mem_positiveCore {T : ℕ} (hT : 0 < T) (c : Fin T → ℝ → ℝ) (β : ℝ)
    {S : Set (Fin T → ℝ)} {u : Fin T → ℝ} (hu : u ∈ positiveCore S) :
    penalizedTotalObj c β S u =
      ((∑ t : Fin T, c t (u t) + β * Real.log (volume.real S) : ℝ) : EReal) := by
  have hmef_pos : ∀ t : Fin T, 0 < mefDensity S t (prefixVec t.1 t.2.le u) (u t) :=
    mefDensity_pos_of_mem_positiveCore hu
  rw [penalizedTotalObj_def]
  have hsum : ∑ t : Fin T,
      ppcStageObj (c t) β (mefDensity S t (prefixVec t.1 t.2.le u)) (u t) =
      ∑ t : Fin T, ((c t (u t) - β * Real.log (mefDensity S t (prefixVec t.1 t.2.le u) (u t)) :
        ℝ) : EReal) :=
    Finset.sum_congr rfl fun t _ ↦ ppcStageObj_of_pos (hmef_pos t)
  rw [hsum, ereal_finset_sum_coe]
  congr 1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Real.log_prod fun t _ ↦ (hmef_pos t).ne', ← jointDensity_def,
    jointDensity_mefDensity_of_mem_positiveCore hT hu, Real.log_inv]
  ring

/-- Outside `positiveCore S`, for any `β > 0`, the MEF-penalized total objective evaluates to
`⊤`. -/
theorem penalizedTotalObj_of_not_mem_positiveCore {T : ℕ} (hT : 0 < T) (c : Fin T → ℝ → ℝ)
    {β : ℝ} (hβ : 0 < β) {S : Set (Fin T → ℝ)} {u : Fin T → ℝ} (hu : u ∉ positiveCore S) :
    penalizedTotalObj c β S u = ⊤ := by
  have hex : ∃ t : Fin T, mefDensity S t (prefixVec t.1 t.2.le u) (u t) ≤ 0 := by
    by_contra hall
    push Not at hall
    exact hu (mem_positiveCore_of_mefDensity_pos hT hall)
  rcases hex with ⟨t₀, ht₀⟩
  rw [penalizedTotalObj_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
    ppcStageObj_of_nonpos hβ ht₀]
  exact EReal.top_add_of_ne_bot (ereal_finset_sum_ne_bot _ fun t _ ↦ ppcStageObj_ne_bot hβ.le)

/-- Infimum equivalence on `positiveCore S`: for any `β > 0`, the unconstrained infimum of the
MEF-penalized total objective over `U^T` equals the constrained infimum of cumulative cost over
`positiveCore S` shifted by `β * log (volume.real S)`. -/
theorem lemma_connection_inf_positiveCore {T : ℕ} (hT : 0 < T) {U : Set ℝ}
    (c : Fin T → ℝ → ℝ) {β : ℝ} (hβ : 0 < β) {S : Set (Fin T → ℝ)}
    (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U) :
    ⨅ u ∈ Set.univ.pi (fun _ : Fin T ↦ U), penalizedTotalObj c β S u =
      (⨅ u ∈ positiveCore S, ((∑ t : Fin T, c t (u t) : ℝ) : EReal)) +
        ((β * Real.log (volume.real S) : ℝ) : EReal) := by
  have hred : ⨅ u ∈ Set.univ.pi (fun _ : Fin T ↦ U), penalizedTotalObj c β S u =
      ⨅ u ∈ positiveCore S, penalizedTotalObj c β S u := by
    refine le_antisymm (le_iInf₂ fun u hu ↦ iInf₂_le u (hSU (positiveCore_subset S hu)))
      (le_iInf₂ fun u _ ↦ ?_)
    by_cases hu : u ∈ positiveCore S
    · exact iInf₂_le u hu
    · rw [penalizedTotalObj_of_not_mem_positiveCore hT c hβ hu]; exact le_top
  rw [hred]
  let e : EReal ≃o EReal := erealAddOrderIso (β * Real.log (volume.real S))
  have he : ∀ x : EReal, e x = x + ((β * Real.log (volume.real S) : ℝ) : EReal) := fun _ ↦ rfl
  rw [← he, OrderIso.map_iInf e]
  refine iInf_congr fun u ↦ ?_
  rw [OrderIso.map_iInf e]
  refine iInf_congr fun hu ↦ ?_
  rw [penalizedTotalObj_of_mem_positiveCore hT c β hu, EReal.coe_add, he]

/-- Minimizer equivalence on `positiveCore S`: for any `β > 0`, when `positiveCore S` is nonempty,
unconstrained minimizers of the MEF-penalized total objective on `U^T` coincide exactly with
constrained minimizers of cumulative cost on `positiveCore S`. -/
theorem lemma_connection_isMinOn_positiveCore {T : ℕ} (hT : 0 < T) {U : Set ℝ}
    (c : Fin T → ℝ → ℝ) {β : ℝ} (hβ : 0 < β) {S : Set (Fin T → ℝ)}
    (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U) (hne : (positiveCore S).Nonempty)
    (u : Fin T → ℝ) :
    (u ∈ Set.univ.pi (fun _ : Fin T ↦ U) ∧
        IsMinOn (penalizedTotalObj c β S) (Set.univ.pi fun _ : Fin T ↦ U) u) ↔
      (u ∈ positiveCore S ∧
        IsMinOn (fun v ↦ ∑ t : Fin T, c t (v t)) (positiveCore S) u) := by
  constructor
  · rintro ⟨_, hmin⟩
    have huCore : u ∈ positiveCore S := by
      by_contra hnot
      rcases hne with ⟨w, hw⟩
      have hle := isMinOn_iff.mp hmin w (hSU (positiveCore_subset S hw))
      rw [penalizedTotalObj_of_not_mem_positiveCore hT c hβ hnot,
        penalizedTotalObj_of_mem_positiveCore hT c β hw] at hle
      exact not_lt_of_ge hle (EReal.coe_lt_top _)
    refine ⟨huCore, isMinOn_iff.mpr fun v hv ↦ ?_⟩
    have hle := isMinOn_iff.mp hmin v (hSU (positiveCore_subset S hv))
    rw [penalizedTotalObj_of_mem_positiveCore hT c β huCore,
      penalizedTotalObj_of_mem_positiveCore hT c β hv, EReal.coe_le_coe_iff] at hle
    linarith
  · rintro ⟨huCore, hmin⟩
    refine ⟨hSU (positiveCore_subset S huCore), isMinOn_iff.mpr fun v _ ↦ ?_⟩
    by_cases hv : v ∈ positiveCore S
    · rw [penalizedTotalObj_of_mem_positiveCore hT c β huCore,
        penalizedTotalObj_of_mem_positiveCore hT c β hv, EReal.coe_le_coe_iff]
      exact add_le_add (isMinOn_iff.mp hmin v hv) le_rfl
    · rw [penalizedTotalObj_of_not_mem_positiveCore hT c hβ hv]; exact le_top

/-- Any open feasible set `S ⊆ U^T` with `volume U < ⊤` coincides with its positive core. -/
theorem positiveCore_eq_self_of_isOpen {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hS : IsOpen S) (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U) (hUtop : volume U ≠ ⊤) :
    positiveCore S = S := by
  refine Set.Subset.antisymm (positiveCore_subset S) fun u huS ↦ mem_positiveCore_iff.mpr ⟨huS, ?_⟩
  intro t
  have hopen : IsOpen (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)) := by
    have hpre : subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u) =
        (fun v : Fin (T - t.1) → ℝ ↦ joinVec t.1 t.2.le (prefixVec t.1 t.2.le u, v)) ⁻¹' S := by
      ext v; simp [mem_subsequentSet_iff]
    rw [hpre]
    exact hS.preimage (continuous_joinVec_snd t.1 t.2.le (prefixVec t.1 t.2.le u))
  have hne : (subsequentSet S t.1 t.2.le (prefixVec t.1 t.2.le u)).Nonempty :=
    ⟨suffixVec t.1 t.2.le u, by
      rw [mem_subsequentSet_iff, joinVec_prefixVec_suffixVec]; exact huS⟩
  exact ⟨hopen.measure_pos volume hne, ne_top_of_le_ne_top (ENNReal.pow_ne_top hUtop)
    (volume_subsequentSet_le_pow hSU t.1 t.2.le (prefixVec t.1 t.2.le u))⟩

/-- Exact equivalence when `positiveCore S = S`: for any `β > 0`, both the optimal value (up to
`β * log (volume.real S)`) and the set of minimizers of the unconstrained MEF-penalized problem
match the constrained offline problem on `S`. -/
theorem lemma_connection_of_eq_positiveCore {T : ℕ} (hT : 0 < T) {U : Set ℝ}
    (c : Fin T → ℝ → ℝ) {β : ℝ} (hβ : 0 < β) {S : Set (Fin T → ℝ)}
    (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U) (hcore : positiveCore S = S)
    (hne : S.Nonempty) :
    (⨅ u ∈ Set.univ.pi (fun _ : Fin T ↦ U), penalizedTotalObj c β S u =
      (⨅ u ∈ S, ((∑ t : Fin T, c t (u t) : ℝ) : EReal)) +
        ((β * Real.log (volume.real S) : ℝ) : EReal)) ∧
    (∀ u : Fin T → ℝ,
      (u ∈ Set.univ.pi (fun _ : Fin T ↦ U) ∧
          IsMinOn (penalizedTotalObj c β S) (Set.univ.pi fun _ : Fin T ↦ U) u) ↔
        (u ∈ S ∧ IsMinOn (fun v ↦ ∑ t : Fin T, c t (v t)) S u)) := by
  refine ⟨?_, fun u ↦ ?_⟩
  · simpa [hcore] using lemma_connection_inf_positiveCore hT c hβ hSU
  · simpa [hcore] using lemma_connection_isMinOn_positiveCore hT c hβ hSU (hcore.symm ▸ hne) u

/-- Open feasible set specialization: for any `β > 0` and nonempty open feasible set `S ⊆ U^T`
with `volume U < ⊤`, the unconstrained MEF-penalized problem is equivalent in both optimal value
and minimizers to the constrained offline problem on `S`. -/
theorem lemma_connection_of_isOpen {T : ℕ} (hT : 0 < T) {U : Set ℝ}
    (c : Fin T → ℝ → ℝ) {β : ℝ} (hβ : 0 < β) {S : Set (Fin T → ℝ)}
    (hS : IsOpen S) (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U)
    (hUtop : volume U ≠ ⊤) (hne : S.Nonempty) :
    (⨅ u ∈ Set.univ.pi (fun _ : Fin T ↦ U), penalizedTotalObj c β S u =
      (⨅ u ∈ S, ((∑ t : Fin T, c t (u t) : ℝ) : EReal)) +
        ((β * Real.log (volume.real S) : ℝ) : EReal)) ∧
    (∀ u : Fin T → ℝ,
      (u ∈ Set.univ.pi (fun _ : Fin T ↦ U) ∧
          IsMinOn (penalizedTotalObj c β S) (Set.univ.pi fun _ : Fin T ↦ U) u) ↔
        (u ∈ S ∧ IsMinOn (fun v ↦ ∑ t : Fin T, c t (v t)) S u)) :=
  lemma_connection_of_eq_positiveCore hT c hβ hSU (positiveCore_eq_self_of_isOpen hS hSU hUtop) hne

/-- Dense core with continuous costs: for any `β > 0`, when `positiveCore S` is dense in `S` and
each stage cost `c t` is continuous on `U`, the infimum of the unconstrained MEF-penalized
objective equals the constrained infimum over all of `S` plus `β * log (volume.real S)`. -/
theorem lemma_connection_inf_of_dense {T : ℕ} (hT : 0 < T) {U : Set ℝ}
    {c : Fin T → ℝ → ℝ} {β : ℝ} (hβ : 0 < β) {S : Set (Fin T → ℝ)}
    (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U) (hdense : S ⊆ closure (positiveCore S))
    (hc : ∀ t : Fin T, ContinuousOn (c t) U) :
    ⨅ u ∈ Set.univ.pi (fun _ : Fin T ↦ U), penalizedTotalObj c β S u =
      (⨅ u ∈ S, ((∑ t : Fin T, c t (u t) : ℝ) : EReal)) +
        ((β * Real.log (volume.real S) : ℝ) : EReal) := by
  rw [lemma_connection_inf_positiveCore hT c hβ hSU]
  congr 1
  let F : (Fin T → ℝ) → ℝ := fun u ↦ ∑ t : Fin T, c t (u t)
  have hF_cont : ContinuousOn F (Set.univ.pi fun _ : Fin T ↦ U) :=
    continuousOn_finsetSum Finset.univ fun t _ ↦
      (hc t).comp (continuous_apply t).continuousOn fun u hu ↦ hu t (Set.mem_univ _)
  refine le_antisymm (le_iInf₂ fun u huS ↦ ?_)
    (le_iInf₂ fun u hu ↦ iInf₂_le u (positiveCore_subset S hu))
  have hneBot : (𝓝[positiveCore S] u).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (hdense huS)
  have hcont_within : ContinuousWithinAt (fun v : Fin T → ℝ ↦ (F v : EReal))
      (positiveCore S) u :=
    continuous_coe_real_ereal.continuousAt.comp_continuousWithinAt
      ((hF_cont u (hSU huS)).mono ((positiveCore_subset S).trans hSU))
  exact ge_of_tendsto hcont_within
    (eventually_nhdsWithin_of_forall fun v hv ↦ iInf₂_le v hv)

/-! ### Part B: Corollary V.1 (feasibility of PPC) -/

/-- On any positive finite-measure prefix section of a measurable set `S ⊆ U^T`, there exists an
action `v ∈ U` with strictly positive MEF conditional density. -/
theorem exists_mefDensity_pos {T : ℕ} {U : Set ℝ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U)
    (t : Fin T) (uPrev : Fin t.1 → ℝ)
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤) :
    ∃ v ∈ U, 0 < mefDensity S t uPrev v := by
  let f : ℝ → ℝ≥0∞ := fun v ↦ volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v))
  have hf_meas : Measurable f := measurable_volume_subsequentSet_snoc_slice hS t uPrev
  have hlint : ∫⁻ v : ℝ, f v = volume (subsequentSet S t.1 t.2.le uPrev) :=
    lintegral_volume_subsequentSet_snoc hS t uPrev
  have hae_lt : ∀ᵐ v ∂volume, f v < ⊤ := ae_lt_top hf_meas (by rw [hlint]; exact htop)
  have hex : ∃ v : ℝ, 0 < f v ∧ f v ≠ ⊤ := by
    by_contra hno
    push Not at hno
    have hae_zero : ∀ᵐ v ∂volume, f v = 0 := by
      filter_upwards [hae_lt] with v hv
      by_contra hne0
      exact hv.ne (hno v (pos_iff_ne_zero.mpr hne0))
    have hzero : ∫⁻ v : ℝ, f v = 0 := by rw [lintegral_congr_ae hae_zero, lintegral_zero]
    rw [hlint] at hzero
    exact hpos.ne' hzero
  rcases hex with ⟨v, hv_pos, hv_top⟩
  have hmef_pos : 0 < mefDensity S t uPrev v := by
    rw [mefDensity_of_pos_ne_top hpos htop v]
    exact div_pos (ENNReal.toReal_pos hv_pos.ne' hv_top) (ENNReal.toReal_pos hpos.ne' htop)
  have hvU : v ∈ U := by
    by_contra hvNot
    have h0 := mefDensity_eq_zero_of_not_mem hSU t uPrev hvNot
    linarith
  exact ⟨v, hvU, hmef_pos⟩

/-- Every trajectory generated by PPC with exact MEF conditional densities and strictly positive
tuning parameters `β t > 0` lies in `positiveCore S`. -/
theorem mem_positiveCore_of_isPPCTrajectory {T : ℕ} {U : Set ℝ}
    {c : Fin T → ℝ → ℝ} {β : Fin T → ℝ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U)
    (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤) (hβ : ∀ t : Fin T, 0 < β t)
    {u : Fin T → ℝ} (hu : IsPPCTrajectory U c β S u) :
    u ∈ positiveCore S := by
  have hind : ∀ (k : ℕ) (hk : k ≤ T),
      0 < volume (subsequentSet S k hk (prefixVec k hk u)) ∧
        volume (subsequentSet S k hk (prefixVec k hk u)) ≠ ⊤ := by
    intro k
    induction k with
    | zero => intro _; rw [volume_subsequentSet_zero]; exact ⟨hSpos, hStop⟩
    | succ k ih =>
      intro hk1
      let t : Fin T := ⟨k, hk1⟩
      have hprev := ih t.2.le
      rcases exists_mefDensity_pos hS hSU t (prefixVec t.1 t.2.le u) hprev.1 hprev.2 with
        ⟨v, hvU, hv_pos⟩
      have hmin := isMinOn_iff.mp ((isPPCTrajectory_def U c β S u).mp hu t).2 v hvU
      have hlt_top :
          ppcStageObj (c t) (β t) (mefDensity S t (prefixVec t.1 t.2.le u)) (u t) < ⊤ :=
        lt_of_le_of_lt hmin (by rw [ppcStageObj_of_pos hv_pos]; exact EReal.coe_lt_top _)
      have hmef_pos : 0 < mefDensity S t (prefixVec t.1 t.2.le u) (u t) := by
        by_contra hle
        rw [ppcStageObj_of_nonpos (hβ t) (not_lt.mp hle)] at hlt_top
        exact lt_irrefl ⊤ hlt_top
      rw [mefDensity_of_pos_ne_top hprev.1 hprev.2 (u t), snoc_prefixVec_apply] at hmef_pos
      have hnum_pos : 0 < (volume (subsequentSet S (k + 1) hk1 (prefixVec (k + 1) hk1 u))).toReal :=
        pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hmef_pos)
          (inv_nonneg.mpr ENNReal.toReal_nonneg)
      have hpair := ENNReal.toReal_pos_iff.mp hnum_pos
      exact ⟨hpair.1, hpair.2.ne⟩
  rw [mem_positiveCore_iff]
  refine ⟨?_, fun t ↦ hind t.1 t.2.le⟩
  by_contra huS
  have hT_pos := (hind T le_rfl).1
  have hprefT : prefixVec T le_rfl u = u := by funext i; rw [prefixVec_apply]
  rw [hprefT, volume_subsequentSet_top_of_not_mem huS] at hT_pos
  exact lt_irrefl 0 hT_pos

/-- Feasibility of PPC: every trajectory generated by PPC with exact MEF conditional densities
`mefDensity S` and strictly positive tuning parameters `β t > 0` satisfies `u ∈ S`. -/
theorem corollary_feasibility {T : ℕ} {U : Set ℝ}
    {c : Fin T → ℝ → ℝ} {β : Fin T → ℝ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U)
    (hSpos : 0 < volume S) (hStop : volume S ≠ ⊤) (hβ : ∀ t : Fin T, 0 < β t)
    {u : Fin T → ℝ} (hu : IsPPCTrajectory U c β S u) :
    u ∈ S :=
  positiveCore_subset S (mem_positiveCore_of_isPPCTrajectory hS hSU hSpos hStop hβ hu)

/-- Feasibility of PPC on a finite-measure action space: discharges `volume S ≠ ⊤` automatically
when `S ⊆ U^T` and `volume U ≠ ⊤`. -/
theorem corollary_feasibility_of_volume_lt_top {T : ℕ} {U : Set ℝ}
    {c : Fin T → ℝ → ℝ} {β : Fin T → ℝ} {S : Set (Fin T → ℝ)}
    (hS : MeasurableSet S) (hSU : S ⊆ Set.univ.pi fun _ : Fin T ↦ U)
    (hUtop : volume U ≠ ⊤) (hSpos : 0 < volume S) (hβ : ∀ t : Fin T, 0 < β t)
    {u : Fin T → ℝ} (hu : IsPPCTrajectory U c β S u) :
    u ∈ S := by
  have hStop : volume S ≠ ⊤ := by
    have hle := volume_subsequentSet_le_pow hSU 0 (Nat.zero_le T) ![]
    rw [volume_subsequentSet_zero] at hle
    exact ne_top_of_le_ne_top (ENNReal.pow_ne_top hUtop) hle
  exact corollary_feasibility hS hSU hSpos hStop hβ hu

/-! ### Part C: Theorem V.1 (optimality analysis for PPC) -/

/-- First-order strict optimality characterization for a strictly convex 1D function on an open
set `I`: `deriv h x₀ = 0` iff `x₀` is a strict global minimizer of `h` on `I`. -/
theorem isStrictMinOn_iff_deriv_eq_zero {I : Set ℝ} {h : ℝ → ℝ} {x₀ : ℝ}
    (hI_open : IsOpen I) (hconv : StrictConvexOn ℝ I h) (hx₀ : x₀ ∈ I)
    (hdiff : DifferentiableAt ℝ h x₀) :
    deriv h x₀ = 0 ↔ ∀ x ∈ I, x ≠ x₀ → h x₀ < h x := by
  constructor
  · intro hd x hx hxne
    rcases lt_or_gt_of_ne hxne with hlt | hgt
    · have hsl : slope h x x₀ < deriv h x₀ := hconv.slope_lt_deriv hx hx₀ hlt hdiff
      rw [hd, slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl
      linarith
    · have hsl : deriv h x₀ < slope h x₀ x := hconv.deriv_lt_slope hx₀ hx hgt hdiff
      rw [hd, slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl
      linarith
  · intro hstrict
    have hmin : IsMinOn h I x₀ := isMinOn_iff.mpr fun x hx ↦ by
      by_cases hxeq : x = x₀
      · simp [hxeq]
      · exact (hstrict x hx hxeq).le
    exact (hmin.isLocalMin (hI_open.mem_nhds hx₀)).deriv_eq_zero

/-- First-order optimality characterization for a strictly convex 1D function on an open set `I`:
`deriv h x₀ = 0` iff `IsMinOn h I x₀`. -/
theorem isMinOn_iff_deriv_eq_zero {I : Set ℝ} {h : ℝ → ℝ} {x₀ : ℝ}
    (hI_open : IsOpen I) (hconv : StrictConvexOn ℝ I h) (hx₀ : x₀ ∈ I)
    (hdiff : DifferentiableAt ℝ h x₀) :
    deriv h x₀ = 0 ↔ IsMinOn h I x₀ := by
  refine ⟨fun hd ↦ isMinOn_iff.mpr fun x hx ↦ ?_,
    fun hmin ↦ (hmin.isLocalMin (hI_open.mem_nhds hx₀)).deriv_eq_zero⟩
  by_cases hxeq : x = x₀
  · simp [hxeq]
  · exact ((isStrictMinOn_iff_deriv_eq_zero hI_open hconv hx₀ hdiff).mp hd x hx hxeq).le

private lemma sum_joinVec_snoc {T : ℕ} (c : Fin T → ℝ → ℝ) (t : Fin T)
    (uPrev : Fin t.1 → ℝ) (a : ℝ) (w : Fin (T - (t.1 + 1)) → ℝ) :
    ∑ τ : Fin T, c τ (joinVec (t.1 + 1) t.2 (Fin.snoc uPrev a, w) τ) =
      (∑ l : Fin t.1, c ⟨l.1, lt_of_lt_of_le l.2 t.2.le⟩ (uPrev l)) + c t a +
        ∑ τ : Fin (T - (t.1 + 1)), c ⟨t.1 + 1 + τ.1, by omega⟩ (w τ) := by
  let v := joinVec (t.1 + 1) t.2 (Fin.snoc uPrev a, w)
  let e : Fin (t.1 + 1) ⊕ Fin (T - (t.1 + 1)) ≃ Fin T :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le t.2))
  rw [← Equiv.sum_comp e fun τ ↦ c τ (v τ), Fintype.sum_sum_type, Fin.sum_univ_castSucc]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      have he : e (Sum.inl l.castSucc) = ⟨l.1, lt_of_lt_of_le l.2 t.2.le⟩ := by ext; rfl
      rw [he]; congr 1; dsimp only [v]
      rw [joinVec_apply_lt (t.1 + 1) t.2 (Fin.snoc uPrev a) w (Nat.lt_succ_of_lt l.2)]
      have hcast : (⟨l.1, Nat.lt_succ_of_lt l.2⟩ : Fin (t.1 + 1)) = l.castSucc := by ext; rfl
      rw [hcast, Fin.snoc_castSucc]
    · have he : e (Sum.inl (Fin.last t.1)) = t := by ext; rfl
      rw [he]; congr 1; dsimp only [v]
      rw [joinVec_apply_lt (t.1 + 1) t.2 (Fin.snoc uPrev a) w (Nat.lt_succ_self t.1), snoc_last_eq]
  · refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have he : e (Sum.inr τ) = ⟨t.1 + 1 + τ.1, by omega⟩ := by ext; rfl
    rw [he]; congr 1; dsimp only [v]
    rw [joinVec_apply_ge (t.1 + 1) t.2 (Fin.snoc uPrev a) w (Nat.le_add_right (t.1 + 1) τ.1)]
    congr 1; ext; simp

/-- Along an offline optimal trajectory `uStar`, the real cost-to-go at `(t, uStar t)` equals the
actual suffix cost of `uStar`. -/
theorem costToGoReal_eq_suffix_sum_of_isMinOn {T : ℕ} {c : Fin T → ℝ → ℝ}
    {S : Set (Fin T → ℝ)} {uStar : Fin T → ℝ} (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun v ↦ ∑ τ : Fin T, c τ (v τ)) S uStar) (t : Fin T) :
    costToGoReal c S t (prefixVec t.1 t.2.le uStar) (uStar t) =
      ∑ τ : Fin (T - (t.1 + 1)),
        c ⟨t.1 + 1 + τ.1, by omega⟩ (uStar ⟨t.1 + 1 + τ.1, by omega⟩) := by
  let uPrev := prefixVec t.1 t.2.le uStar
  let w₀ := suffixVec (t.1 + 1) t.2 uStar
  let F : (Fin (T - (t.1 + 1)) → ℝ) → ℝ :=
    fun w ↦ ∑ τ : Fin (T - (t.1 + 1)), c ⟨t.1 + 1 + τ.1, by omega⟩ (w τ)
  have hj₀ : joinVec (t.1 + 1) t.2 (Fin.snoc uPrev (uStar t), w₀) = uStar := by
    simp [uPrev, w₀, snoc_prefixVec_apply, joinVec_prefixVec_suffixVec]
  have hw₀_mem : w₀ ∈ subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev (uStar t)) := by
    rw [mem_subsequentSet_iff, hj₀]; exact huStar
  have hlb : ∀ y ∈ F '' subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev (uStar t)), F w₀ ≤ y := by
    rintro _ ⟨w, hw, rfl⟩
    have hle := isMinOn_iff.mp hmin _ (mem_subsequentSet_iff.mp hw)
    have h1 : ∑ τ : Fin T, c τ (uStar τ) =
        (∑ l : Fin t.1, c ⟨l.1, lt_of_lt_of_le l.2 t.2.le⟩ (uPrev l)) + c t (uStar t) + F w₀ := by
      conv_lhs => rw [← hj₀]
      exact sum_joinVec_snoc c t uPrev (uStar t) w₀
    have h2 : ∑ τ : Fin T, c τ (joinVec (t.1 + 1) t.2 (Fin.snoc uPrev (uStar t), w) τ) =
        (∑ l : Fin t.1, c ⟨l.1, lt_of_lt_of_le l.2 t.2.le⟩ (uPrev l)) + c t (uStar t) + F w :=
      sum_joinVec_snoc c t uPrev (uStar t) w
    linarith [hle, h1, h2]
  rw [costToGoReal_def]
  have hEq : F w₀ = ∑ τ : Fin (T - (t.1 + 1)),
      c ⟨t.1 + 1 + τ.1, by omega⟩ (uStar ⟨t.1 + 1 + τ.1, by omega⟩) := by
    simp [F, w₀, suffixVec_apply]
  rw [← hEq]
  exact le_antisymm (csInf_le ⟨F w₀, hlb⟩ ⟨w₀, hw₀_mem, rfl⟩)
    (le_csInf ⟨F w₀, ⟨w₀, hw₀_mem, rfl⟩⟩ hlb)

/-- Dynamic programming optimality: along an offline optimal trajectory `uStar`, `uStar t`
minimizes `u ↦ c t u + costToGoReal c S t uPrev u` over all actions `u` with nonempty subsequent
feasible set. -/
theorem isMinOn_cost_add_costToGoReal {T : ℕ} {c : Fin T → ℝ → ℝ}
    {S : Set (Fin T → ℝ)} {uStar : Fin T → ℝ} (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun v ↦ ∑ τ : Fin T, c τ (v τ)) S uStar) (t : Fin T) :
    IsMinOn (fun u ↦ c t u + costToGoReal c S t (prefixVec t.1 t.2.le uStar) u)
      { u : ℝ | (subsequentSet S (t.1 + 1) t.2
        (Fin.snoc (prefixVec t.1 t.2.le uStar) u)).Nonempty }
      (uStar t) := by
  refine isMinOn_iff.mpr fun a ha ↦ ?_
  let uPrev := prefixVec t.1 t.2.le uStar
  let w₀ := suffixVec (t.1 + 1) t.2 uStar
  let F : (Fin (T - (t.1 + 1)) → ℝ) → ℝ :=
    fun w ↦ ∑ τ : Fin (T - (t.1 + 1)), c ⟨t.1 + 1 + τ.1, by omega⟩ (w τ)
  have hj₀ : joinVec (t.1 + 1) t.2 (Fin.snoc uPrev (uStar t), w₀) = uStar := by
    simp [uPrev, w₀, snoc_prefixVec_apply, joinVec_prefixVec_suffixVec]
  have hval : costToGoReal c S t uPrev (uStar t) = F w₀ := by
    rw [costToGoReal_eq_suffix_sum_of_isMinOn huStar hmin t]
    simp [F, w₀, suffixVec_apply]
  have hinf : c t (uStar t) + F w₀ - c t a ≤ costToGoReal c S t uPrev a := by
    rw [costToGoReal_def]
    refine le_csInf (ha.image F) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hle := isMinOn_iff.mp hmin _ (mem_subsequentSet_iff.mp hw)
    rw [← hj₀, sum_joinVec_snoc, sum_joinVec_snoc] at hle
    dsimp only [F]; linarith
  change c t (uStar t) + costToGoReal c S t uPrev (uStar t) ≤ c t a + costToGoReal c S t uPrev a
  linarith

/-- First-order dynamic programming optimality: if `uStar t` lies in an open feasible slice `I`,
`c t` is differentiable at `uStar t`, and `costToGoReal` has derivative `f'` at `uStar t`, then
`deriv (c t) (uStar t) + f' = 0`. -/
theorem deriv_cost_add_deriv_costToGoReal_eq_zero {T : ℕ} {c : Fin T → ℝ → ℝ}
    {S : Set (Fin T → ℝ)} {uStar : Fin T → ℝ} (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun v ↦ ∑ τ : Fin T, c τ (v τ)) S uStar) (t : Fin T)
    {I : Set ℝ} (hI_open : IsOpen I) (hu_mem : uStar t ∈ I)
    (hI_sub : I ⊆ { u : ℝ | (subsequentSet S (t.1 + 1) t.2
      (Fin.snoc (prefixVec t.1 t.2.le uStar) u)).Nonempty })
    (hc_diff : DifferentiableAt ℝ (c t) (uStar t))
    {f' : ℝ} (hf : HasDerivAt (costToGoReal c S t (prefixVec t.1 t.2.le uStar)) f' (uStar t)) :
    deriv (c t) (uStar t) + f' = 0 := by
  have hminI : IsMinOn (fun u ↦ c t u + costToGoReal c S t (prefixVec t.1 t.2.le uStar) u)
      I (uStar t) :=
    (isMinOn_cost_add_costToGoReal huStar hmin t).of_subset hI_sub
  have hd : HasDerivAt (fun u ↦ c t u + costToGoReal c S t (prefixVec t.1 t.2.le uStar) u)
      (deriv (c t) (uStar t) + f') (uStar t) :=
    hc_diff.hasDerivAt.add hf
  rw [← hd.deriv]
  exact (hminI.isLocalMin (hI_open.mem_nhds hu_mem)).deriv_eq_zero

/-- Explicit real-valued expansion of `ppcStageObj` on actions with positive finite subsequent
volume. -/
theorem ppcStageObj_eq_of_mem_posVolSlice {T : ℕ} (c : Fin T → ℝ → ℝ) (b : ℝ)
    (S : Set (Fin T → ℝ)) (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ)
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤)
    (hupos : 0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)))
    (hutop : volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤) :
    ppcStageObj (c t) b (mefDensity S t uPrev) u =
      ((c t u + b * negLogSubVol S t uPrev u +
        b * Real.log (volume (subsequentSet S t.1 t.2.le uPrev)).toReal : ℝ) : EReal) := by
  have hnum_pos : 0 < (volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u))).toReal :=
    ENNReal.toReal_pos hupos.ne' hutop
  have hden_pos : 0 < (volume (subsequentSet S t.1 t.2.le uPrev)).toReal :=
    ENNReal.toReal_pos hpos.ne' htop
  have hmef_eq := mefDensity_of_pos_ne_top hpos htop u
  have hmef_pos : 0 < mefDensity S t uPrev u := by rw [hmef_eq]; exact div_pos hnum_pos hden_pos
  rw [ppcStageObj_of_pos hmef_pos, hmef_eq, Real.log_div hnum_pos.ne' hden_pos.ne',
    negLogSubVol_def]
  congr 1; ring

/-- Outside the positive finite-volume slice, for `b > 0`, `ppcStageObj` with exact MEF evaluates
to `⊤`. -/
theorem ppcStageObj_eq_top_of_not_mem_posVolSlice {T : ℕ} (c : Fin T → ℝ → ℝ) {b : ℝ} (hb : 0 < b)
    (S : Set (Fin T → ℝ)) (t : Fin T) (uPrev : Fin t.1 → ℝ) (u : ℝ)
    (hbad : volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) = 0 ∨
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) = ⊤) :
    ppcStageObj (c t) b (mefDensity S t uPrev) u = ⊤ := by
  have hmef0 : mefDensity S t uPrev u = 0 := by
    rw [mefDensity_def]
    split_ifs
    · rfl
    · rcases hbad with h0 | htop
      · simp [h0]
      · simp [htop]
  exact ppcStageObj_of_nonpos hb (le_of_eq hmef0)

private lemma not_mem_posVolSlice_iff {T : ℕ} {S : Set (Fin T → ℝ)} {t : Fin T}
    {uPrev : Fin t.1 → ℝ} {u : ℝ}
    (hu : u ∉ { v : ℝ |
      0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)) ∧
        volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)) ≠ ⊤ }) :
    volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) = 0 ∨
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) = ⊤ := by
  by_cases h0 : volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) = 0
  · exact Or.inl h0
  · exact Or.inr (by_contra fun htop ↦ hu ⟨pos_iff_ne_zero.mpr h0, htop⟩)

/-- Single-step PPC first-order optimality characterization: on an open positive finite-volume
slice `I` where `c t` and `g = negLogSubVol S t uPrev` are differentiable and strictly convex,
`u₀ ∈ I` minimizes `ppcStageObj (c t) b (mefDensity S t uPrev)` on `ℝ` iff
`deriv (c t) u₀ + b * deriv g u₀ = 0`. -/
theorem ppcStageObj_unique_min_iff_deriv_eq_zero {T : ℕ} {c : Fin T → ℝ → ℝ}
    {S : Set (Fin T → ℝ)} {t : Fin T} {uPrev : Fin t.1 → ℝ} {b u₀ : ℝ}
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤)
    (hI_open : IsOpen { u : ℝ |
      0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
        volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ })
    (hc_diff : Differentiable ℝ (c t))
    (hc_conv : StrictConvexOn ℝ Set.univ (c t))
    (hg_diff : DifferentiableOn ℝ (negLogSubVol S t uPrev) { u : ℝ |
      0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
        volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ })
    (hg_conv : StrictConvexOn ℝ { u : ℝ |
      0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
        volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ }
      (negLogSubVol S t uPrev))
    (hb : 0 < b)
    (hu₀ : u₀ ∈ { u : ℝ |
      0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
        volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ }) :
    IsMinOn (ppcStageObj (c t) b (mefDensity S t uPrev)) Set.univ u₀ ↔
      deriv (c t) u₀ + b * deriv (negLogSubVol S t uPrev) u₀ = 0 := by
  let I : Set ℝ := { u : ℝ |
    0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ }
  let g : ℝ → ℝ := negLogSubVol S t uPrev
  let h : ℝ → ℝ := fun u ↦ c t u + b * g u
  have hh_conv : StrictConvexOn ℝ I h :=
    (hc_conv.subset (Set.subset_univ I) hg_conv.1).add_convexOn (hg_conv.convexOn.smul hb.le)
  have hg_at : DifferentiableAt ℝ g u₀ := hg_diff.differentiableAt (hI_open.mem_nhds hu₀)
  have hh_hasDeriv : HasDerivAt h (deriv (c t) u₀ + b * deriv g u₀) u₀ :=
    (hc_diff u₀).hasDerivAt.add (hg_at.hasDerivAt.const_mul b)
  have hmin_iff : IsMinOn (ppcStageObj (c t) b (mefDensity S t uPrev)) Set.univ u₀ ↔
      IsMinOn h I u₀ := by
    refine ⟨fun hmin ↦ isMinOn_iff.mpr fun u hu ↦ ?_, fun hmin ↦ isMinOn_iff.mpr fun u _ ↦ ?_⟩
    · have hle := isMinOn_iff.mp hmin u (Set.mem_univ u)
      rw [ppcStageObj_eq_of_mem_posVolSlice c b S t uPrev u₀ hpos htop hu₀.1 hu₀.2,
        ppcStageObj_eq_of_mem_posVolSlice c b S t uPrev u hpos htop hu.1 hu.2,
        EReal.coe_le_coe_iff] at hle
      dsimp only [h, g]; linarith
    · by_cases hu : u ∈ I
      · rw [ppcStageObj_eq_of_mem_posVolSlice c b S t uPrev u₀ hpos htop hu₀.1 hu₀.2,
          ppcStageObj_eq_of_mem_posVolSlice c b S t uPrev u hpos htop hu.1 hu.2,
          EReal.coe_le_coe_iff]
        exact add_le_add (isMinOn_iff.mp hmin u hu) le_rfl
      · rw [ppcStageObj_eq_top_of_not_mem_posVolSlice c hb S t uPrev u
          (not_mem_posVolSlice_iff hu)]
        exact le_top
  rw [hmin_iff, ← isMinOn_iff_deriv_eq_zero hI_open hh_conv hu₀ hh_hasDeriv.differentiableAt,
    hh_hasDeriv.deriv]

/-- Single-step PPC uniqueness: whenever `deriv (c t) u₀ + b * deriv g u₀ = 0` on an open strictly
convex positive-volume slice, `u₀` is the unique global minimizer of the PPC stage objective. -/
theorem ppcStageObj_unique_min_of_deriv_eq_zero {T : ℕ} {c : Fin T → ℝ → ℝ}
    {S : Set (Fin T → ℝ)} {t : Fin T} {uPrev : Fin t.1 → ℝ} {b u₀ : ℝ}
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤)
    (hI_open : IsOpen { u : ℝ |
      0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
        volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ })
    (hc_diff : Differentiable ℝ (c t))
    (hc_conv : StrictConvexOn ℝ Set.univ (c t))
    (hg_diff : DifferentiableOn ℝ (negLogSubVol S t uPrev) { u : ℝ |
      0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
        volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ })
    (hg_conv : StrictConvexOn ℝ { u : ℝ |
      0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
        volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ }
      (negLogSubVol S t uPrev))
    (hb : 0 < b)
    (hu₀ : u₀ ∈ { u : ℝ |
      0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
        volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ })
    (hd : deriv (c t) u₀ + b * deriv (negLogSubVol S t uPrev) u₀ = 0) :
    ∀ u : ℝ, IsMinOn (ppcStageObj (c t) b (mefDensity S t uPrev)) Set.univ u ↔ u = u₀ := by
  let I : Set ℝ := { u : ℝ |
    0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ }
  let g : ℝ → ℝ := negLogSubVol S t uPrev
  let h : ℝ → ℝ := fun u ↦ c t u + b * g u
  have hh_conv : StrictConvexOn ℝ I h :=
    (hc_conv.subset (Set.subset_univ I) hg_conv.1).add_convexOn (hg_conv.convexOn.smul hb.le)
  have hg_at : DifferentiableAt ℝ g u₀ := hg_diff.differentiableAt (hI_open.mem_nhds hu₀)
  have hh_hasDeriv : HasDerivAt h (deriv (c t) u₀ + b * deriv g u₀) u₀ :=
    (hc_diff u₀).hasDerivAt.add (hg_at.hasDerivAt.const_mul b)
  have hstrict : ∀ u ∈ I, u ≠ u₀ → h u₀ < h u :=
    (isStrictMinOn_iff_deriv_eq_zero hI_open hh_conv hu₀ hh_hasDeriv.differentiableAt).mp
      (by rw [hh_hasDeriv.deriv]; exact hd)
  have hmin₀ : IsMinOn (ppcStageObj (c t) b (mefDensity S t uPrev)) Set.univ u₀ :=
    (ppcStageObj_unique_min_iff_deriv_eq_zero hpos htop hI_open hc_diff hc_conv hg_diff hg_conv
      hb hu₀).mpr hd
  intro u
  refine ⟨fun hmin_u ↦ ?_, fun hEq ↦ hEq ▸ hmin₀⟩
  have huI : u ∈ I := by
    by_contra hnot
    have hle := isMinOn_iff.mp hmin_u u₀ (Set.mem_univ u₀)
    rw [ppcStageObj_eq_top_of_not_mem_posVolSlice c hb S t uPrev u (not_mem_posVolSlice_iff hnot),
      ppcStageObj_eq_of_mem_posVolSlice c b S t uPrev u₀ hpos htop hu₀.1 hu₀.2] at hle
    exact not_lt_of_ge hle (EReal.coe_lt_top _)
  by_contra hne
  have hlt := hstrict u huI hne
  have hle := isMinOn_iff.mp hmin_u u₀ (Set.mem_univ u₀)
  rw [ppcStageObj_eq_of_mem_posVolSlice c b S t uPrev u hpos htop huI.1 huI.2,
    ppcStageObj_eq_of_mem_posVolSlice c b S t uPrev u₀ hpos htop hu₀.1 hu₀.2,
    EReal.coe_le_coe_iff] at hle
  dsimp only [h, g] at hlt
  linarith

/-- Terminal-step PPC minimizer characterization: at `t.1 + 1 = T`, the MEF density is constant on
the feasible action slice and `0` outside, so for every `b > 0`, PPC global minimizers coincide
with minimizers of `c t` on the feasible slice. -/
theorem ppcStageObj_last_min_iff {T : ℕ} {c : Fin T → ℝ → ℝ}
    {S : Set (Fin T → ℝ)} {t : Fin T} (ht : t.1 + 1 = T) {uPrev : Fin t.1 → ℝ} {b : ℝ}
    (hb : 0 < b) (u : ℝ)
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤)
    (hne : { v : ℝ | (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty }.Nonempty) :
    IsMinOn (ppcStageObj (c t) b (mefDensity S t uPrev)) Set.univ u ↔
      u ∈ { v : ℝ | (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty } ∧
        IsMinOn (c t)
          { v : ℝ | (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty } u := by
  let A : Set ℝ := { v : ℝ | (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty }
  have hval_mem : ∀ v ∈ A, ppcStageObj (c t) b (mefDensity S t uPrev) v =
      ((c t v + b * Real.log (volume (subsequentSet S t.1 t.2.le uPrev)).toReal : ℝ) : EReal) := by
    intro v hv
    have hv1 := volume_subsequentSet_last_of_nonempty ht hv
    rw [ppcStageObj_eq_of_mem_posVolSlice c b S t uPrev v hpos htop
      (hv1.symm ▸ zero_lt_one) (hv1.symm ▸ ENNReal.one_ne_top), negLogSubVol_def, hv1]
    simp
  have hval_not : ∀ v ∉ A, ppcStageObj (c t) b (mefDensity S t uPrev) v = ⊤ := fun v hv ↦
    ppcStageObj_eq_top_of_not_mem_posVolSlice c hb S t uPrev v
      (Or.inl (volume_subsequentSet_last_of_not_nonempty hv))
  constructor
  · intro hmin
    have huA : u ∈ A := by
      by_contra hnot
      rcases hne with ⟨w, hw⟩
      have hle := isMinOn_iff.mp hmin w (Set.mem_univ w)
      rw [hval_not u hnot, hval_mem w hw] at hle
      exact not_lt_of_ge hle (EReal.coe_lt_top _)
    refine ⟨huA, isMinOn_iff.mpr fun v hv ↦ ?_⟩
    have hle := isMinOn_iff.mp hmin v (Set.mem_univ v)
    rw [hval_mem u huA, hval_mem v hv, EReal.coe_le_coe_iff] at hle
    linarith
  · rintro ⟨huA, hmin⟩
    refine isMinOn_iff.mpr fun v _ ↦ ?_
    by_cases hv : v ∈ A
    · rw [hval_mem u huA, hval_mem v hv, EReal.coe_le_coe_iff]
      exact add_le_add (isMinOn_iff.mp hmin v hv) le_rfl
    · rw [hval_not v hv]; exact le_top

/-- Terminal-step PPC uniqueness: when `c t` is strictly convex and the terminal feasible slice is
convex, for every `b > 0`, any minimizer `u₀` of `c t` on the terminal slice is the unique global
minimizer of the terminal PPC stage objective. -/
theorem ppcStageObj_last_unique_min {T : ℕ} {c : Fin T → ℝ → ℝ}
    {S : Set (Fin T → ℝ)} {t : Fin T} (ht : t.1 + 1 = T) {uPrev : Fin t.1 → ℝ} {b : ℝ}
    (hb : 0 < b) {u₀ : ℝ}
    (hpos : 0 < volume (subsequentSet S t.1 t.2.le uPrev))
    (htop : volume (subsequentSet S t.1 t.2.le uPrev) ≠ ⊤)
    (hc_conv : StrictConvexOn ℝ Set.univ (c t))
    (hA_conv : Convex ℝ { v : ℝ |
      (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty })
    (hu₀ : u₀ ∈ { v : ℝ | (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty })
    (hmin₀ : IsMinOn (c t)
      { v : ℝ | (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty } u₀) :
    ∀ u : ℝ, IsMinOn (ppcStageObj (c t) b (mefDensity S t uPrev)) Set.univ u ↔ u = u₀ := by
  let A : Set ℝ := { v : ℝ | (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty }
  intro u
  rw [ppcStageObj_last_min_iff ht hb u hpos htop ⟨u₀, hu₀⟩]
  refine ⟨fun ⟨huA, hmin_u⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨hu₀, hmin₀⟩⟩
  by_contra hne
  have hmA : (1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u ∈ A :=
    hA_conv hu₀ huA (by norm_num) (by norm_num) (by norm_num)
  have hlt := hc_conv.2 (Set.mem_univ u₀) (Set.mem_univ u) (Ne.symm hne)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have h1 : c t u₀ ≤ c t ((1 / 2 : ℝ) • u₀ + (1 / 2 : ℝ) • u) := isMinOn_iff.mp hmin₀ _ hmA
  have h2 : c t u ≤ c t u₀ := isMinOn_iff.mp hmin_u u₀ hu₀
  have h3 : c t u₀ ≤ c t u := isMinOn_iff.mp hmin₀ u huA
  simp only [smul_eq_mul] at hlt h1
  linarith

private lemma convex_feasibleSlice_of_convex {T : ℕ} {S : Set (Fin T → ℝ)} (hS : Convex ℝ S)
    (t : Fin T) (uPrev : Fin t.1 → ℝ) :
    Convex ℝ { v : ℝ | (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty } := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rcases hv₁ with ⟨w₁, hw₁⟩
  rcases hv₂ with ⟨w₂, hw₂⟩
  refine ⟨a • w₁ + b • w₂, ?_⟩
  rw [mem_subsequentSet_iff] at hw₁ hw₂ ⊢
  have hcomb : joinVec (t.1 + 1) t.2 (Fin.snoc uPrev (a • v₁ + b • v₂), a • w₁ + b • w₂) =
      a • joinVec (t.1 + 1) t.2 (Fin.snoc uPrev v₁, w₁) +
        b • joinVec (t.1 + 1) t.2 (Fin.snoc uPrev v₂, w₂) := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : i.1 < t.1
    · rw [joinVec_apply_lt (t.1 + 1) t.2 _ _ (Nat.lt_succ_of_lt h1),
        joinVec_apply_lt (t.1 + 1) t.2 _ _ (Nat.lt_succ_of_lt h1),
        joinVec_apply_lt (t.1 + 1) t.2 _ _ (Nat.lt_succ_of_lt h1)]
      have hcast : (⟨i.1, Nat.lt_succ_of_lt h1⟩ : Fin (t.1 + 1)) = Fin.castSucc ⟨i.1, h1⟩ := by
        ext; rfl
      rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      calc uPrev ⟨i.1, h1⟩ = (a + b) * uPrev ⟨i.1, h1⟩ := by rw [hab, one_mul]
        _ = a * uPrev ⟨i.1, h1⟩ + b * uPrev ⟨i.1, h1⟩ := add_mul _ _ _
    · by_cases h2 : i.1 < t.1 + 1
      · rw [joinVec_apply_lt (t.1 + 1) t.2 _ _ h2, joinVec_apply_lt (t.1 + 1) t.2 _ _ h2,
          joinVec_apply_lt (t.1 + 1) t.2 _ _ h2]
        have hlast : (⟨i.1, h2⟩ : Fin (t.1 + 1)) = Fin.last t.1 := by ext; dsimp; omega
        rw [hlast, Fin.snoc_last, Fin.snoc_last, Fin.snoc_last]
      · rw [joinVec_apply_ge (t.1 + 1) t.2 _ _ (Nat.le_of_not_lt h2),
          joinVec_apply_ge (t.1 + 1) t.2 _ _ (Nat.le_of_not_lt h2),
          joinVec_apply_ge (t.1 + 1) t.2 _ _ (Nat.le_of_not_lt h2)]
        simp [smul_eq_mul]
  rw [hcomb]
  exact hS hw₁ hw₂ ha hb hab

private lemma isMinOn_cost_last_of_isMinOn {T : ℕ} {c : Fin T → ℝ → ℝ}
    {S : Set (Fin T → ℝ)} {uStar : Fin T → ℝ} (huStar : uStar ∈ S)
    (hmin : IsMinOn (fun v ↦ ∑ τ : Fin T, c τ (v τ)) S uStar)
    {t : Fin T} (ht : t.1 + 1 = T) :
    IsMinOn (c t)
      { v : ℝ | (subsequentSet S (t.1 + 1) t.2
        (Fin.snoc (prefixVec t.1 t.2.le uStar) v)).Nonempty }
      (uStar t) := by
  have hempty : IsEmpty (Fin (T - (t.1 + 1))) := by rw [ht, Nat.sub_self]; infer_instance
  have hctg0 : ∀ v : ℝ,
      (subsequentSet S (t.1 + 1) t.2 (Fin.snoc (prefixVec t.1 t.2.le uStar) v)).Nonempty →
      costToGoReal c S t (prefixVec t.1 t.2.le uStar) v = 0 := by
    intro v hv
    rw [costToGoReal_def]
    have himg : ((fun w : Fin (T - (t.1 + 1)) → ℝ ↦
        ∑ τ : Fin (T - (t.1 + 1)), c ⟨t.1 + 1 + τ.1, by omega⟩ (w τ)) ''
        subsequentSet S (t.1 + 1) t.2 (Fin.snoc (prefixVec t.1 t.2.le uStar) v)) = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff]
      refine ⟨fun ⟨w, _, hw⟩ ↦ hw ▸ Finset.sum_eq_zero fun τ _ ↦ (hempty.false τ).elim,
        fun hy ↦ ?_⟩
      rcases hv with ⟨w, hw⟩
      exact ⟨w, hw, hy.symm ▸ Finset.sum_eq_zero fun τ _ ↦ (hempty.false τ).elim⟩
    rw [himg, csInf_singleton]
  have hu_mem : uStar t ∈ { v : ℝ | (subsequentSet S (t.1 + 1) t.2
      (Fin.snoc (prefixVec t.1 t.2.le uStar) v)).Nonempty } :=
    ⟨suffixVec (t.1 + 1) t.2 uStar, by
      rw [mem_subsequentSet_iff, snoc_prefixVec_apply, joinVec_prefixVec_suffixVec]; exact huStar⟩
  refine isMinOn_iff.mpr fun v hv ↦ ?_
  have hle := isMinOn_iff.mp (isMinOn_cost_add_costToGoReal huStar hmin t) v hv
  rw [hctg0 (uStar t) hu_mem, hctg0 v hv, add_zero, add_zero] at hle
  exact hle

/-- Existence and explicit formula for positive PPC tuning parameters reproducing an offline
optimal trajectory: on a convex feasible set `S` with differentiable, strictly convex stage costs
`c`, finite positive-volume slices along `uStar ∈ positiveCore S`, differentiable and strictly
convex negative log-volume barriers `g_t` on the open positive-slice domain, differentiable
cost-to-go `f_t` at `uStar t`, and first-order sign alignment at every non-terminal step, there
exist strictly positive tuning parameters `b : Fin T → ℝ` with
`b t = deriv f_t (uStar t) / deriv g_t (uStar t)` whenever `t.1 + 1 < T` and
`deriv g_t (uStar t) ≠ 0` such that `uStar` is the unique PPC trajectory on `Set.univ`. -/
theorem thm_optimality {T : ℕ} {c : Fin T → ℝ → ℝ} {S : Set (Fin T → ℝ)} {uStar : Fin T → ℝ}
    (huCore : uStar ∈ positiveCore S)
    (hmin : IsMinOn (fun v ↦ ∑ τ : Fin T, c τ (v τ)) S uStar)
    (hS_conv : Convex ℝ S)
    (hc_diff : ∀ t : Fin T, Differentiable ℝ (c t))
    (hc_conv : ∀ t : Fin T, StrictConvexOn ℝ Set.univ (c t))
    (hsnoc_top : ∀ (t : Fin T), t.1 + 1 < T → ∀ u : ℝ,
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc (prefixVec t.1 t.2.le uStar) u)) ≠ ⊤)
    (hreg : ∀ (t : Fin T), t.1 + 1 < T →
      let uPrev := prefixVec t.1 t.2.le uStar
      let I := { u : ℝ | 0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) }
      let g := negLogSubVol S t uPrev
      IsOpen I ∧ DifferentiableOn ℝ g I ∧ StrictConvexOn ℝ I g)
    (hf_diff : ∀ (t : Fin T), t.1 + 1 < T →
      DifferentiableAt ℝ (costToGoReal c S t (prefixVec t.1 t.2.le uStar)) (uStar t))
    (hsign : ∀ (t : Fin T), t.1 + 1 < T →
      let uPrev := prefixVec t.1 t.2.le uStar
      let f := costToGoReal c S t uPrev
      let g := negLogSubVol S t uPrev
      0 < deriv f (uStar t) / deriv g (uStar t) ∨
        (deriv f (uStar t) = 0 ∧ deriv g (uStar t) = 0)) :
    ∃ b : Fin T → ℝ,
      (∀ t : Fin T, 0 < b t) ∧
      IsPPCTrajectory Set.univ c b S uStar ∧
      (∀ u : Fin T → ℝ, IsPPCTrajectory Set.univ c b S u ↔ u = uStar) ∧
      (∀ (t : Fin T), t.1 + 1 < T →
        deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t) ≠ 0 →
        b t = deriv (costToGoReal c S t (prefixVec t.1 t.2.le uStar)) (uStar t) /
          deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t)) := by
  classical
  rcases mem_positiveCore_iff.mp huCore with ⟨huS, hcore⟩
  let b : Fin T → ℝ := fun t ↦
    if _ : t.1 + 1 < T then
      if deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t) = 0 then 1
      else deriv (costToGoReal c S t (prefixVec t.1 t.2.le uStar)) (uStar t) /
        deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t)
    else 1
  have hb_pos : ∀ t : Fin T, 0 < b t := by
    intro t; dsimp only [b]
    split_ifs with hlt hg0
    · exact zero_lt_one
    · rcases hsign t hlt with hpos | ⟨_, hg'⟩
      · exact hpos
      · exact absurd hg' hg0
    · exact zero_lt_one
  have hb_formula : ∀ (t : Fin T), t.1 + 1 < T →
      deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t) ≠ 0 →
      b t = deriv (costToGoReal c S t (prefixVec t.1 t.2.le uStar)) (uStar t) /
        deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t) := fun t hlt hg_ne ↦ by
    simp [b, hlt, hg_ne]
  have hstep_uniq : ∀ t : Fin T, ∀ a : ℝ,
      IsMinOn (ppcStageObj (c t) (b t) (mefDensity S t (prefixVec t.1 t.2.le uStar)))
        Set.univ a ↔ a = uStar t := by
    intro t
    let uPrev := prefixVec t.1 t.2.le uStar
    have ht_core := hcore t
    by_cases hlt : t.1 + 1 < T
    · have hI_eq : { u : ℝ |
          0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ∧
            volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) ≠ ⊤ } =
          { u : ℝ | 0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) } := by
        ext u; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsnoc_top t hlt u⟩⟩
      rcases hreg t hlt with ⟨hI_open, hg_diff, hg_conv⟩
      have hu_mem : uStar t ∈ { u : ℝ |
          0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) } := by
        simpa [uPrev, snoc_prefixVec_apply] using (hcore ⟨t.1 + 1, hlt⟩).1
      have hI_sub : { u : ℝ | 0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) } ⊆
          { u : ℝ | (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)).Nonempty } :=
        fun u hu ↦ nonempty_of_measure_ne_zero (Set.mem_ofPred_eq.mp hu).ne'
      have hdp : deriv (c t) (uStar t) + deriv (costToGoReal c S t uPrev) (uStar t) = 0 :=
        deriv_cost_add_deriv_costToGoReal_eq_zero huS hmin t hI_open hu_mem hI_sub
          (hc_diff t (uStar t)) (hf_diff t hlt).hasDerivAt
      have hfoc : deriv (c t) (uStar t) + b t * deriv (negLogSubVol S t uPrev) (uStar t) = 0 := by
        by_cases hg0 : deriv (negLogSubVol S t uPrev) (uStar t) = 0
        · rcases hsign t hlt with hpos | ⟨hf0, _⟩
          · rw [hg0, _root_.div_zero] at hpos; exact absurd hpos (lt_irrefl 0)
          · rw [hg0, mul_zero, add_zero]; linarith
        · rw [hb_formula t hlt hg0, div_mul_cancel₀ _ hg0]; exact hdp
      exact ppcStageObj_unique_min_of_deriv_eq_zero ht_core.1 ht_core.2
        (hI_eq.symm ▸ hI_open) (hc_diff t) (hc_conv t)
        (hI_eq.symm ▸ hg_diff) (hI_eq.symm ▸ hg_conv) (hb_pos t) (hI_eq.symm ▸ hu_mem) hfoc
    · have hEq : t.1 + 1 = T := by omega
      have hu_mem : uStar t ∈ { v : ℝ |
          (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev v)).Nonempty } :=
        ⟨suffixVec (t.1 + 1) t.2 uStar, by
          rw [mem_subsequentSet_iff, snoc_prefixVec_apply, joinVec_prefixVec_suffixVec]; exact huS⟩
      exact ppcStageObj_last_unique_min hEq (hb_pos t) ht_core.1 ht_core.2 (hc_conv t)
        (convex_feasibleSlice_of_convex hS_conv t uPrev) hu_mem
        (isMinOn_cost_last_of_isMinOn huS hmin hEq)
  have hppc_star : IsPPCTrajectory Set.univ c b S uStar :=
    (isPPCTrajectory_def Set.univ c b S uStar).mpr fun t ↦
      ⟨Set.mem_univ _, (hstep_uniq t (uStar t)).mpr rfl⟩
  have huniq : ∀ u : Fin T → ℝ, IsPPCTrajectory Set.univ c b S u ↔ u = uStar := by
    intro u
    refine ⟨fun hu ↦ ?_, fun hEq ↦ hEq ▸ hppc_star⟩
    have hind : ∀ k : ℕ, (hk : k < T) → u ⟨k, hk⟩ = uStar ⟨k, hk⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        let t : Fin T := ⟨k, hk⟩
        have hpref : prefixVec t.1 t.2.le u = prefixVec t.1 t.2.le uStar := by
          funext i; rw [prefixVec_apply, prefixVec_apply]
          exact ih i.1 i.2 (lt_of_lt_of_le i.2 t.2.le)
        have hmin_t := ((isPPCTrajectory_def Set.univ c b S u).mp hu t).2
        rw [hpref] at hmin_t
        exact (hstep_uniq t (u t)).mp hmin_t
    funext t; exact hind t.1 t.2
  exact ⟨b, hb_pos, hppc_star, huniq, hb_formula⟩

/-- Necessary and sufficient first-order condition for the existence of positive PPC tuning
parameters: given differentiable, strictly convex stage costs `c`, finite positive-volume slices
along an offline optimal trajectory `uStar ∈ positiveCore S`, and differentiable, strictly convex
negative log-volume barriers on each open positive-slice domain, strictly positive tuning
parameters `b : Fin T → ℝ` realizing `uStar` as a PPC trajectory on `Set.univ` exist iff at every
non-terminal step either `deriv (c t) (uStar t)` and `deriv (negLogSubVol S t uPrev) (uStar t)`
have opposite strict signs or both vanish. -/
theorem exists_pos_ppc_tuning_iff {T : ℕ} {c : Fin T → ℝ → ℝ}
    {S : Set (Fin T → ℝ)} {uStar : Fin T → ℝ}
    (huCore : uStar ∈ positiveCore S)
    (hmin : IsMinOn (fun v ↦ ∑ τ : Fin T, c τ (v τ)) S uStar)
    (hc_diff : ∀ t : Fin T, Differentiable ℝ (c t))
    (hc_conv : ∀ t : Fin T, StrictConvexOn ℝ Set.univ (c t))
    (hsnoc_top : ∀ (t : Fin T), t.1 + 1 < T → ∀ u : ℝ,
      volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc (prefixVec t.1 t.2.le uStar) u)) ≠ ⊤)
    (hreg : ∀ (t : Fin T), t.1 + 1 < T →
      let uPrev := prefixVec t.1 t.2.le uStar
      let I := { u : ℝ | 0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc uPrev u)) }
      let g := negLogSubVol S t uPrev
      IsOpen I ∧ DifferentiableOn ℝ g I ∧ StrictConvexOn ℝ I g) :
    (∃ b : Fin T → ℝ, (∀ t : Fin T, 0 < b t) ∧ IsPPCTrajectory Set.univ c b S uStar) ↔
      ∀ (t : Fin T), t.1 + 1 < T →
        deriv (c t) (uStar t) *
            deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t) < 0 ∨
          (deriv (c t) (uStar t) = 0 ∧
            deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t) = 0) := by
  classical
  rcases mem_positiveCore_iff.mp huCore with ⟨huS, hcore⟩
  have hI_eq : ∀ (t : Fin T), t.1 + 1 < T →
      { u : ℝ |
        0 < volume (subsequentSet S (t.1 + 1) t.2 (Fin.snoc (prefixVec t.1 t.2.le uStar) u)) ∧
          volume (subsequentSet S (t.1 + 1) t.2
            (Fin.snoc (prefixVec t.1 t.2.le uStar) u)) ≠ ⊤ } =
      { u : ℝ |
        0 < volume (subsequentSet S (t.1 + 1) t.2
          (Fin.snoc (prefixVec t.1 t.2.le uStar) u)) } := fun t hlt ↦ by
    ext u; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsnoc_top t hlt u⟩⟩
  have hu_mem : ∀ (t : Fin T), t.1 + 1 < T →
      uStar t ∈ { u : ℝ |
        0 < volume (subsequentSet S (t.1 + 1) t.2
          (Fin.snoc (prefixVec t.1 t.2.le uStar) u)) } := fun t hlt ↦ by
    simpa [snoc_prefixVec_apply] using (hcore ⟨t.1 + 1, hlt⟩).1
  constructor
  · rintro ⟨b, hb_pos, hppc⟩ t hlt
    rcases hreg t hlt with ⟨hI_open, hg_diff, hg_conv⟩
    have hmin_t := ((isPPCTrajectory_def Set.univ c b S uStar).mp hppc t).2
    have hfoc : deriv (c t) (uStar t) +
        b t * deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t) = 0 :=
      (ppcStageObj_unique_min_iff_deriv_eq_zero (hcore t).1 (hcore t).2
        (hI_eq t hlt ▸ hI_open) (hc_diff t) (hc_conv t)
        (hI_eq t hlt ▸ hg_diff) (hI_eq t hlt ▸ hg_conv) (hb_pos t)
        (hI_eq t hlt ▸ hu_mem t hlt)).mp hmin_t
    set c' := deriv (c t) (uStar t)
    set g' := deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t)
    by_cases hg0 : g' = 0
    · right; exact ⟨by rw [hg0, mul_zero, add_zero] at hfoc; exact hfoc, hg0⟩
    · left
      have hc' : c' = -(b t * g') := by linarith
      have hpos_prod : 0 < b t * (g' * g') := mul_pos (hb_pos t) (mul_self_pos.mpr hg0)
      calc c' * g' = -(b t * (g' * g')) := by rw [hc']; ring
        _ < 0 := neg_lt_zero.mpr hpos_prod
  · intro hcond
    let b : Fin T → ℝ := fun t ↦
      if _ : t.1 + 1 < T then
        if deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t) = 0 then 1
        else -deriv (c t) (uStar t) /
          deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t)
      else 1
    have hb_pos : ∀ t : Fin T, 0 < b t := by
      intro t; dsimp only [b]
      split_ifs with hlt hg0
      · exact zero_lt_one
      · rcases hcond t hlt with hneg | ⟨_, hg'⟩
        · set c' := deriv (c t) (uStar t)
          set g' := deriv (negLogSubVol S t (prefixVec t.1 t.2.le uStar)) (uStar t)
          have hrew : -c' / g' = (-(c' * g')) / (g' * g') := by field_simp [hg0]
          rw [hrew]
          exact div_pos (neg_pos.mpr hneg) (mul_self_pos.mpr hg0)
        · exact absurd hg' hg0
      · exact zero_lt_one
    refine ⟨b, hb_pos, (isPPCTrajectory_def Set.univ c b S uStar).mpr fun t ↦ ⟨Set.mem_univ _, ?_⟩⟩
    by_cases hlt : t.1 + 1 < T
    · rcases hreg t hlt with ⟨hI_open, hg_diff, hg_conv⟩
      refine (ppcStageObj_unique_min_iff_deriv_eq_zero (hcore t).1 (hcore t).2
        (hI_eq t hlt ▸ hI_open) (hc_diff t) (hc_conv t)
        (hI_eq t hlt ▸ hg_diff) (hI_eq t hlt ▸ hg_conv) (hb_pos t)
        (hI_eq t hlt ▸ hu_mem t hlt)).mpr ?_
      dsimp only [b]
      simp only [hlt, ↓reduceDIte]
      split_ifs with hg0
      · rcases hcond t hlt with hneg | ⟨hc0, _⟩
        · rw [hg0, mul_zero] at hneg; exact absurd hneg (lt_irrefl 0)
        · rw [hc0, hg0]; ring
      · rw [div_mul_cancel₀ _ hg0]; ring
    · have hEq : t.1 + 1 = T := by omega
      have hu_last : uStar t ∈ { v : ℝ |
          (subsequentSet S (t.1 + 1) t.2
            (Fin.snoc (prefixVec t.1 t.2.le uStar) v)).Nonempty } :=
        ⟨suffixVec (t.1 + 1) t.2 uStar, by
          rw [mem_subsequentSet_iff, snoc_prefixVec_apply, joinVec_prefixVec_suffixVec]; exact huS⟩
      exact (ppcStageObj_last_min_iff hEq (hb_pos t) (uStar t) (hcore t).1 (hcore t).2
        ⟨uStar t, hu_last⟩).mpr ⟨hu_last, isMinOn_cost_last_of_isMinOn huS hmin hEq⟩

end

end Papers.arxiv_2012_11261
