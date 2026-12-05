module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Elena Braverman, Conall Kelly, and Alexandra Rodkina, "Stabilization of cycles with stochastic
prediction-based and target-oriented control", arXiv:2012.11086 (v1),
https://arxiv.org/abs/2012.11086. Original paper copyright (c) 2020 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Cycles, Local Lipschitz Bounds, and Linear Expansions of Iterates

This module formalizes the deterministic cycle framework and iterate estimates used to analyze
pulsed stochastic target-oriented control (TOC) and prediction-based control (PBC) around periodic
orbits of a scalar map `f : ℝ → ℝ`.

## Main declarations

* `Papers.arxiv_2012_11086.cyclePt`, `Papers.arxiv_2012_11086.IsCycle`: cyclic indexing of a
  `d`-cycle and the periodicity relation `f (K i) = K (i + 1 mod d)`.
* `Papers.arxiv_2012_11086.CycleLocalLip`, `Papers.arxiv_2012_11086.CycleGlobalLip`,
  `Papers.arxiv_2012_11086.cycleLipConst`: local and global cycle Lipschitz hypotheses and the
  composite period Lipschitz constant `L(d) = ∏ i, max 1 (L i)`.
* `Papers.arxiv_2012_11086.iter_step_lip_of_cycleLocalLip`,
  `Papers.arxiv_2012_11086.iter_lip_of_cycleLocalLip`,
  `Papers.arxiv_2012_11086.iter_mul_lip_of_cycleLocalLip`: local Lipschitz bounds for intermediate
  iterates, the period iterate `f^[d]`, and multiples `f^[m * d]`.
* `Papers.arxiv_2012_11086.iter_step_globalLip_of_cycleGlobalLip`,
  `Papers.arxiv_2012_11086.iter_globalLip_of_cycleGlobalLip`,
  `Papers.arxiv_2012_11086.iter_mul_globalLip_of_cycleGlobalLip`: global Lipschitz bounds for
  iterates.
* `Papers.arxiv_2012_11086.exists_localLip_on_Ioo_of_hasDerivAt`,
  `Papers.arxiv_2012_11086.exists_localLip_of_hasDerivAt`: differentiability at a point yields
  vanishing excess over `|f'(K)|` on shrinking neighborhoods.
* `CycleLinearExp`, `exists_Ioo_mem_Icc_iff_abs_sub_lt`,
  `Papers.arxiv_2012_11086.cycleDerivProd`, `Papers.arxiv_2012_11086.cycleExpRadius`: first-order
  expansion around each cycle point, the product of derivatives `A(d) = ∏ i, A i`, and the
  contraction radius `u(d)`.
* `Papers.arxiv_2012_11086.iter_linearExp_of_cycleLinearExp`,
  `Papers.arxiv_2012_11086.iter_linearExp_on_cycleExpRadius`,
  `Papers.arxiv_2012_11086.iter_mul_linearExp_of_cycleLinearExp`: first-order expansions for
  `f^[d]` and `f^[m * d]`.
* `Papers.arxiv_2012_11086.CycleLinearExp.exists_cycleLocalLip`,
  `Papers.arxiv_2012_11086.cycleLinearExp_one_of_hasDerivAt`: bridges between local Lipschitz
  conditions, first-order expansions, and differentiability at a fixed point.

## Source correspondence

Formalized from Elena Braverman, Conall Kelly, and Alexandra Rodkina, *Stabilization of cycles with
stochastic prediction-based and target-oriented control*, `arXiv:2012.11086v1`, Section II and
Appendix:

* Assumption II.6 (Eq. (12)): `CycleLocalLip`
* Remark II.7: `exists_localLip_on_Ioo_of_hasDerivAt`, `exists_localLip_of_hasDerivAt`
* Lemma II.8 (Eqs. (13)–(14)): `cycleLipConst`, `iter_step_lip_of_cycleLocalLip`,
  `iter_lip_of_cycleLocalLip`
* Assumption II.9 (Eq. (15)): `CycleLinearExp`
* Lemma II.10 (Eqs. (16)–(17)): `cycleDerivProd`, `cycleExpRadius`,
  `iter_linearExp_of_cycleLinearExp`, `iter_linearExp_on_cycleExpRadius`

## Formalization notes

In `arXiv:2012.11086v1`, Assumption II.9 (Eq. (15)) prints `f^i(x)` on the left-hand side, while
Assumption II.6 (Eq. (12)) and the Appendix proof of Lemma II.10 use the single application `f(x)`
around each cycle point `K_i`. `CycleLinearExp` formalizes the intended single-step relation `f(x)`.
See `Papers/arxiv-2012.11086/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.«arxiv_2012_11086»

/-! ### Private auxiliary lemmas -/

private lemma prod_shift_range {d : ℕ} (hd : 0 < d) (F : Fin d → ℝ) (i : Fin d) :
    (∏ s ∈ Finset.range d, F ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩) = ∏ k : Fin d, F k := by
  refine Finset.prod_bij (fun s _ ↦ ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩) ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_univ _
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have hmod : (i.val + a) % d = (i.val + b) % d := congrArg Fin.val hab
    have hme : a ≡ b [MOD d] := Nat.ModEq.add_left_cancel' i.val hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hme
    exact hme
  · intro k _
    refine ⟨(k.val + d - i.val) % d, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    apply Fin.ext
    have hi : i.val ≤ k.val + d := by omega
    calc
      (i.val + (k.val + d - i.val) % d) % d
          = (i.val + (k.val + d - i.val)) % d := by rw [Nat.add_mod_mod]
      _ = (k.val + d) % d := by rw [Nat.add_sub_of_le hi]
      _ = k.val % d := Nat.add_mod_right k.val d
      _ = k.val := Nat.mod_eq_of_lt k.isLt
  · intro s _
    rfl

private lemma symmQuot_nonneg (φ : ℝ → ℝ) (c t : ℝ) :
    0 ≤ if t ≤ 0 then 0 else max (|φ (c + t)| / t) (|φ (c - t)| / t) := by
  split_ifs with ht
  · exact le_rfl
  · have ht' : 0 < t := lt_of_not_ge ht
    exact le_trans (div_nonneg (abs_nonneg _) ht'.le) (le_max_left _ _)

private lemma abs_le_symmQuot_mul {φ : ℝ → ℝ} {c : ℝ} (hφ0 : φ c = 0) (x : ℝ) :
    |φ x| ≤
      (if |x - c| ≤ 0 then 0
        else max (|φ (c + |x - c|)| / |x - c|) (|φ (c - |x - c|)| / |x - c|)) * |x - c| := by
  by_cases hx : x = c
  · subst hx
    simp [hφ0]
  · have ht : 0 < |x - c| := abs_pos.mpr (sub_ne_zero.mpr hx)
    rw [ite_eq_right (not_le.mpr ht)]
    rcases le_total c x with hcx | hxc
    · have h1 : c + |x - c| = x := by
        rw [abs_of_nonneg (sub_nonneg.mpr hcx)]
        ring
      calc
        |φ x| = (|φ (c + |x - c|)| / |x - c|) * |x - c| := by
          rw [h1, div_mul_cancel₀ _ ht.ne']
        _ ≤ max (|φ (c + |x - c|)| / |x - c|) (|φ (c - |x - c|)| / |x - c|) * |x - c| :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ht.le
    · have h1 : c - |x - c| = x := by
        rw [abs_of_nonpos (sub_nonpos.mpr hxc)]
        ring
      calc
        |φ x| = (|φ (c - |x - c|)| / |x - c|) * |x - c| := by
          rw [h1, div_mul_cancel₀ _ ht.ne']
        _ ≤ max (|φ (c + |x - c|)| / |x - c|) (|φ (c - |x - c|)| / |x - c|) * |x - c| :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le

private lemma exists_common_delta {d : ℕ} (hd : 0 < d) {ψ : Fin d → ℝ → ℝ}
    (hψ : ∀ i : Fin d, Filter.Tendsto (ψ i) (nhdsWithin 0 (Set.Ici 0)) (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ i : Fin d, ∀ s, 0 ≤ s → s < δ → |ψ i s| < ε := by
  have h1 : ∀ i : Fin d, ∃ δ > 0, ∀ s, 0 ≤ s → s < δ → |ψ i s| < ε := by
    intro i
    have ht := (Metric.tendsto_nhdsWithin_nhds.mp (hψ i)) ε hε
    rcases ht with ⟨δ, hδ, hspec⟩
    refine ⟨δ, hδ, fun s hs0 hsδ ↦ ?_⟩
    have hdist : dist s 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]
      exact hsδ
    simpa [Real.dist_eq] using hspec hs0 hdist
  choose δ hδ_pos hδ_spec using h1
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty δ, ?_, ?_⟩
  · exact (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_pos i
  · intro i s hs0 hs
    exact hδ_spec i s hs0 (lt_of_lt_of_le hs (Finset.inf'_le δ (Finset.mem_univ i)))

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact one_le_mul_of_one_le_of_one_le h1 h2

private lemma single_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) {a : ι} (ha : a ∈ s) : f a ≤ ∏ i ∈ s, f i := by
  classical
  rw [← Finset.mul_prod_erase s f ha]
  have h1 : 0 ≤ f a := le_trans zero_le_one (hf a ha)
  have h2 : 1 ≤ ∏ i ∈ s.erase a, f i :=
    one_le_prod_real (s.erase a) f fun i hi ↦ hf i (Finset.mem_of_mem_erase hi)
  exact le_mul_of_one_le_right h1 h2

private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hle : (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i :=
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hle hfs (le_trans hfa hga)

/-! ### 1. Cyclic indexing and `IsCycle` -/

/-- Periodic indexing of a `d`-tuple `K : Fin d → ℝ` for arbitrary natural indices modulo `d`. -/
def cyclePt {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ) (j : ℕ) : ℝ :=
  K ⟨j % d, Nat.mod_lt j hd⟩

theorem cyclePt_def {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ) (j : ℕ) :
    cyclePt hd K j = K ⟨j % d, Nat.mod_lt j hd⟩ := by
  rfl

@[simp]
theorem cyclePt_fin {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ) (i : Fin d) :
    cyclePt hd K i.val = K i := by
  simp [cyclePt, Nat.mod_eq_of_lt i.isLt]

@[simp]
theorem cyclePt_add_period {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ) (j : ℕ) :
    cyclePt hd K (j + d) = cyclePt hd K j := by
  simp [cyclePt, Nat.add_mod_right]

theorem cyclePt_add_mul_period {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ) (j m : ℕ) :
    cyclePt hd K (j + m * d) = cyclePt hd K j := by
  simp [cyclePt, Nat.add_mul_mod_self_right]

@[simp]
theorem cyclePt_zero {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ) :
    cyclePt hd K 0 = K ⟨0, hd⟩ := by
  simp [cyclePt]

theorem cyclePt_mod {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ) (j : ℕ) :
    cyclePt hd K (j % d) = cyclePt hd K j := by
  simp [cyclePt]

/-- Predicate asserting that `K : Fin d → ℝ` forms a `d`-cycle of `f`, i.e.
`f (K i) = K ((i + 1) mod d)` for all `i : Fin d`. -/
def IsCycle (f : ℝ → ℝ) {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ) : Prop :=
  ∀ i : Fin d, f (K i) = cyclePt hd K (i.val + 1)

theorem isCycle_def {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ} :
    IsCycle f hd K ↔ ∀ i : Fin d, f (K i) = cyclePt hd K (i.val + 1) :=
  Iff.rfl

theorem IsCycle.apply_cyclePt {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    (h : IsCycle f hd K) (j : ℕ) :
    f (cyclePt hd K j) = cyclePt hd K (j + 1) := by
  have h1 := h ⟨j % d, Nat.mod_lt j hd⟩
  simpa [cyclePt, Nat.add_mod] using h1

theorem IsCycle.iterate_cyclePt {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    (h : IsCycle f hd K) (m j : ℕ) :
    f^[m] (cyclePt hd K j) = cyclePt hd K (j + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, h.apply_cyclePt, Nat.add_assoc]

theorem IsCycle.iterate_period {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    (h : IsCycle f hd K) (i : Fin d) :
    f^[d] (K i) = K i := by
  rw [← cyclePt_fin hd K i, h.iterate_cyclePt, cyclePt_add_period, cyclePt_fin]

theorem IsCycle.iterate_mul_period {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    (h : IsCycle f hd K) (m : ℕ) (i : Fin d) :
    f^[m * d] (K i) = K i := by
  rw [← cyclePt_fin hd K i, h.iterate_cyclePt, cyclePt_add_mul_period, cyclePt_fin]

/-! ### 2. Local and global cycle Lipschitz conditions -/

/-- Local Lipschitz-type condition around each point of a `d`-cycle `K` with uniform radius `u₀`
and positive constants `L i`. -/
def CycleLocalLip (f : ℝ → ℝ) {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ)
    (u₀ : ℝ) (L : Fin d → ℝ) : Prop :=
  0 < u₀ ∧ IsCycle f hd K ∧ (∀ i : Fin d, 0 < L i) ∧
    (∀ i : Fin d, ∀ x, |x - K i| ≤ u₀ → |f x - cyclePt hd K (i.val + 1)| ≤ L i * |x - K i|)

theorem cycleLocalLip_def {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {L : Fin d → ℝ} :
    CycleLocalLip f hd K u₀ L ↔
      0 < u₀ ∧ IsCycle f hd K ∧ (∀ i : Fin d, 0 < L i) ∧
        (∀ i : Fin d, ∀ x, |x - K i| ≤ u₀ →
          |f x - cyclePt hd K (i.val + 1)| ≤ L i * |x - K i|) :=
  Iff.rfl

theorem CycleLocalLip.u0_pos {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {L : Fin d → ℝ} (h : CycleLocalLip f hd K u₀ L) : 0 < u₀ :=
  h.1

theorem CycleLocalLip.isCycle {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {L : Fin d → ℝ} (h : CycleLocalLip f hd K u₀ L) : IsCycle f hd K :=
  h.2.1

theorem CycleLocalLip.L_pos {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {L : Fin d → ℝ} (h : CycleLocalLip f hd K u₀ L) (i : Fin d) : 0 < L i :=
  h.2.2.1 i

theorem CycleLocalLip.bound {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {L : Fin d → ℝ} (h : CycleLocalLip f hd K u₀ L) (i : Fin d) {x : ℝ}
    (hx : |x - K i| ≤ u₀) : |f x - cyclePt hd K (i.val + 1)| ≤ L i * |x - K i| :=
  h.2.2.2 i x hx

theorem CycleLocalLip.bound_cyclePt {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {L : Fin d → ℝ} (h : CycleLocalLip f hd K u₀ L) (j : ℕ) {x : ℝ}
    (hx : |x - cyclePt hd K j| ≤ u₀) :
    |f x - cyclePt hd K (j + 1)| ≤ L ⟨j % d, Nat.mod_lt j hd⟩ * |x - cyclePt hd K j| := by
  have h1 := h.bound ⟨j % d, Nat.mod_lt j hd⟩ (by simpa [cyclePt] using hx)
  simpa [cyclePt, Nat.add_mod] using h1

/-- Global Lipschitz-type condition around each point of a `d`-cycle `K` with positive constants
`L i`. -/
def CycleGlobalLip (f : ℝ → ℝ) {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ) (L : Fin d → ℝ) : Prop :=
  IsCycle f hd K ∧ (∀ i : Fin d, 0 < L i) ∧
    (∀ i : Fin d, ∀ x, |f x - cyclePt hd K (i.val + 1)| ≤ L i * |x - K i|)

theorem cycleGlobalLip_def {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ} {L : Fin d → ℝ} :
    CycleGlobalLip f hd K L ↔
      IsCycle f hd K ∧ (∀ i : Fin d, 0 < L i) ∧
        (∀ i : Fin d, ∀ x, |f x - cyclePt hd K (i.val + 1)| ≤ L i * |x - K i|) :=
  Iff.rfl

theorem CycleGlobalLip.isCycle {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ} {L : Fin d → ℝ}
    (h : CycleGlobalLip f hd K L) : IsCycle f hd K :=
  h.1

theorem CycleGlobalLip.L_pos {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ} {L : Fin d → ℝ}
    (h : CycleGlobalLip f hd K L) (i : Fin d) : 0 < L i :=
  h.2.1 i

theorem CycleGlobalLip.bound {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ} {L : Fin d → ℝ}
    (h : CycleGlobalLip f hd K L) (i : Fin d) (x : ℝ) :
    |f x - cyclePt hd K (i.val + 1)| ≤ L i * |x - K i| :=
  h.2.2 i x

theorem CycleGlobalLip.bound_cyclePt {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {L : Fin d → ℝ} (h : CycleGlobalLip f hd K L) (j : ℕ) (x : ℝ) :
    |f x - cyclePt hd K (j + 1)| ≤ L ⟨j % d, Nat.mod_lt j hd⟩ * |x - cyclePt hd K j| := by
  have h1 := h.bound ⟨j % d, Nat.mod_lt j hd⟩ x
  simpa [cyclePt, Nat.add_mod] using h1

theorem CycleGlobalLip.toCycleLocalLip {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {L : Fin d → ℝ} (h : CycleGlobalLip f hd K L) {u₀ : ℝ} (hu₀ : 0 < u₀) :
    CycleLocalLip f hd K u₀ L :=
  ⟨hu₀, h.isCycle, h.L_pos, fun i x _ ↦ h.bound i x⟩

/-- Composite Lipschitz constant `L(d) = ∏ i, max 1 (L i)` over a `d`-cycle. -/
def cycleLipConst {d : ℕ} (L : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, max 1 (L i)

theorem cycleLipConst_def {d : ℕ} (L : Fin d → ℝ) :
    cycleLipConst L = ∏ i : Fin d, max 1 (L i) := by
  rfl

theorem one_le_cycleLipConst {d : ℕ} (L : Fin d → ℝ) : 1 ≤ cycleLipConst L :=
  one_le_prod_real Finset.univ (fun i ↦ max 1 (L i)) fun _ _ ↦ le_max_left 1 _

theorem cycleLipConst_pos {d : ℕ} (L : Fin d → ℝ) : 0 < cycleLipConst L :=
  lt_of_lt_of_le zero_lt_one (one_le_cycleLipConst L)

theorem prod_range_mul_prod_Ico_eq_cycleLipConst {d : ℕ} (hd : 0 < d) (L : Fin d → ℝ)
    (i : Fin d) {j : ℕ} (hj : j ≤ d) :
    (∏ s ∈ Finset.range j, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) *
      (∏ s ∈ Finset.Ico j d, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) =
    cycleLipConst L := by
  rw [Finset.prod_range_mul_prod_Ico _ hj]
  exact prod_shift_range hd (fun k ↦ max 1 (L k)) i

theorem prod_range_le_cycleLipConst {d : ℕ} (hd : 0 < d) (L : Fin d → ℝ)
    (i : Fin d) {j : ℕ} (hj : j ≤ d) :
    (∏ s ∈ Finset.range j, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) ≤
      cycleLipConst L := by
  have hq : 1 ≤ ∏ s ∈ Finset.Ico j d, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩) :=
    one_le_prod_real _ _ fun _ _ ↦ le_max_left 1 _
  have hp : 0 ≤ ∏ s ∈ Finset.range j, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩) :=
    Finset.prod_nonneg fun _ _ ↦ le_trans zero_le_one (le_max_left 1 _)
  rw [← prod_range_mul_prod_Ico_eq_cycleLipConst hd L i hj]
  exact le_mul_of_one_le_right hp hq

theorem le_cycleLipConst_mul_prod {d : ℕ} (L : Fin d → ℝ) (i : Fin d) :
    L i ≤ cycleLipConst L := by
  have h1 : max 1 (L i) ≤ ∏ k : Fin d, max 1 (L k) :=
    single_le_prod_real Finset.univ (fun k ↦ max 1 (L k))
      (fun k _ ↦ le_max_left 1 (L k)) (Finset.mem_univ i)
  exact le_trans (le_max_right 1 (L i)) h1

/-! ### 3. Lipschitz bounds for iterates and differentiability remark -/

/-- Inductive step-by-step local Lipschitz bounds for iterates `f^[j]` (`j ≤ d`) around any point
`K i` of a `d`-cycle satisfying `CycleLocalLip`. -/
theorem iter_step_lip_of_cycleLocalLip {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {u₀ : ℝ} {L : Fin d → ℝ}
    (h : CycleLocalLip f hd K u₀ L) (i : Fin d) {x : ℝ}
    (hx : |x - K i| ≤ u₀ / cycleLipConst L) {j : ℕ} (hj : j ≤ d) :
    |f^[j] x - cyclePt hd K (i.val + j)| ≤
      (∏ s ∈ Finset.range j, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) * |x - K i| ∧
    |f^[j] x - cyclePt hd K (i.val + j)| ≤
      u₀ / (∏ s ∈ Finset.Ico j d, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) ∧
    |f^[j] x - cyclePt hd K (i.val + j)| ≤ u₀ := by
  induction j with
  | zero =>
    have hIco :
        (∏ s ∈ Finset.Ico 0 d, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) =
          cycleLipConst L := by
      have h0 := prod_range_mul_prod_Ico_eq_cycleLipConst hd L i (Nat.zero_le d)
      rw [Finset.range_zero, Finset.prod_empty, one_mul] at h0
      exact h0
    refine ⟨by simp, ?_, ?_⟩
    · rw [hIco]
      simpa using hx
    · exact le_trans (by simpa using hx) (div_le_self h.u0_pos.le (one_le_cycleLipConst L))
  | succ j ih =>
    obtain ⟨ih1, _, ih3⟩ := ih (Nat.le_of_succ_le hj)
    have hstep := h.bound_cyclePt (i.val + j) ih3
    have hbound1 :
        |f^[j + 1] x - cyclePt hd K (i.val + (j + 1))| ≤
          (∏ s ∈ Finset.range (j + 1), max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) *
            |x - K i| := by
      rw [Function.iterate_succ_apply', ← Nat.add_assoc, Finset.prod_range_succ]
      have hL_le : L ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩ ≤
          max 1 (L ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩) := le_max_right 1 _
      have hmax_nn : 0 ≤ max 1 (L ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩) :=
        le_trans zero_le_one (le_max_left 1 _)
      calc
        |f (f^[j] x) - cyclePt hd K (i.val + j + 1)|
            ≤ L ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩ * |f^[j] x - cyclePt hd K (i.val + j)| :=
          hstep
        _ ≤ max 1 (L ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩) *
              ((∏ s ∈ Finset.range j, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) *
                |x - K i|) :=
          mul_le_mul hL_le ih1 (abs_nonneg _) hmax_nn
        _ = (∏ s ∈ Finset.range j, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) *
              max 1 (L ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩) * |x - K i| := by
          ring
    have hQ : 1 ≤ ∏ s ∈ Finset.Ico (j + 1) d, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩) :=
      one_le_prod_real _ _ fun _ _ ↦ le_max_left 1 _
    have hPQ := prod_range_mul_prod_Ico_eq_cycleLipConst hd L i hj
    have hbound2 :
        |f^[j + 1] x - cyclePt hd K (i.val + (j + 1))| ≤
          u₀ / (∏ s ∈ Finset.Ico (j + 1) d, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) := by
      refine le_trans hbound1 ?_
      have hQ_pos :
          0 < ∏ s ∈ Finset.Ico (j + 1) d, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩) :=
        lt_of_lt_of_le zero_lt_one hQ
      rw [le_div_iff₀ hQ_pos]
      calc
        (∏ s ∈ Finset.range (j + 1), max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩)) *
            |x - K i| *
            (∏ s ∈ Finset.Ico (j + 1) d, max 1 (L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩))
            = cycleLipConst L * |x - K i| := by
          rw [← hPQ]
          ring
        _ ≤ cycleLipConst L * (u₀ / cycleLipConst L) :=
          mul_le_mul_of_nonneg_left hx (cycleLipConst_pos L).le
        _ = u₀ := mul_div_cancel₀ u₀ (cycleLipConst_pos L).ne'
    exact ⟨hbound1, hbound2, le_trans hbound2 (div_le_self h.u0_pos.le hQ)⟩

/-- Local Lipschitz bound for the period iterate `f^[d]` around each point `K i` of a `d`-cycle:
`|f^[d] x - K i| ≤ cycleLipConst L * |x - K i|` whenever `|x - K i| ≤ u₀ / cycleLipConst L`. -/
theorem iter_lip_of_cycleLocalLip {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {u₀ : ℝ} {L : Fin d → ℝ}
    (h : CycleLocalLip f hd K u₀ L) (i : Fin d) {x : ℝ}
    (hx : |x - K i| ≤ u₀ / cycleLipConst L) :
    |f^[d] x - K i| ≤ cycleLipConst L * |x - K i| := by
  have hstep := (iter_step_lip_of_cycleLocalLip h i hx le_rfl).1
  rw [cyclePt_add_period, cyclePt_fin, prod_shift_range hd (fun k ↦ max 1 (L k)) i] at hstep
  exact hstep

/-- Local Lipschitz bound for multiples `f^[m * d]` of the period iterate around each cycle point
`K i`: `|f^[m * d] x - K i| ≤ (cycleLipConst L) ^ m * |x - K i|` whenever
`|x - K i| ≤ u₀ / (cycleLipConst L) ^ m`. -/
theorem iter_mul_lip_of_cycleLocalLip {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {u₀ : ℝ} {L : Fin d → ℝ}
    (h : CycleLocalLip f hd K u₀ L) (i : Fin d) (m : ℕ) {x : ℝ}
    (hx : |x - K i| ≤ u₀ / (cycleLipConst L) ^ m) :
    |f^[m * d] x - K i| ≤ (cycleLipConst L) ^ m * |x - K i| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hC1 : 1 ≤ cycleLipConst L := one_le_cycleLipConst L
    have hCpos : 0 < cycleLipConst L := cycleLipConst_pos L
    have hpow_le : (cycleLipConst L) ^ m ≤ (cycleLipConst L) ^ (m + 1) := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (pow_nonneg hCpos.le m) hC1
    have hx_m : |x - K i| ≤ u₀ / (cycleLipConst L) ^ m :=
      le_trans hx (div_le_div_of_nonneg_left h.u0_pos.le (pow_pos hCpos m) hpow_le)
    have hfm := ih hx_m
    have hfm_rad : |f^[m * d] x - K i| ≤ u₀ / cycleLipConst L := by
      calc
        |f^[m * d] x - K i| ≤ (cycleLipConst L) ^ m * |x - K i| := hfm
        _ ≤ (cycleLipConst L) ^ m * (u₀ / (cycleLipConst L) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hx (pow_nonneg hCpos.le m)
        _ = u₀ / cycleLipConst L := by
          rw [pow_succ]
          field_simp [hCpos.ne']
    have hstep := iter_lip_of_cycleLocalLip h i hfm_rad
    have hiter : f^[(m + 1) * d] x = f^[d] (f^[m * d] x) := by
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
    rw [hiter]
    calc
      |f^[d] (f^[m * d] x) - K i| ≤ cycleLipConst L * |f^[m * d] x - K i| := hstep
      _ ≤ cycleLipConst L * ((cycleLipConst L) ^ m * |x - K i|) :=
        mul_le_mul_of_nonneg_left hfm hCpos.le
      _ = (cycleLipConst L) ^ (m + 1) * |x - K i| := by
        rw [pow_succ']
        ring

/-- Global step-by-step Lipschitz bound for any iterate `f^[j]` under `CycleGlobalLip`. -/
theorem iter_step_globalLip_of_cycleGlobalLip {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {L : Fin d → ℝ} (h : CycleGlobalLip f hd K L)
    (i : Fin d) (x : ℝ) (j : ℕ) :
    |f^[j] x - cyclePt hd K (i.val + j)| ≤
      (∏ s ∈ Finset.range j, L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩) * |x - K i| := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc, Finset.prod_range_succ]
    calc
      |f (f^[j] x) - cyclePt hd K (i.val + j + 1)|
          ≤ L ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩ * |f^[j] x - cyclePt hd K (i.val + j)| :=
        h.bound_cyclePt (i.val + j) (f^[j] x)
      _ ≤ L ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩ *
            ((∏ s ∈ Finset.range j, L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩) * |x - K i|) :=
        mul_le_mul_of_nonneg_left ih (h.L_pos _).le
      _ = (∏ s ∈ Finset.range j, L ⟨(i.val + s) % d, Nat.mod_lt _ hd⟩) *
            L ⟨(i.val + j) % d, Nat.mod_lt _ hd⟩ * |x - K i| := by
        ring

/-- Global Lipschitz bound for the period iterate `f^[d]` under `CycleGlobalLip`. -/
theorem iter_globalLip_of_cycleGlobalLip {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {L : Fin d → ℝ} (h : CycleGlobalLip f hd K L)
    (i : Fin d) (x : ℝ) :
    |f^[d] x - K i| ≤ cycleLipConst L * |x - K i| := by
  have hstep := iter_step_globalLip_of_cycleGlobalLip h i x d
  rw [cyclePt_add_period, cyclePt_fin, prod_shift_range hd L i] at hstep
  have hprod : (∏ k : Fin d, L k) ≤ cycleLipConst L :=
    prod_le_prod_real Finset.univ L (fun k ↦ max 1 (L k))
      (fun k _ ↦ (h.L_pos k).le) (fun k _ ↦ le_max_right 1 (L k))
  exact le_trans hstep (mul_le_mul_of_nonneg_right hprod (abs_nonneg _))

/-- Global Lipschitz bound for multiples `f^[m * d]` of the period iterate under
`CycleGlobalLip`. -/
theorem iter_mul_globalLip_of_cycleGlobalLip {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {L : Fin d → ℝ} (h : CycleGlobalLip f hd K L)
    (i : Fin d) (m : ℕ) (x : ℝ) :
    |f^[m * d] x - K i| ≤ (cycleLipConst L) ^ m * |x - K i| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hiter : f^[(m + 1) * d] x = f^[d] (f^[m * d] x) := by
      rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply]
    rw [hiter]
    calc
      |f^[d] (f^[m * d] x) - K i| ≤ cycleLipConst L * |f^[m * d] x - K i| :=
        iter_globalLip_of_cycleGlobalLip h i (f^[m * d] x)
      _ ≤ cycleLipConst L * ((cycleLipConst L) ^ m * |x - K i|) :=
        mul_le_mul_of_nonneg_left ih (cycleLipConst_pos L).le
      _ = (cycleLipConst L) ^ (m + 1) * |x - K i| := by
        rw [pow_succ']
        ring

/-- If `f` is locally Lipschitz on `[K - u₀, K + u₀]` and differentiable at `K` with derivative
`A`, then there exists a nonnegative function `ε : ℝ → ℝ` with `ε(u) → 0` as `u → 0⁺` such that
`|f x - f K| ≤ (|A| + ε u) * |x - K|` for every `u ∈ (0, u₀)` and `|x - K| ≤ u`. -/
theorem exists_localLip_on_Ioo_of_hasDerivAt {f : ℝ → ℝ} {A K u₀ L : ℝ}
    (hu₀ : 0 < u₀) (hLip : ∀ x, |x - K| ≤ u₀ → |f x - f K| ≤ L * |x - K|)
    (hf : HasDerivAt f A K) :
    ∃ ε : ℝ → ℝ,
      (∀ u, 0 ≤ ε u) ∧
      Filter.Tendsto ε (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ u ∈ Set.Ioo 0 u₀, ∀ x, |x - K| ≤ u → |f x - f K| ≤ (|A| + ε u) * |x - K| := by
  let S : ℝ → Set ℝ := fun u ↦
    {r : ℝ | ∃ x, x ≠ K ∧ |x - K| ≤ min u u₀ ∧
      r = |f x - f K - A * (x - K)| / |x - K|}
  let ε : ℝ → ℝ := fun u ↦ if u ≤ 0 then 0 else sSup (S u)
  have hne : ∀ u > 0, (S u).Nonempty := by
    intro u hu
    have hm : 0 < min u u₀ := lt_min hu hu₀
    refine ⟨|f (K + min u u₀) - f K - A * (K + min u u₀ - K)| / |K + min u u₀ - K|,
      K + min u u₀, ?_, ?_, rfl⟩
    · linarith
    · rw [add_sub_cancel_left, abs_of_pos hm]
  have hbdd : ∀ u > 0, BddAbove (S u) := by
    intro u _
    refine ⟨L + |A|, ?_⟩
    rintro r ⟨x, hxne, hxu, rfl⟩
    have hxpos : 0 < |x - K| := abs_pos.mpr (sub_ne_zero.mpr hxne)
    rw [div_le_iff₀ hxpos]
    have hL := hLip x (le_trans hxu (min_le_right u u₀))
    calc
      |f x - f K - A * (x - K)| ≤ |f x - f K| + |A * (x - K)| := abs_sub _ _
      _ ≤ L * |x - K| + |A| * |x - K| := by
        rw [abs_mul]
        linarith
      _ = (L + |A|) * |x - K| := by ring
  have hmem_nonneg : ∀ u r, r ∈ S u → 0 ≤ r := by
    rintro u r ⟨x, _, _, rfl⟩
    exact div_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨ε, ?_, ?_, ?_⟩
  · intro u
    dsimp only [ε]
    split_ifs with hu
    · exact le_rfl
    · have hu' : 0 < u := lt_of_not_ge hu
      rcases hne u hu' with ⟨r, hr⟩
      exact le_trans (hmem_nonneg u r hr) (le_csSup (hbdd u hu') hr)
  · rw [Metric.tendsto_nhdsWithin_nhds]
    intro c hc
    have hlo := (Asymptotics.isLittleO_iff.mp hf.isLittleO) (half_pos hc)
    rw [Metric.eventually_nhds_iff] at hlo
    rcases hlo with ⟨δ, hδ, hspec⟩
    refine ⟨min δ u₀, lt_min hδ hu₀, fun u hu hu_dist ↦ ?_⟩
    have hu_pos : 0 < u := hu
    have hu_lt : u < min δ u₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hu_dist
      exact hu_dist
    have hε_nonneg : 0 ≤ ε u := by
      dsimp only [ε]
      rw [ite_eq_right (not_le.mpr hu_pos)]
      rcases hne u hu_pos with ⟨r, hr⟩
      exact le_trans (hmem_nonneg u r hr) (le_csSup (hbdd u hu_pos) hr)
    have hε_le : ε u ≤ c / 2 := by
      dsimp only [ε]
      rw [ite_eq_right (not_le.mpr hu_pos)]
      refine csSup_le (hne u hu_pos) ?_
      rintro r ⟨x, hxne, hxu, rfl⟩
      have hxpos : 0 < |x - K| := abs_pos.mpr (sub_ne_zero.mpr hxne)
      have hxδ : dist x K < δ := by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (le_trans hxu (min_le_left u u₀))
          (lt_of_lt_of_le hu_lt (min_le_left _ _))
      have hbound := hspec hxδ
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
      exact (div_le_iff₀ hxpos).mpr (by simpa [mul_comm] using hbound)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hε_nonneg]
    linarith
  · intro u hu x hx
    rcases hu with ⟨hu0, hu_lt⟩
    by_cases hxK : x = K
    · subst hxK
      simp
    · have hxpos : 0 < |x - K| := abs_pos.mpr (sub_ne_zero.mpr hxK)
      have hmem : |f x - f K - A * (x - K)| / |x - K| ∈ S u :=
        ⟨x, hxK, by rw [min_eq_left hu_lt.le]; exact hx, rfl⟩
      have hle : |f x - f K - A * (x - K)| / |x - K| ≤ ε u := by
        dsimp only [ε]
        rw [ite_eq_right (not_le.mpr hu0)]
        exact le_csSup (hbdd u hu0) hmem
      have hrem : |f x - f K - A * (x - K)| ≤ ε u * |x - K| := (div_le_iff₀ hxpos).mp hle
      calc
        |f x - f K| = |(f x - f K - A * (x - K)) + A * (x - K)| := by ring_nf
        _ ≤ |f x - f K - A * (x - K)| + |A * (x - K)| := abs_add_le _ _
        _ ≤ ε u * |x - K| + |A| * |x - K| := by
          rw [abs_mul]
          linarith
        _ = (|A| + ε u) * |x - K| := by ring

/-- If `f` is differentiable at `K` with derivative `A`, then on some neighborhood `(0, u₀)` there
exists a nonnegative function `ε : ℝ → ℝ` with `ε(u) → 0` as `u → 0⁺` such that
`|f x - f K| ≤ (|A| + ε u) * |x - K|` for all `u ∈ (0, u₀)` and `|x - K| ≤ u`. -/
theorem exists_localLip_of_hasDerivAt {f : ℝ → ℝ} {A K : ℝ} (hf : HasDerivAt f A K) :
    ∃ u₀ > 0, ∃ ε : ℝ → ℝ,
      (∀ u, 0 ≤ ε u) ∧
      Filter.Tendsto ε (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ u ∈ Set.Ioo 0 u₀, ∀ x, |x - K| ≤ u → |f x - f K| ≤ (|A| + ε u) * |x - K| := by
  have hlo := (Asymptotics.isLittleO_iff.mp hf.isLittleO) zero_lt_one
  rw [Metric.eventually_nhds_iff] at hlo
  rcases hlo with ⟨δ, hδ, hspec⟩
  have hLip : ∀ x, |x - K| ≤ δ / 2 → |f x - f K| ≤ (|A| + 1) * |x - K| := by
    intro x hx
    have hxδ : dist x K < δ := by
      rw [Real.dist_eq]
      linarith
    have hbound := hspec hxδ
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, smul_eq_mul, mul_comm (x - K) A] at hbound
    calc
      |f x - f K| = |(f x - f K - A * (x - K)) + A * (x - K)| := by ring_nf
      _ ≤ |f x - f K - A * (x - K)| + |A * (x - K)| := abs_add_le _ _
      _ ≤ |x - K| + |A| * |x - K| := by
        rw [abs_mul]
        linarith
      _ = (|A| + 1) * |x - K| := by ring
  exact ⟨δ / 2, half_pos hδ, exists_localLip_on_Ioo_of_hasDerivAt (half_pos hδ) hLip hf⟩

/-! ### 4. First-order cycle expansion and iterate expansion -/

/-- Equivalence between belonging to `[c - u, c + u]` for some `u ∈ (0, u₀)` and satisfying
`|x - c| < u₀`, linking the interval formulation of the cycle linear expansion hypothesis to open
balls around each cycle point. -/
theorem exists_Ioo_mem_Icc_iff_abs_sub_lt {u₀ c x : ℝ} (hu₀ : 0 < u₀) :
    (∃ u ∈ Set.Ioo 0 u₀, x ∈ Set.Icc (c - u) (c + u)) ↔ |x - c| < u₀ := by
  constructor
  · rintro ⟨u, ⟨_, hu⟩, hlo, hhi⟩
    exact lt_of_le_of_lt (abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩) hu
  · intro hx
    refine ⟨(|x - c| + u₀) / 2, ⟨by linarith [abs_nonneg (x - c)], by linarith⟩, ?_⟩
    have habs : |x - c| ≤ (|x - c| + u₀) / 2 := by linarith
    rcases abs_sub_le_iff.mp habs with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- First-order linear expansion around each point of a `d`-cycle `K` with linear coefficients
`A i`, remainders `φ i`, and nonnegative moduli `ψ i` vanishing as the distance tends to `0⁺`. -/
def CycleLinearExp (f : ℝ → ℝ) {d : ℕ} (hd : 0 < d) (K : Fin d → ℝ)
    (u₀ : ℝ) (A : Fin d → ℝ) (φ ψ : Fin d → ℝ → ℝ) : Prop :=
  0 < u₀ ∧ IsCycle f hd K ∧
    (∀ i : Fin d, ∀ t, 0 ≤ ψ i t) ∧
    (∀ i : Fin d, Filter.Tendsto (ψ i) (nhdsWithin 0 (Set.Ici 0)) (nhds 0)) ∧
    (∀ i : Fin d, ∀ x, |x - K i| < u₀ →
      f x = cyclePt hd K (i.val + 1) + A i * (x - K i) + φ i x ∧
      |φ i x| ≤ ψ i |x - K i| * |x - K i|)

theorem cycleLinearExp_def {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ} :
    CycleLinearExp f hd K u₀ A φ ψ ↔
      0 < u₀ ∧ IsCycle f hd K ∧
        (∀ i : Fin d, ∀ t, 0 ≤ ψ i t) ∧
        (∀ i : Fin d, Filter.Tendsto (ψ i) (nhdsWithin 0 (Set.Ici 0)) (nhds 0)) ∧
        (∀ i : Fin d, ∀ x, |x - K i| < u₀ →
          f x = cyclePt hd K (i.val + 1) + A i * (x - K i) + φ i x ∧
          |φ i x| ≤ ψ i |x - K i| * |x - K i|) :=
  Iff.rfl

theorem CycleLinearExp.u0_pos {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) : 0 < u₀ :=
  h.1

theorem CycleLinearExp.isCycle {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) : IsCycle f hd K :=
  h.2.1

theorem CycleLinearExp.psi_nonneg {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) (i : Fin d) (t : ℝ) : 0 ≤ ψ i t :=
  h.2.2.1 i t

theorem CycleLinearExp.psi_tendsto {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) (i : Fin d) :
    Filter.Tendsto (ψ i) (nhdsWithin 0 (Set.Ici 0)) (nhds 0) :=
  h.2.2.2.1 i

theorem CycleLinearExp.eq_linear_add {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) (i : Fin d) {x : ℝ} (hx : |x - K i| < u₀) :
    f x = cyclePt hd K (i.val + 1) + A i * (x - K i) + φ i x :=
  (h.2.2.2.2 i x hx).1

theorem CycleLinearExp.abs_phi_le {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) (i : Fin d) {x : ℝ} (hx : |x - K i| < u₀) :
    |φ i x| ≤ ψ i |x - K i| * |x - K i| :=
  (h.2.2.2.2 i x hx).2

theorem CycleLinearExp.abs_sub_le {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d} {K : Fin d → ℝ}
    {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) (i : Fin d) {x : ℝ} (hx : |x - K i| < u₀) :
    |f x - cyclePt hd K (i.val + 1)| ≤ (|A i| + ψ i |x - K i|) * |x - K i| := by
  have heq : f x - cyclePt hd K (i.val + 1) = A i * (x - K i) + φ i x := by
    linarith [h.eq_linear_add i hx]
  have hphi := h.abs_phi_le i hx
  rw [heq]
  calc
    |A i * (x - K i) + φ i x| ≤ |A i * (x - K i)| + |φ i x| := abs_add_le _ _
    _ ≤ |A i| * |x - K i| + ψ i |x - K i| * |x - K i| := by
      rw [abs_mul]
      linarith
    _ = (|A i| + ψ i |x - K i|) * |x - K i| := by ring

/-- Any map satisfying `CycleLinearExp` satisfies `CycleLocalLip` with Lipschitz constants
`|A i| + ε` on a sufficiently small positive radius `u₁ ∈ (0, u₀]`. -/
theorem CycleLinearExp.exists_cycleLocalLip {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u₁ ∈ Set.Ioc 0 u₀, CycleLocalLip f hd K u₁ (fun i ↦ |A i| + ε) := by
  rcases exists_common_delta hd h.psi_tendsto hε with ⟨δ, hδ, hspec⟩
  let u₁ : ℝ := min (u₀ / 2) (δ / 2)
  have hu₁_pos : 0 < u₁ := lt_min (half_pos h.u0_pos) (half_pos hδ)
  have hu₁_lt_u₀ : u₁ < u₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self h.u0_pos)
  have hu₁_lt_δ : u₁ < δ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
  refine ⟨u₁, ⟨hu₁_pos, hu₁_lt_u₀.le⟩, hu₁_pos, h.isCycle, fun i ↦ by positivity, ?_⟩
  intro i x hx
  have hxu₀ : |x - K i| < u₀ := lt_of_le_of_lt hx hu₁_lt_u₀
  have hψ_lt : ψ i |x - K i| < ε := by
    have h1 := hspec i |x - K i| (abs_nonneg _) (lt_of_le_of_lt hx hu₁_lt_δ)
    rwa [abs_of_nonneg (h.psi_nonneg i _)] at h1
  exact le_trans (h.abs_sub_le i hxu₀)
    (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

/-- Product of linear coefficients `A(d) = ∏ i, A i` along a `d`-cycle. -/
def cycleDerivProd {d : ℕ} (A : Fin d → ℝ) : ℝ :=
  ∏ i : Fin d, A i

theorem cycleDerivProd_def {d : ℕ} (A : Fin d → ℝ) :
    cycleDerivProd A = ∏ i : Fin d, A i := by
  rfl

@[simp]
theorem cycleDerivProd_one (A : Fin 1 → ℝ) : cycleDerivProd A = A 0 := by
  simp [cycleDerivProd]

/-- Contraction radius `u(d) = u / ∏ i, max (|A i| + ψ i u) 1` for the `d`-fold iterate
expansion. -/
noncomputable def cycleExpRadius {d : ℕ} (A : Fin d → ℝ) (ψ : Fin d → ℝ → ℝ) (u : ℝ) : ℝ :=
  u / ∏ i : Fin d, max (|A i| + ψ i u) 1

theorem cycleExpRadius_def {d : ℕ} (A : Fin d → ℝ) (ψ : Fin d → ℝ → ℝ) (u : ℝ) :
    cycleExpRadius A ψ u = u / ∏ i : Fin d, max (|A i| + ψ i u) 1 := by
  rfl

theorem cycleExpRadius_pos {d : ℕ} (A : Fin d → ℝ) (ψ : Fin d → ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    0 < cycleExpRadius A ψ u := by
  have hden : 1 ≤ ∏ i : Fin d, max (|A i| + ψ i u) 1 :=
    one_le_prod_real _ _ fun _ _ ↦ le_max_right _ 1
  exact div_pos hu (lt_of_lt_of_le zero_lt_one hden)

theorem cycleExpRadius_le {d : ℕ} (A : Fin d → ℝ) (ψ : Fin d → ℝ → ℝ) {u : ℝ} (hu : 0 ≤ u) :
    cycleExpRadius A ψ u ≤ u := by
  have hden : 1 ≤ ∏ i : Fin d, max (|A i| + ψ i u) 1 :=
    one_le_prod_real _ _ fun _ _ ↦ le_max_right _ 1
  exact div_le_self hu hden

private lemma iter_linearExp_telescope {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) {x : ℝ}
    (hx : ∀ j : Fin d, |f^[j.val] x - K j| < u₀) {k : ℕ} (hk : k ≤ d) :
    f^[k] x - cyclePt hd K k =
      (∏ s ∈ Finset.range k, A ⟨s % d, Nat.mod_lt s hd⟩) * (x - K ⟨0, hd⟩) +
      ∑ j ∈ Finset.range k,
        (∏ s ∈ Finset.Ico (j + 1) k, A ⟨s % d, Nat.mod_lt s hd⟩) *
          φ ⟨j % d, Nat.mod_lt j hd⟩ (f^[j] x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < d := hk
    let idx : Fin d := ⟨k, hk_lt⟩
    have hidx_mod : (⟨k % d, Nat.mod_lt k hd⟩ : Fin d) = idx := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hk_lt
    have hstep : f (f^[k] x) - cyclePt hd K (k + 1) =
        A idx * (f^[k] x - K idx) + φ idx (f^[k] x) := by
      have heq := h.eq_linear_add idx (hx idx)
      linarith
    have hih := ih (Nat.le_of_succ_le hk)
    rw [cyclePt_fin hd K idx] at hih
    rw [Function.iterate_succ_apply', hstep, hih, Finset.prod_range_succ, Finset.sum_range_succ,
      hidx_mod, Finset.Ico_self, Finset.prod_empty, one_mul]
    have hsum :
        A idx *
          (∑ j ∈ Finset.range k,
            (∏ s ∈ Finset.Ico (j + 1) k, A ⟨s % d, Nat.mod_lt s hd⟩) *
              φ ⟨j % d, Nat.mod_lt j hd⟩ (f^[j] x)) =
        ∑ j ∈ Finset.range k,
          (∏ s ∈ Finset.Ico (j + 1) (k + 1), A ⟨s % d, Nat.mod_lt s hd⟩) *
            φ ⟨j % d, Nat.mod_lt j hd⟩ (f^[j] x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j + 1 ≤ k := Finset.mem_range.mp hj
      rw [Finset.prod_Ico_succ_top hj_le, hidx_mod]
      ring
    linarith

/-- First-order linear expansion of the period iterate `f^[d]` around `K ⟨0, hd⟩` under
`CycleLinearExp`, proved unconditionally without requiring monotonicity of `ψ`. -/
theorem iter_linearExp_of_cycleLinearExp {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) :
    ∃ φbar ψbar : ℝ → ℝ,
      (∀ t, 0 ≤ ψbar t) ∧
      Filter.Tendsto ψbar (nhds 0) (nhds 0) ∧
      ∀ x,
        f^[d] x = K ⟨0, hd⟩ + cycleDerivProd A * (x - K ⟨0, hd⟩) + φbar x ∧
        |φbar x| ≤ ψbar |x - K ⟨0, hd⟩| * |x - K ⟨0, hd⟩| := by
  let K₀ : ℝ := K ⟨0, hd⟩
  let φbar : ℝ → ℝ := fun x ↦ f^[d] x - K₀ - cycleDerivProd A * (x - K₀)
  let ψbar : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 0 else max (|φbar (K₀ + t)| / t) (|φbar (K₀ - t)| / t)
  have hφ0 : φbar K₀ = 0 := by
    dsimp only [φbar, K₀]
    rw [h.isCycle.iterate_period ⟨0, hd⟩]
    ring
  refine ⟨φbar, ψbar, fun t ↦ symmQuot_nonneg φbar K₀ t, ?_, fun x ↦ ⟨by dsimp [φbar]; ring, ?_⟩⟩
  · rcases h.exists_cycleLocalLip zero_lt_one with ⟨u₁, ⟨hu₁_pos, hu₁_le⟩, hLip₁⟩
    let δ : ℝ := u₁ / 2
    have hδ_pos : 0 < δ := half_pos hu₁_pos
    have hδ_lt_u₀ : δ < u₀ := lt_of_lt_of_le (half_lt_self hu₁_pos) hu₁_le
    have hLip : CycleLocalLip f hd K δ (fun i ↦ |A i| + 1) :=
      ⟨hδ_pos, hLip₁.isCycle, hLip₁.L_pos,
        fun i x hx ↦ hLip₁.bound i (le_trans hx (half_lt_self hu₁_pos).le)⟩
    let C : ℝ := cycleLipConst (fun i ↦ |A i| + 1)
    have hC_pos : 0 < C := cycleLipConst_pos _
    have hphi_bound : ∀ x, |x - K₀| ≤ δ / C → x ≠ K₀ →
        |φbar x| / |x - K₀| ≤
          ∑ j ∈ Finset.range d,
            |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| *
              ψ ⟨j % d, Nat.mod_lt j hd⟩ |f^[j] x - cyclePt hd K j| * C := by
      intro x hx hxne
      have hxpos : 0 < |x - K₀| := abs_pos.mpr (sub_ne_zero.mpr hxne)
      have hstep_all : ∀ j : ℕ, j ≤ d →
          |f^[j] x - cyclePt hd K j| ≤ C * |x - K₀| ∧ |f^[j] x - cyclePt hd K j| ≤ δ := by
        intro j hj
        obtain ⟨h1, _, h3⟩ := iter_step_lip_of_cycleLocalLip hLip ⟨0, hd⟩ hx hj
        simp only [zero_add] at h1 h3
        have hP : (∏ s ∈ Finset.range j,
            max 1 ((fun i ↦ |A i| + 1) ⟨(0 + s) % d, Nat.mod_lt _ hd⟩)) ≤ C :=
          prod_range_le_cycleLipConst hd (fun i ↦ |A i| + 1) ⟨0, hd⟩ hj
        simp only [zero_add] at hP
        exact ⟨le_trans h1 (mul_le_mul_of_nonneg_right hP (abs_nonneg _)), h3⟩
      have hx_fin : ∀ j : Fin d, |f^[j.val] x - K j| < u₀ := by
        intro j
        have h2 := (hstep_all j.val j.isLt.le).2
        rw [cyclePt_fin] at h2
        exact lt_of_le_of_lt h2 hδ_lt_u₀
      have htel := iter_linearExp_telescope h hx_fin le_rfl
      have hprod_d : (∏ s ∈ Finset.range d, A ⟨s % d, Nat.mod_lt s hd⟩) = cycleDerivProd A := by
        have hs := prod_shift_range hd A ⟨0, hd⟩
        simpa [cycleDerivProd] using hs
      have hφeq : φbar x =
          ∑ j ∈ Finset.range d,
            (∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩) *
              φ ⟨j % d, Nat.mod_lt j hd⟩ (f^[j] x) := by
        have hcycd : cyclePt hd K d = K₀ := by
          have := cyclePt_add_period hd K 0
          simpa [K₀] using this
        dsimp only [φbar]
        rw [hcycd, hprod_d] at htel
        linarith
      rw [hφeq, div_le_iff₀ hxpos, Finset.sum_mul]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_lt : j < d := Finset.mem_range.mp hj
      have hj_mod : (⟨j % d, Nat.mod_lt j hd⟩ : Fin d) = ⟨j, hj_lt⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hj_lt
      have hK_eq : K ⟨j, hj_lt⟩ = cyclePt hd K j := (cyclePt_fin hd K ⟨j, hj_lt⟩).symm
      have h_abs_phi : |φ ⟨j % d, Nat.mod_lt j hd⟩ (f^[j] x)| ≤
          ψ ⟨j % d, Nat.mod_lt j hd⟩ |f^[j] x - cyclePt hd K j| * |f^[j] x - cyclePt hd K j| := by
        rw [hj_mod, ← hK_eq]
        exact h.abs_phi_le ⟨j, hj_lt⟩ (hx_fin ⟨j, hj_lt⟩)
      have h_dist_j : |f^[j] x - cyclePt hd K j| ≤ C * |x - K₀| :=
        (hstep_all j hj_lt.le).1
      rw [abs_mul]
      calc
        |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| *
            |φ ⟨j % d, Nat.mod_lt j hd⟩ (f^[j] x)|
            ≤ |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| *
              (ψ ⟨j % d, Nat.mod_lt j hd⟩ |f^[j] x - cyclePt hd K j| *
                |f^[j] x - cyclePt hd K j|) :=
          mul_le_mul_of_nonneg_left h_abs_phi (abs_nonneg _)
        _ ≤ |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| *
              (ψ ⟨j % d, Nat.mod_lt j hd⟩ |f^[j] x - cyclePt hd K j| * (C * |x - K₀|)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h_dist_j (h.psi_nonneg _ _)) (abs_nonneg _)
        _ = |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| *
              ψ ⟨j % d, Nat.mod_lt j hd⟩ |f^[j] x - cyclePt hd K j| * C * |x - K₀| := by
          ring
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    let M : ℝ := ∑ j ∈ Finset.range d,
      |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| * C
    have hM_nonneg : 0 ≤ M :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) hC_pos.le
    have hη_pos : 0 < ε / (M + 1) := div_pos hε (by linarith)
    rcases exists_common_delta hd h.psi_tendsto hη_pos with ⟨ρ, hρ, hρ_spec⟩
    refine ⟨min (δ / C) (ρ / C), lt_min (div_pos hδ_pos hC_pos) (div_pos hρ hC_pos), ?_⟩
    intro t ht
    rw [Real.dist_eq, sub_zero] at ht ⊢
    rw [abs_of_nonneg (symmQuot_nonneg φbar K₀ t)]
    by_cases ht0 : t ≤ 0
    · rw [ite_eq_left ht0]
      exact hε
    · have ht_pos : 0 < t := lt_of_not_ge ht0
      have ht_lt_δC : t < δ / C := by
        rw [abs_of_pos ht_pos] at ht
        exact lt_of_lt_of_le ht (min_le_left _ _)
      have ht_lt_ρC : t < ρ / C := by
        rw [abs_of_pos ht_pos] at ht
        exact lt_of_lt_of_le ht (min_le_right _ _)
      have hCt_lt_ρ : C * t < ρ := by
        calc
          C * t < C * (ρ / C) := mul_lt_mul_of_pos_left ht_lt_ρC hC_pos
          _ = ρ := mul_div_cancel₀ ρ hC_pos.ne'
      have hside : ∀ x, |x - K₀| = t → |φbar x| / t < ε := by
        intro x hx_eq
        have hx_le : |x - K₀| ≤ δ / C := hx_eq ▸ ht_lt_δC.le
        have hxne : x ≠ K₀ := fun h0 ↦ by
          rw [h0, sub_self, abs_zero] at hx_eq
          linarith
        have hb := hphi_bound x hx_le hxne
        rw [hx_eq] at hb
        have hsum_le :
            (∑ j ∈ Finset.range d,
              |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| *
                ψ ⟨j % d, Nat.mod_lt j hd⟩ |f^[j] x - cyclePt hd K j| * C) ≤
            M * (ε / (M + 1)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_lt : j < d := Finset.mem_range.mp hj
          obtain ⟨h1, _, _⟩ := iter_step_lip_of_cycleLocalLip hLip ⟨0, hd⟩ hx_le hj_lt.le
          simp only [zero_add] at h1
          have hP : (∏ s ∈ Finset.range j,
              max 1 ((fun i ↦ |A i| + 1) ⟨(0 + s) % d, Nat.mod_lt _ hd⟩)) ≤ C :=
            prod_range_le_cycleLipConst hd (fun i ↦ |A i| + 1) ⟨0, hd⟩ hj_lt.le
          simp only [zero_add] at hP
          have hdist : |f^[j] x - cyclePt hd K j| < ρ :=
            lt_of_le_of_lt
              (le_trans h1 (by rw [hx_eq]; exact mul_le_mul_of_nonneg_right hP ht_pos.le))
              hCt_lt_ρ
          have hψ_lt : ψ ⟨j % d, Nat.mod_lt j hd⟩ |f^[j] x - cyclePt hd K j| < ε / (M + 1) := by
            have h2 := hρ_spec ⟨j % d, Nat.mod_lt j hd⟩ |f^[j] x - cyclePt hd K j|
              (abs_nonneg _) hdist
            rwa [abs_of_nonneg (h.psi_nonneg _ _)] at h2
          calc
            |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| *
                ψ ⟨j % d, Nat.mod_lt j hd⟩ |f^[j] x - cyclePt hd K j| * C
                ≤ |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| *
                    (ε / (M + 1)) * C := by
              gcongr
            _ = |∏ s ∈ Finset.Ico (j + 1) d, A ⟨s % d, Nat.mod_lt s hd⟩| * C *
                  (ε / (M + 1)) := by
              ring
        have hM_lt : M * (ε / (M + 1)) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
        exact lt_of_le_of_lt (le_trans hb hsum_le) hM_lt
      rw [ite_eq_right ht0]
      refine max_lt (hside (K₀ + t) ?_) (hside (K₀ - t) ?_)
      · rw [add_sub_cancel_left, abs_of_pos ht_pos]
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
  · exact abs_le_symmQuot_mul hφ0 x

/-- Interval-restricted form of `iter_linearExp_of_cycleLinearExp` on
`[K ⟨0, hd⟩ - cycleExpRadius A ψ u, K ⟨0, hd⟩ + cycleExpRadius A ψ u]` for every `u ∈ (0, 1)`. -/
theorem iter_linearExp_on_cycleExpRadius {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) :
    ∃ φbar ψbar : ℝ → ℝ,
      (∀ t, 0 ≤ ψbar t) ∧
      Filter.Tendsto ψbar (nhds 0) (nhds 0) ∧
      ∀ u ∈ Set.Ioo 0 1,
        ∀ x ∈ Set.Icc (K ⟨0, hd⟩ - cycleExpRadius A ψ u)
            (K ⟨0, hd⟩ + cycleExpRadius A ψ u),
          f^[d] x = K ⟨0, hd⟩ + cycleDerivProd A * (x - K ⟨0, hd⟩) + φbar x ∧
          |φbar x| ≤ ψbar |x - K ⟨0, hd⟩| * |x - K ⟨0, hd⟩| := by
  rcases iter_linearExp_of_cycleLinearExp h with ⟨φbar, ψbar, hnonneg, htend, hall⟩
  exact ⟨φbar, ψbar, hnonneg, htend, fun _ _ x _ ↦ hall x⟩

/-- Any multiple `f^[m * d]` of the period iterate admits a `1`-cycle `CycleLinearExp` at
`K ⟨0, hd⟩` with derivative `(cycleDerivProd A) ^ m`. -/
theorem iter_mul_linearExp_of_cycleLinearExp {f : ℝ → ℝ} {d : ℕ} {hd : 0 < d}
    {K : Fin d → ℝ} {u₀ : ℝ} {A : Fin d → ℝ} {φ ψ : Fin d → ℝ → ℝ}
    (h : CycleLinearExp f hd K u₀ A φ ψ) (m : ℕ) :
    ∃ φm ψm : Fin 1 → ℝ → ℝ,
      CycleLinearExp (f^[m * d]) Nat.zero_lt_one (fun _ ↦ K ⟨0, hd⟩) u₀
        (fun _ ↦ (cycleDerivProd A) ^ m) φm ψm := by
  cases m with
  | zero =>
    refine ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, h.u0_pos, ?_, fun _ _ ↦ le_rfl,
      fun _ ↦ tendsto_const_nhds, ?_⟩
    · intro i
      simp [cyclePt]
    · intro i x _
      simp [cyclePt]
  | succ m =>
    have hm : 0 < m + 1 := Nat.succ_pos m
    rcases iter_linearExp_of_cycleLinearExp h with ⟨φ1, ψ1, hψ1_nn, hψ1_t, h1⟩
    have hrep : CycleLinearExp (f^[d]) hm (fun _ ↦ K ⟨0, hd⟩) u₀
        (fun _ ↦ cycleDerivProd A) (fun _ ↦ φ1) (fun _ ↦ ψ1) := by
      refine ⟨h.u0_pos, ?_, fun _ ↦ hψ1_nn,
        fun _ ↦ hψ1_t.mono_left nhdsWithin_le_nhds, ?_⟩
      · intro i
        simpa [cyclePt] using h.isCycle.iterate_period ⟨0, hd⟩
      · intro i x _
        simpa [cyclePt] using h1 x
    rcases iter_linearExp_of_cycleLinearExp hrep with ⟨φm, ψm, hψm_nn, hψm_t, hm_exp⟩
    have hiter : (f^[d])^[m + 1] = f^[(m + 1) * d] := by
      rw [← Function.iterate_mul, Nat.mul_comm]
    have hderiv : cycleDerivProd (fun (_ : Fin (m + 1)) ↦ cycleDerivProd A) =
        (cycleDerivProd A) ^ (m + 1) := by
      simp [cycleDerivProd]
    refine ⟨fun _ ↦ φm, fun _ ↦ ψm, h.u0_pos, ?_, fun _ ↦ hψm_nn,
      fun _ ↦ hψm_t.mono_left nhdsWithin_le_nhds, ?_⟩
    · intro i
      simpa [cyclePt] using h.isCycle.iterate_mul_period (m + 1) ⟨0, hd⟩
    · intro i x _
      have hx := hm_exp x
      rw [hiter, hderiv] at hx
      simpa [cyclePt] using hx

/-- Differentiability of `f` at a fixed point `K` with derivative `A` implies `CycleLinearExp`
for the `1`-cycle `K`. -/
theorem cycleLinearExp_one_of_hasDerivAt {f : ℝ → ℝ} {A K : ℝ}
    (hK : f K = K) (hf : HasDerivAt f A K) :
    ∃ (u₀ : ℝ) (φ ψ : Fin 1 → ℝ → ℝ),
      CycleLinearExp f Nat.zero_lt_one (fun _ ↦ K) u₀ (fun _ ↦ A) φ ψ := by
  let φ0 : ℝ → ℝ := fun x ↦ f x - K - A * (x - K)
  let ψ0 : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 0 else max (|φ0 (K + t)| / t) (|φ0 (K - t)| / t)
  have hφ0 : φ0 K = 0 := by
    dsimp only [φ0]
    rw [hK]
    ring
  have hψ0_t : Filter.Tendsto ψ0 (nhdsWithin 0 (Set.Ici 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hlo := (Asymptotics.isLittleO_iff.mp hf.isLittleO) (half_pos hε)
    rw [Metric.eventually_nhds_iff] at hlo
    rcases hlo with ⟨δ, hδ, hspec⟩
    refine ⟨δ, hδ, fun t ht0 ht_dist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht0] at ht_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (symmQuot_nonneg φ0 K t)]
    by_cases ht : t ≤ 0
    · rw [ite_eq_left ht]
      exact hε
    · have ht_pos : 0 < t := lt_of_not_ge ht
      have hside : ∀ x, |x - K| = t → |φ0 x| / t < ε := by
        intro x hx
        have hdist : dist x K < δ := by
          rw [Real.dist_eq, hx]
          exact ht_dist
        have hb := hspec hdist
        rw [Real.norm_eq_abs, Real.norm_eq_abs, hK] at hb
        have h1 : |φ0 x| / t ≤ ε / 2 := by
          rw [div_le_iff₀ ht_pos]
          simpa [φ0, hx, mul_comm] using hb
        linarith
      rw [ite_eq_right ht]
      refine max_lt (hside (K + t) ?_) (hside (K - t) ?_)
      · rw [add_sub_cancel_left, abs_of_pos ht_pos]
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
  refine ⟨1, fun _ ↦ φ0, fun _ ↦ ψ0, zero_lt_one, ?_, fun _ t ↦ symmQuot_nonneg φ0 K t,
    fun _ ↦ hψ0_t, ?_⟩
  · intro i
    simpa [cyclePt] using hK
  · intro i x _
    refine ⟨by simp [cyclePt, φ0], ?_⟩
    exact abs_le_symmQuot_mul hφ0 x

end Papers.«arxiv_2012_11086»

end
