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

public import Papers.arxiv_2012_15457.FreeSemigroupPressure

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Compactness.Compact

/-!
# Inverse Skew-Product Pressure and Inversion Symmetry of Free Semigroup Pressure

This module formalizes Section 5 (together with the proof of the main inversion theorem from
Section 1) of Yinan Zheng and Qian Xiao, *Topological $R$-pressure and topological pressure of
free semigroup actions* (`arXiv:2012.15457v1`), under standard Lean axioms:

1. **Homeomorphism action and skew-product homeomorphism $(F, F^{-1})$**: `semigroupHomeomorph`,
   `singleton_mul_shiftWindow`, `skewProductHomeomorph`, `skewProductHomeomorph_symm_apply`,
   `skewProductHomeomorph_symm_iterate`, and
   `skewProductHomeomorph_symm_iterate_eq_semigroupHomeomorph_symm`.
2. **Single-map metric partition sums and homeomorphism pressure inversion**:
   `IsSingleSeparated`, `IsSingleSpanning`, `singleSepPartitionSum`, `singleSpanPartitionSum`,
   metric recovery of Bowen--Walters `Dynamics.topologicalPressure`, and
   `topologicalPressure_homeomorph_symm`.
3. **Inverse skew-product topological pressure formula and free semigroup pressure inversion**:
   `le_singleSepPartitionSum_skewProductHomeomorph_symm`,
   `singleSpanPartitionSum_skewProductHomeomorph_symm_le`,
   `topologicalPressure_skewProductHomeomorph_symm`, `freeSemigroupPressure_inv`,
   `freeSemigroupSepPressure_inv`, and `freeSemigroupPressure_inv_zero`.

## Main declarations

- `Papers.«arxiv-2012.15457».semigroupHomeomorph`,
  `Papers.«arxiv-2012.15457».skewProductHomeomorph`,
  `Papers.«arxiv-2012.15457».skewProductHomeomorph_symm_iterate`.
- `Papers.«arxiv-2012.15457».IsSingleSeparated`, `Papers.«arxiv-2012.15457».IsSingleSpanning`,
  `Papers.«arxiv-2012.15457».singleSepPartitionSum`,
  `Papers.«arxiv-2012.15457».singleSpanPartitionSum`,
  `Papers.«arxiv-2012.15457».iSup_expGrowthSup_singleSepPartitionSum`,
  `Papers.«arxiv-2012.15457».iSup_expGrowthSup_singleSpanPartitionSum`,
  `Papers.«arxiv-2012.15457».topologicalPressure_homeomorph_symm`.
- `Papers.«arxiv-2012.15457».le_singleSepPartitionSum_skewProductHomeomorph_symm`,
  `Papers.«arxiv-2012.15457».singleSpanPartitionSum_skewProductHomeomorph_symm_le`,
  `Papers.«arxiv-2012.15457».topologicalPressure_skewProductHomeomorph_symm`,
  `Papers.«arxiv-2012.15457».freeSemigroupPressure_inv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.15457v1`), Section 1
lines 155--160 and Section 5 lines 809--899:

- Lines 814--828 ($F$ and $F^{-1}$ on $\Sigma_m \times X$, inverse iterate formula $F^{-n}$):
  `semigroupHomeomorph`, `skewProductHomeomorph`, `skewProductHomeomorph_symm_apply`,
  `skewProductHomeomorph_symm_iterate`,
  `skewProductHomeomorph_symm_iterate_eq_semigroupHomeomorph_symm`.
- Lines 846--851 (Lemma 5.2, `\label{lem:skewleft2}`):
  `le_singleSepPartitionSum_skewProductHomeomorph_symm` (proved for all `ε ≤ 1 / 2` without
  requiring `0 ≤ ε`).
- Lines 854--860 (Lemma 5.3, `\label{lem:skewright2}`):
  `singleSpanPartitionSum_skewProductHomeomorph_symm_le`.
- Lines 831--841 and 863--874 (Theorem 5.1, `\label{33}`):
  `topologicalPressure_skewProductHomeomorph_symm`.
- Lines 879--882 ($P_D(F^{-1}, g) = P_D(F, g)$ for a homeomorphism $F$):
  `singleSepPartitionSum_homeomorph_symm`, `singleSpanPartitionSum_homeomorph_symm`,
  `topologicalPressure_homeomorph_symm`.
- Lines 155--160 and 878--894 (Theorem 1.5, `\label{0000}`):
  `freeSemigroupPressure_inv`, `freeSemigroupSepPressure_inv`, `freeSemigroupPressure_inv_zero`.

## Formalization notes

On line 827, $f^{-1}_{\overline{\omega|_{[-n, -1]}}}$ denotes the inverse of the
forward composite $f_{\overline{\omega|_{[-n, -1]}}}$, which equals the action of the inverse
generators $(f_0^{-1}, \ldots, f_{m-1}^{-1})$ along the unreversed word $\omega|_{[-n, -1]}$,
matching line 826 ($f^{-1}_{\omega_{-n}} \cdots f^{-1}_{\omega_{-1}}$); both forms are proved in
`skewProductHomeomorph_symm_iterate` and
`skewProductHomeomorph_symm_iterate_eq_semigroupHomeomorph_symm`.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology UniformSpace
open scoped Uniformity SetRel NNReal

namespace Papers.arxiv_2012_15457

section AuxLemmas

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

private lemma ereal_coe_add_cancel_left (c : ℝ) {x y : EReal}
    (h : (c : EReal) + x = (c : EReal) + y) : x = y := by
  induction x <;> induction y <;> simp_all [← EReal.coe_add]

private lemma exists_abs_le_of_continuous {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (ψ : C(Y, ℝ)) : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Y, |ψ y| ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isCompact_univ.image ψ.continuous).isBounded
  refine ⟨max M 0, le_max_right _ _, fun y ↦ (?_ : |ψ y| ≤ M).trans (le_max_left _ _)⟩
  simpa [Real.norm_eq_abs] using hM (ψ y) (mem_image_of_mem ψ (mem_univ y))

private lemma expGrowthSup_nat_pow_mul {m : ℕ} [NeZero m] (v : ℕ → ℝ≥0∞) :
    expGrowthSup (fun n ↦ (m : ℝ≥0∞) ^ n * v n) = (Real.log m : EReal) + expGrowthSup v := by
  have hlog : ENNReal.log (m : ℝ≥0∞) = (Real.log m : EReal) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos (Nat.cast_pos.mpr (NeZero.pos m))]
  let u : ℕ → ℝ≥0∞ := fun n ↦ (m : ℝ≥0∞) ^ n
  have hu_sup : expGrowthSup u = (Real.log m : EReal) := expGrowthSup_pow.trans hlog
  have hu_inf : expGrowthInf u = (Real.log m : EReal) := expGrowthInf_pow.trans hlog
  change expGrowthSup (u * v) = (Real.log m : EReal) + expGrowthSup v
  exact le_antisymm ((expGrowthSup_mul_le (.inl (hu_sup ▸ EReal.coe_ne_bot _))
    (.inl (hu_sup ▸ EReal.coe_ne_top _))).trans_eq (by rw [hu_sup]))
    (hu_inf ▸ le_expGrowthSup_mul')

private lemma finset_sum_iSup_le {α : Type*} (I : Finset α) {ι : α → Type*}
    [∀ a, Nonempty (ι a)] (g : (a : α) → ι a → ℝ≥0∞) :
    (∑ a ∈ I, ⨆ b : ι a, g a b) ≤ ⨆ c : (∀ a, ι a), ∑ a ∈ I, g a (c a) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a₀ s ha₀ ih =>
    rw [Finset.sum_insert ha₀]; refine (add_le_add_right ih _).trans ?_; rw [ENNReal.iSup_add]
    refine iSup_le fun b ↦ (ENNReal.add_iSup _).le.trans (iSup_le fun c ↦ ?_)
    have hsum : g a₀ b + ∑ a ∈ s, g a (c a) =
        ∑ a ∈ insert a₀ s, g a (Function.update c a₀ b a) := by
      rw [Finset.sum_insert ha₀, Function.update_self]
      exact congrArg (g a₀ b + ·) (Finset.sum_congr rfl fun a has ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem has ha₀)])
    exact hsum ▸ le_iSup (fun c' : (∀ a, ι a) ↦ ∑ a ∈ insert a₀ s, g a (c' a))
      (Function.update c a₀ b)

private lemma iInf_prod_add_le {β γ : Type*} (u : β → ℝ≥0∞) (v : γ → ℝ≥0∞) :
    (⨅ b : β, ⨅ c : γ, (u b + v c)) ≤ (⨅ b : β, u b) + ⨅ c : γ, v c := by
  rcases eq_top_or_lt_top (⨅ b : β, u b) with hu_top | hu_lt
  · rw [hu_top, top_add]; exact le_top
  rcases eq_top_or_lt_top (⨅ c : γ, v c) with hv_top | hv_lt
  · rw [hv_top, add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ2 : (0 : ℝ≥0∞) < ((δ / 2 : ℝ≥0) : ℝ≥0∞) := ENNReal.coe_pos.mpr (half_pos hδ)
  obtain ⟨b₀, hb₀⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hu_lt.ne hδ2.ne')
  obtain ⟨c₀, hc₀⟩ := iInf_lt_iff.mp (ENNReal.lt_add_right hv_lt.ne hδ2.ne')
  have hhalf : ((δ / 2 : ℝ≥0) : ℝ≥0∞) + ((δ / 2 : ℝ≥0) : ℝ≥0∞) = (δ : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, add_halves]
  calc (⨅ b : β, ⨅ c : γ, (u b + v c)) ≤ u b₀ + v c₀ := (iInf_le _ b₀).trans (iInf_le _ c₀)
    _ ≤ ((⨅ b : β, u b) + ((δ / 2 : ℝ≥0) : ℝ≥0∞)) +
          ((⨅ c : γ, v c) + ((δ / 2 : ℝ≥0) : ℝ≥0∞)) := add_le_add hb₀.le hc₀.le
    _ = ((⨅ b : β, u b) + ⨅ c : γ, v c) +
          (((δ / 2 : ℝ≥0) : ℝ≥0∞) + ((δ / 2 : ℝ≥0) : ℝ≥0∞)) := by ac_rfl
    _ = ((⨅ b : β, u b) + ⨅ c : γ, v c) + (δ : ℝ≥0∞) := by rw [hhalf]

private lemma iInf_finset_sum_le {α : Type*} (I : Finset α) {ι : α → Type*}
    [∀ a, Nonempty (ι a)] (g : (a : α) → ι a → ℝ≥0∞) :
    (⨅ c : (∀ a, ι a), ∑ a ∈ I, g a (c a)) ≤ ∑ a ∈ I, ⨅ b : ι a, g a b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a₀ s ha₀ ih =>
    rw [Finset.sum_insert ha₀]
    refine le_trans ?_ ((iInf_prod_add_le (g a₀) (fun c : (∀ a, ι a) ↦ ∑ a ∈ s, g a (c a))).trans
      (add_le_add_right ih _))
    refine le_iInf fun b ↦ le_iInf fun c ↦ ?_
    have hsum : ∑ a ∈ insert a₀ s, g a (Function.update c a₀ b a) =
        g a₀ b + ∑ a ∈ s, g a (c a) := by
      rw [Finset.sum_insert ha₀, Function.update_self]
      exact congrArg (g a₀ b + ·) (Finset.sum_congr rfl fun a has ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem has ha₀)])
    exact (iInf_le (fun c' : (∀ a, ι a) ↦ ∑ a ∈ insert a₀ s, g a (c' a))
      (Function.update c a₀ b)).trans_eq hsum

private lemma le_ofReal_mul_sum_iInf {α : Type*} (I : Finset α) {ι : α → Type*}
    [∀ a, Nonempty (ι a)] (g : (a : α) → ι a → ℝ≥0∞) {K : ℝ} (hK : 0 < K) {L : ℝ≥0∞}
    (h : ∀ c : (∀ a, ι a), L ≤ ENNReal.ofReal K * ∑ a ∈ I, g a (c a)) :
    L ≤ ENNReal.ofReal K * ∑ a ∈ I, ⨅ b : ι a, g a b := by
  let cK : ℝ≥0∞ := ENNReal.ofReal K; let dK : ℝ≥0∞ := ENNReal.ofReal K⁻¹
  have hcd : cK * dK = 1 := by
    rw [← ENNReal.ofReal_mul hK.le, mul_inv_cancel₀ hK.ne', ENNReal.ofReal_one]
  have hd : dK * L ≤ ⨅ c : (∀ a, ι a), ∑ a ∈ I, g a (c a) := le_iInf fun c ↦ by
    calc dK * L ≤ dK * (cK * ∑ a ∈ I, g a (c a)) := mul_le_mul_right (h c) dK
      _ = ∑ a ∈ I, g a (c a) := by rw [← mul_assoc, mul_comm dK cK, hcd, one_mul]
  calc L = cK * (dK * L) := by rw [← mul_assoc, hcd, one_mul]
    _ ≤ cK * ∑ a ∈ I, ⨅ b : ι a, g a b := mul_le_mul_right (hd.trans (iInf_finset_sum_le I g)) cK

private lemma finset_sum_image_le_ennreal {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (w : β → ℝ≥0∞) : ∑ y ∈ s.image g, w y ≤ ∑ x ∈ s, w (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]; exact ih.trans (self_le_add_left _ _)
    · rw [Finset.sum_insert hmem]; exact add_le_add_right ih _

private def closedDistRel {Y : Type*} [PseudoMetricSpace Y] (ε : ℝ) : SetRel Y Y :=
  {p : Y × Y | dist p.1 p.2 ≤ ε}

private lemma closedDistRel_mem_uniformity {Y : Type*} [PseudoMetricSpace Y] {ε : ℝ}
    (hε : 0 < ε) : closedDistRel (Y := Y) ε ∈ 𝓤 Y :=
  Filter.mem_of_superset (Metric.dist_mem_uniformity hε)
    fun p (hp : dist p.1 p.2 < ε) ↦ show dist p.1 p.2 ≤ ε from le_of_lt hp

private lemma exists_lt_dist_of_isDynNetIn_closedDistRel {Y : Type*} [PseudoMetricSpace Y]
    {T : Y → Y} {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ} {s : Finset Y}
    (hs : Dynamics.IsDynNetIn T Set.univ (closedDistRel ε) n (s : Set Y))
    {x y : Y} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
    ∃ k < n, ε < dist (T^[k] x) (T^[k] y) := by
  by_contra hnot; push Not at hnot
  have hself : x ∈ (Dynamics.dynEntourage T (closedDistRel ε) n).inv.ball x :=
    Dynamics.mem_dynEntourage.mpr fun _ _ ↦ by simp [closedDistRel, hε]
  have hyx : x ∈ (Dynamics.dynEntourage T (closedDistRel ε) n).inv.ball y :=
    Dynamics.mem_dynEntourage.mpr fun k hk ↦ by
      change dist (T^[k] y) (T^[k] x) ≤ ε; rw [dist_comm]; exact hnot k hk
  exact hxy (PairwiseDisjoint.elim_set hs.2 hx hy x hself hyx)

private lemma isDynNetIn_closedDistRel_of_sep {Y : Type*} [PseudoMetricSpace Y]
    {T : Y → Y} {ε : ℝ} {n : ℕ} {s : Finset Y}
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ k < n, ε < dist (T^[k] x) (T^[k] y)) :
    Dynamics.IsDynNetIn T Set.univ (closedDistRel (ε / 2)) n (s : Set Y) := by
  refine ⟨subset_univ _, fun x hx y hy hxy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ ?_⟩
  obtain ⟨k, hk, hdist⟩ := hsep x hx y hy hxy
  have h1 : dist (T^[k] x) (T^[k] z) ≤ ε / 2 := Dynamics.mem_dynEntourage.mp hzx k hk
  have h2 : dist (T^[k] y) (T^[k] z) ≤ ε / 2 := Dynamics.mem_dynEntourage.mp hzy k hk
  have htri := dist_triangle (T^[k] x) (T^[k] z) (T^[k] y)
  rw [dist_comm (T^[k] z) (T^[k] y)] at htri; linarith

private lemma isDynSpanningOf_closedDistRel_iff {Y : Type*} [PseudoMetricSpace Y]
    (T : Y → Y) (n : ℕ) (ε : ℝ) (F : Set Y) :
    Dynamics.IsDynSpanningOf T Set.univ (closedDistRel ε) n F ↔
      ∀ x : Y, ∃ y ∈ F, ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ ε := by
  rw [Dynamics.isDynSpanningOf_iff]
  exact ⟨fun ⟨_, hcov⟩ x ↦ let ⟨y, hy, hxy⟩ := hcov (mem_univ x)
      ⟨y, hy, fun k hk ↦ Dynamics.mem_dynEntourage.mp hxy k hk⟩,
    fun h ↦ ⟨subset_univ _, fun x _ ↦ let ⟨y, hy, hxy⟩ := h x
      ⟨y, hy, Dynamics.mem_dynEntourage.mpr fun k hk ↦ hxy k hk⟩⟩⟩

end AuxLemmas

/-! ### Part 1: Homeomorphism action, skew-product homeomorphism $F$, and inverse $F^{-1}$ -/

section SkewProductHomeomorph

private lemma foldr_symm_reverse_foldr {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) (l : List (Fin m)) (x : X) :
    l.reverse.foldr (fun i ↦ (f i).symm) (l.foldr (fun i ↦ f i) x) = x := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa [List.reverse_cons, List.foldr_append] using ih

/-- Homeomorphism $f_w : X \simeq_t X$ associated to a word `w : Word m` and homeomorphism
generators `f : Fin m → X ≃ₜ X`, with inverse $(f_w)^{-1} = (f^{-1})_{\overline{w}}$. -/
def semigroupHomeomorph {m : ℕ} {X : Type*} [TopologicalSpace X] (f : Fin m → X ≃ₜ X)
    (w : Word m) : X ≃ₜ X where
  toFun := semigroupAct (fun i ↦ f i) w
  invFun := semigroupAct (fun i ↦ (f i).symm) w.reverse
  left_inv x := by exact foldr_symm_reverse_foldr f w.toList x
  right_inv x := by
    change w.toList.foldr (fun i ↦ f i) (w.toList.reverse.foldr (fun i ↦ (f i).symm) x) = x
    simpa [List.reverse_reverse] using
      foldr_symm_reverse_foldr (fun i ↦ (f i).symm) w.toList.reverse x
  continuous_toFun := by exact continuous_semigroupAct (fun i ↦ (f i).continuous) w
  continuous_invFun := by exact continuous_semigroupAct (fun i ↦ (f i).symm.continuous) w.reverse

/-- Coercion of `semigroupHomeomorph f w` to a function agrees with `semigroupAct`. -/
theorem coe_semigroupHomeomorph {m : ℕ} {X : Type*} [TopologicalSpace X] (f : Fin m → X ≃ₜ X)
    (w : Word m) : (semigroupHomeomorph f w : X → X) = semigroupAct (fun i ↦ f i) w := rfl

/-- Evaluation of `semigroupHomeomorph f w` at `x : X`. -/
@[simp, grind =] theorem semigroupHomeomorph_apply {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) (w : Word m) (x : X) :
    semigroupHomeomorph f w x = semigroupAct (fun i ↦ f i) w x := rfl

/-- Evaluation of `(semigroupHomeomorph f w).symm` via the reversed word `w.reverse`. -/
@[simp, grind =] theorem semigroupHomeomorph_symm_apply {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) (w : Word m) (x : X) :
    (semigroupHomeomorph f w).symm x = semigroupAct (fun i ↦ (f i).symm) w.reverse x := rfl

/-- On a single-symbol word `Word.singleton a`, `semigroupHomeomorph f` recovers `f a`. -/
@[simp, grind =] theorem semigroupHomeomorph_singleton {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) (a : Fin m) :
    semigroupHomeomorph f (Word.singleton a) = f a := by ext; rfl

/-- Left-extension of a finite shift window $\omega|_{[a - 1, b]} = \omega_{a - 1} \omega|_{[a, b]}$
for `a ≤ b`. -/
theorem singleton_mul_shiftWindow {m : ℕ} (ω : ShiftSpace m) (a b : ℤ) (hab : a ≤ b) :
    shiftWindow ω (a - 1) b (by omega) =
      Word.singleton (ω (a - 1)) * shiftWindow ω a b hab := by
  apply Word.ext
  have hlen : (b - (a - 1)).toNat = (b - a).toNat + 1 := by omega
  refine List.ext_getElem (by simp [hlen]) fun i hi1 _ ↦ ?_
  simp only [toList_shiftWindow, List.length_ofFn, hlen] at hi1
  simp only [toList_shiftWindow, Word.toList_mul, Word.toList_singleton, List.getElem_ofFn,
    List.getElem_append, List.length_singleton, List.getElem_singleton]
  split_ifs with hi
  · have hi0 : i = 0 := by omega
    subst hi0; simp
  · congr 1; omega

/-- Skew-product homeomorphism $F(\omega, x) = (\sigma \omega, f_{\omega_0}(x))$ on
`ShiftSpace m × X` induced by homeomorphism generators `f : Fin m → X ≃ₜ X`, with inverse
$F^{-1}(\omega, x) = (\sigma^{-1} \omega, f_{\omega_{-1}}^{-1}(x))$. -/
noncomputable def skewProductHomeomorph {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) : ShiftSpace m × X ≃ₜ ShiftSpace m × X where
  toFun := skewProduct (fun i ↦ f i)
  invFun p := ((bernoulliShift m).symm p.1, (f (p.1 (-1))).symm p.2)
  left_inv := fun ⟨ω, x⟩ ↦ Prod.ext ((bernoulliShift m).symm_apply_apply ω) (by simp)
  right_inv := fun ⟨ω, x⟩ ↦ Prod.ext ((bernoulliShift m).apply_symm_apply ω) (by simp)
  continuous_toFun := by exact continuous_skewProduct fun i ↦ (f i).continuous
  continuous_invFun := by
    refine Continuous.prodMk ((bernoulliShift m).symm.continuous.comp continuous_fst)
      (continuous_iff_continuousAt.mpr fun p ↦ ?_)
    have hcoord : Tendsto (fun q : ShiftSpace m × X ↦ q.1 (-1)) (𝓝 p) (𝓝 (p.1 (-1))) :=
      ((continuous_apply (-1)).comp
        ((shiftSpaceHomeomorphPi m).continuous.comp continuous_fst)).continuousAt
    rw [nhds_discrete (Fin m), tendsto_pure] at hcoord
    exact (((f (p.1 (-1))).symm.continuous.comp continuous_snd).continuousAt :
      Tendsto (fun q : ShiftSpace m × X ↦ (f (p.1 (-1))).symm q.2) (𝓝 p) _).congr'
      (hcoord.mono fun _ hq ↦ by dsimp; rw [hq])

/-- Coercion of `skewProductHomeomorph f` agrees with `skewProduct (fun i ↦ f i)`. -/
theorem coe_skewProductHomeomorph {m : ℕ} {X : Type*} [TopologicalSpace X] (f : Fin m → X ≃ₜ X) :
    (skewProductHomeomorph f : ShiftSpace m × X → ShiftSpace m × X) =
      skewProduct (fun i ↦ f i) := rfl

/-- Evaluation of `skewProductHomeomorph f` on a pair `(ω, x)`. -/
@[simp, grind =] theorem skewProductHomeomorph_apply {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) (ω : ShiftSpace m) (x : X) :
    skewProductHomeomorph f (ω, x) = (bernoulliShift m ω, f (ω 0) x) := rfl

/-- Evaluation of the inverse skew-product homeomorphism `(skewProductHomeomorph f).symm` on
`(ω, x)`: $F^{-1}(\omega, x) = (\sigma^{-1}\omega, f_{\omega_{-1}}^{-1}(x))$. -/
@[simp, grind =] theorem skewProductHomeomorph_symm_apply {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) (ω : ShiftSpace m) (x : X) :
    (skewProductHomeomorph f).symm (ω, x) =
      ((bernoulliShift m).symm ω, (f (ω (-1))).symm x) := rfl

/-- Inverse iterate formula
$F^{-n}(\omega, x) = (\sigma^{-n} \omega, f^{-1}_{\omega_{-n}} \cdots f^{-1}_{\omega_{-1}}(x))$
expressed via the action of `(fun i ↦ (f i).symm)` along `shiftWindow ω (-n) (-1)` for `1 ≤ n`. -/
theorem skewProductHomeomorph_symm_iterate {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) {n : ℕ} (hn : 1 ≤ n) (ω : ShiftSpace m) (x : X) :
    ((skewProductHomeomorph f).symm)^[n] (ω, x) =
      (((bernoulliShift m).symm)^[n] ω,
        semigroupAct (fun i ↦ (f i).symm) (shiftWindow ω (-(n : ℤ)) (-1) (by omega)) x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (Nat.succ_le_succ (Nat.zero_le k)),
      skewProductHomeomorph_symm_apply,
      ← Function.iterate_succ_apply' (bernoulliShift m).symm (k + 1) ω]
    refine Prod.ext rfl ?_; rw [bernoulliShift_symm_iterate_apply]
    have hwin : shiftWindow ω (-((k + 1 + 1 : ℕ) : ℤ)) (-1) (by omega) =
        Word.singleton (ω (-1 - ((k + 1 : ℕ) : ℤ))) *
          shiftWindow ω (-((k + 1 : ℕ) : ℤ)) (-1) (by omega) := by
      have hmul := singleton_mul_shiftWindow ω (-((k + 1 : ℕ) : ℤ)) (-1) (by omega)
      refine (shiftWindow_congr (h₂ := by omega) (fun _ _ _ ↦ rfl)
        (show -((k + 1 + 1 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) - 1 by omega) rfl).trans ?_
      rw [hmul, show -((k + 1 : ℕ) : ℤ) - 1 = -1 - ((k + 1 : ℕ) : ℤ) by omega]
    rw [hwin, semigroupAct_mul_apply, semigroupAct_singleton]

/-- Inverse iterate formula written as $(f_{\overline{\omega|_{[-n, -1]}}})^{-1}(x)$ via
`semigroupHomeomorph`, matching $F^{-n}(\omega, x) = (\sigma^{-n}\omega,
f^{-1}_{\overline{\omega|_{[-n, -1]}}}(x))$ for `1 ≤ n`. -/
theorem skewProductHomeomorph_symm_iterate_eq_semigroupHomeomorph_symm {m : ℕ} {X : Type*}
    [TopologicalSpace X] (f : Fin m → X ≃ₜ X) {n : ℕ} (hn : 1 ≤ n) (ω : ShiftSpace m) (x : X) :
    ((skewProductHomeomorph f).symm)^[n] (ω, x) =
      (((bernoulliShift m).symm)^[n] ω,
        (semigroupHomeomorph f (shiftWindow ω (-(n : ℤ)) (-1) (by omega)).reverse).symm x) := by
  rw [skewProductHomeomorph_symm_iterate f hn ω x, semigroupHomeomorph_symm_apply,
    Word.reverse_reverse]

end SkewProductHomeomorph

/-! ### Part 2: Single-map metric partition sums and homeomorphism pressure inversion -/

section SingleMapPartitionSums

variable {Y : Type*} [PseudoMetricSpace Y]

/-- Metric `(n, ε)`-separated subset predicate for a single map `T : Y → Y`: distinct points in
`E` separate strictly above `ε` at some iterate `k < n`. -/
def IsSingleSeparated (T : Y → Y) (n : ℕ) (ε : ℝ) (E : Set Y) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∃ k < n, ε < dist (T^[k] x) (T^[k] y)

/-- Definitional unfolding of `IsSingleSeparated`. -/
theorem isSingleSeparated_def (T : Y → Y) (n : ℕ) (ε : ℝ) (E : Set Y) :
    IsSingleSeparated T n ε E =
      (∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∃ k < n, ε < dist (T^[k] x) (T^[k] y)) := rfl

/-- Characterization of metric `(n, ε)`-separated subsets. -/
@[simp, grind =] theorem isSingleSeparated_iff {T : Y → Y} {n : ℕ} {ε : ℝ} {E : Set Y} :
    IsSingleSeparated T n ε E ↔
      ∀ x ∈ E, ∀ y ∈ E, x ≠ y → ∃ k < n, ε < dist (T^[k] x) (T^[k] y) := Iff.rfl

/-- The empty set is `(n, ε)`-separated for every map, horizon, and scale. -/
theorem isSingleSeparated_empty (T : Y → Y) (n : ℕ) (ε : ℝ) : IsSingleSeparated T n ε ∅ := by simp

/-- Antitonicity of `IsSingleSeparated` in the scale `ε`. -/
theorem IsSingleSeparated.anti_eps {T : Y → Y} {n : ℕ} {ε₁ ε₂ : ℝ} {E : Set Y} (hε : ε₁ ≤ ε₂)
    (hE : IsSingleSeparated T n ε₂ E) : IsSingleSeparated T n ε₁ E :=
  fun x hx y hy hxy ↦ let ⟨k, hk, hd⟩ := hE x hx y hy hxy; ⟨k, hk, hε.trans_lt hd⟩

/-- Subset hereditary property of `IsSingleSeparated`. -/
theorem IsSingleSeparated.mono_set {T : Y → Y} {n : ℕ} {ε : ℝ} {E₁ E₂ : Set Y} (hsub : E₁ ⊆ E₂)
    (hE : IsSingleSeparated T n ε E₂) : IsSingleSeparated T n ε E₁ :=
  fun x hx y hy hxy ↦ hE x (hsub hx) y (hsub hy) hxy

/-- Metric `(n, ε)`-spanning subset predicate for a single map `T : Y → Y`: every orbit of length
`n` stays within closed distance `ε` of some point in `F`. -/
def IsSingleSpanning (T : Y → Y) (n : ℕ) (ε : ℝ) (F : Set Y) : Prop :=
  ∀ x : Y, ∃ y ∈ F, ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ ε

/-- Definitional unfolding of `IsSingleSpanning`. -/
theorem isSingleSpanning_def (T : Y → Y) (n : ℕ) (ε : ℝ) (F : Set Y) :
    IsSingleSpanning T n ε F = (∀ x : Y, ∃ y ∈ F, ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ ε) := rfl

/-- Characterization of metric `(n, ε)`-spanning subsets. -/
@[simp, grind =] theorem isSingleSpanning_iff {T : Y → Y} {n : ℕ} {ε : ℝ} {F : Set Y} :
    IsSingleSpanning T n ε F ↔ ∀ x : Y, ∃ y ∈ F, ∀ k < n, dist (T^[k] x) (T^[k] y) ≤ ε := Iff.rfl

/-- Scale monotonicity of `IsSingleSpanning`. -/
theorem IsSingleSpanning.mono_eps {T : Y → Y} {n : ℕ} {ε₁ ε₂ : ℝ} {F : Set Y} (hε : ε₁ ≤ ε₂)
    (hF : IsSingleSpanning T n ε₁ F) : IsSingleSpanning T n ε₂ F :=
  fun x ↦ let ⟨y, hy, hd⟩ := hF x; ⟨y, hy, fun k hk ↦ (hd k hk).trans hε⟩

/-- Superset monotonicity of `IsSingleSpanning`. -/
theorem IsSingleSpanning.mono_set {T : Y → Y} {n : ℕ} {ε : ℝ} {F₁ F₂ : Set Y} (hsub : F₁ ⊆ F₂)
    (hF : IsSingleSpanning T n ε F₁) : IsSingleSpanning T n ε F₂ :=
  fun x ↦ let ⟨y, hy, hd⟩ := hF x; ⟨y, hsub hy, hd⟩

/-- For `0 ≤ ε`, `Set.univ` is `(n, ε)`-spanning for every map `T` and horizon `n`. -/
theorem isSingleSpanning_univ (T : Y → Y) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsSingleSpanning T n ε Set.univ :=
  fun x ↦ ⟨x, mem_univ x, fun _ _ ↦ by simp [hε]⟩

/-- Single-map metric separated partition sum $Q_n^s(T, \psi, \varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def singleSepPartitionSum (T : Y → Y) (ψ : Y → ℝ) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (E : Finset Y) (_ : IsSingleSeparated T n ε (E : Set Y)),
    ∑ x ∈ E, ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x))

/-- Definitional unfolding of `singleSepPartitionSum`. -/
theorem singleSepPartitionSum_def (T : Y → Y) (ψ : Y → ℝ) (n : ℕ) (ε : ℝ) :
    singleSepPartitionSum T ψ n ε = ⨆ (E : Finset Y) (_ : IsSingleSeparated T n ε (E : Set Y)),
      ∑ x ∈ E, ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x)) := rfl

/-- Every finite `(n, ε)`-separated set bounds `singleSepPartitionSum` from below. -/
theorem le_singleSepPartitionSum {T : Y → Y} {ψ : Y → ℝ} {n : ℕ} {ε : ℝ} {E : Finset Y}
    (hE : IsSingleSeparated T n ε (E : Set Y)) :
    ∑ x ∈ E, ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x)) ≤ singleSepPartitionSum T ψ n ε :=
  le_iSup₂ (f := fun (E : Finset Y) (_ : IsSingleSeparated T n ε (E : Set Y)) ↦
    ∑ x ∈ E, ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x))) E hE

/-- Antitonicity of `singleSepPartitionSum` in the scale `ε`. -/
theorem singleSepPartitionSum_antitone (T : Y → Y) (ψ : Y → ℝ) (n : ℕ) :
    Antitone (singleSepPartitionSum T ψ n) :=
  fun _ _ hε ↦ biSup_mono fun _ hE ↦ hE.anti_eps hε

/-- Single-map metric spanning partition sum $Q_n(T, \psi, \varepsilon)$ in `ℝ≥0∞`. -/
noncomputable def singleSpanPartitionSum (T : Y → Y) (ψ : Y → ℝ) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (F : Finset Y) (_ : IsSingleSpanning T n ε (F : Set Y)),
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x))

/-- Definitional unfolding of `singleSpanPartitionSum`. -/
theorem singleSpanPartitionSum_def (T : Y → Y) (ψ : Y → ℝ) (n : ℕ) (ε : ℝ) :
    singleSpanPartitionSum T ψ n ε = ⨅ (F : Finset Y) (_ : IsSingleSpanning T n ε (F : Set Y)),
      ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x)) := rfl

/-- Every finite `(n, ε)`-spanning set bounds `singleSpanPartitionSum` from above. -/
theorem singleSpanPartitionSum_le {T : Y → Y} {ψ : Y → ℝ} {n : ℕ} {ε : ℝ} {F : Finset Y}
    (hF : IsSingleSpanning T n ε (F : Set Y)) :
    singleSpanPartitionSum T ψ n ε ≤ ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x)) :=
  iInf₂_le (f := fun (F : Finset Y) (_ : IsSingleSpanning T n ε (F : Set Y)) ↦
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (birkhoffSum T ψ n x))) F hF

/-- Antitonicity of `singleSpanPartitionSum` in the scale `ε`. -/
theorem singleSpanPartitionSum_antitone (T : Y → Y) (ψ : Y → ℝ) (n : ℕ) :
    Antitone (singleSpanPartitionSum T ψ n) :=
  fun _ _ hε ↦ biInf_mono fun _ hF ↦ hF.mono_eps hε

private lemma netPartitionSum_closedDistRel_le_singleSepPartitionSum (T : Y → Y) (ψ : Y → ℝ)
    (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    Dynamics.netPartitionSum T ψ Set.univ (closedDistRel ε) n ≤ singleSepPartitionSum T ψ n ε := by
  rw [Dynamics.netPartitionSum_def]
  exact iSup₂_le fun E hE ↦ le_singleSepPartitionSum fun x hx y hy hxy ↦
    exists_lt_dist_of_isDynNetIn_closedDistRel hε hE hx hy hxy

private lemma singleSepPartitionSum_le_netPartitionSum_closedDistRel (T : Y → Y) (ψ : Y → ℝ)
    (n : ℕ) (ε : ℝ) : singleSepPartitionSum T ψ n ε ≤
      Dynamics.netPartitionSum T ψ Set.univ (closedDistRel (ε / 2)) n :=
  iSup₂_le fun _ hE ↦ Dynamics.le_netPartitionSum_of_isDynNetIn (isDynNetIn_closedDistRel_of_sep hE)

private lemma singleSpanPartitionSum_eq_spanPartitionSum_closedDistRel (T : Y → Y) (ψ : Y → ℝ)
    (n : ℕ) (ε : ℝ) : singleSpanPartitionSum T ψ n ε =
      Dynamics.spanPartitionSum T ψ Set.univ (closedDistRel ε) n :=
  le_antisymm
    (le_iInf₂ fun F hF ↦
      singleSpanPartitionSum_le ((isDynSpanningOf_closedDistRel_iff T n ε (F : Set Y)).mp hF))
    (le_iInf₂ fun F hF ↦ Dynamics.spanPartitionSum_le_of_isDynSpanningOf
      ((isDynSpanningOf_closedDistRel_iff T n ε (F : Set Y)).mpr hF))

/-- Metric recovery of Bowen--Walters `Dynamics.topologicalPressure` from separated partition sums
`singleSepPartitionSum`. -/
theorem iSup_expGrowthSup_singleSepPartitionSum (T : Y → Y) (ψ : Y → ℝ) :
    (⨆ ε > (0 : ℝ), ExpGrowth.expGrowthSup (fun n ↦ singleSepPartitionSum T ψ n ε)) =
      Dynamics.topologicalPressure T ψ Set.univ := by
  refine le_antisymm (iSup₂_le fun ε hε ↦ ?_) ?_
  · refine (expGrowthSup_monotone fun n ↦
      singleSepPartitionSum_le_netPartitionSum_closedDistRel T ψ n ε).trans ?_
    rw [← Dynamics.netPressureEntourage_def]
    exact Dynamics.netPressureEntourage_le_topologicalPressure T ψ Set.univ
      (closedDistRel_mem_uniformity (half_pos hε))
  · rw [Dynamics.topologicalPressure_def]; refine iSup₂_le fun U hU ↦ ?_
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_uniformity_dist.mp hU
    let ε : ℝ := ε₀ / 2; have hε : 0 < ε := half_pos hε₀
    have hsub : closedDistRel (Y := Y) ε ⊆ U := fun p hp ↦ by
      change dist p.1 p.2 ≤ ε at hp; exact hball (lt_of_le_of_lt hp (half_lt_self hε₀))
    refine (Dynamics.netPressureEntourage_antitone T ψ Set.univ hsub).trans ?_
    dsimp only; rw [Dynamics.netPressureEntourage_def]
    exact (expGrowthSup_monotone fun n ↦
      netPartitionSum_closedDistRel_le_singleSepPartitionSum T ψ n hε.le).trans
      (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
        ExpGrowth.expGrowthSup (fun n ↦ singleSepPartitionSum T ψ n r)) ε hε)

/-- Metric recovery of Bowen--Walters `Dynamics.topologicalPressure` from spanning partition sums
`singleSpanPartitionSum` on a compact space for `ψ : C(Y, ℝ)`. -/
theorem iSup_expGrowthSup_singleSpanPartitionSum [CompactSpace Y] (T : Y → Y) (ψ : C(Y, ℝ)) :
    (⨆ ε > (0 : ℝ), ExpGrowth.expGrowthSup (fun n ↦ singleSpanPartitionSum T ψ n ε)) =
      Dynamics.topologicalPressure T ψ Set.univ := by
  obtain ⟨M, _, hM⟩ := exists_abs_le_of_continuous ψ
  rw [Dynamics.topologicalPressure_eq_spanTopologicalPressure Set.univ
    (CompactSpace.uniformContinuous_of_continuous ψ.continuous)
    ⟨-M, fun y ↦ (abs_le.mp (hM y)).1⟩, Dynamics.spanTopologicalPressure_def]
  simp_rw [singleSpanPartitionSum_eq_spanPartitionSum_closedDistRel,
    ← Dynamics.spanPressureEntourage_def]
  refine le_antisymm (iSup₂_le fun ε hε ↦ Dynamics.spanPressureEntourage_le_spanTopologicalPressure
    T ψ Set.univ (closedDistRel_mem_uniformity hε)) (iSup₂_le fun U hU ↦ ?_)
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_uniformity_dist.mp hU
  let ε : ℝ := ε₀ / 2; have hε : 0 < ε := half_pos hε₀
  have hsub : closedDistRel (Y := Y) ε ⊆ U := fun p hp ↦ by
    change dist p.1 p.2 ≤ ε at hp; exact hball (lt_of_le_of_lt hp (half_lt_self hε₀))
  exact (Dynamics.spanPressureEntourage_antitone T ψ Set.univ hsub).trans
    (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
      Dynamics.spanPressureEntourage T ψ Set.univ (closedDistRel r)) ε hε)

private lemma homeomorph_symm_iterate_iterate_apply {Z : Type*} [TopologicalSpace Z]
    (e : Z ≃ₜ Z) (m : ℕ) (x : Z) : (e.symm)^[m] (e^[m] x) = x := by
  induction m with
  | zero => rfl
  | succ _ ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', e.symm_apply_apply, ih]

private lemma homeomorph_symm_iterate_top_sub {Z : Type*} [TopologicalSpace Z] (e : Z ≃ₜ Z)
    {n k : ℕ} (hk : k < n) (x : Z) : (e.symm)^[k] (e^[n - 1] x) = e^[n - 1 - k] x := by
  have hsplit : n - 1 = k + (n - 1 - k) := (Nat.add_sub_of_le (by omega)).symm
  conv_lhs => rw [hsplit, Function.iterate_add_apply]
  exact homeomorph_symm_iterate_iterate_apply e k (e^[n - 1 - k] x)

private lemma birkhoffSum_homeomorph_symm_top {Z : Type*} [TopologicalSpace Z] (e : Z ≃ₜ Z)
    (ψ : Z → ℝ) (n : ℕ) (x : Z) : birkhoffSum e.symm ψ n (e^[n - 1] x) = birkhoffSum e ψ n x := by
  change (∑ k ∈ Finset.range n, ψ ((e.symm)^[k] (e^[n - 1] x))) = ∑ j ∈ Finset.range n, ψ (e^[j] x)
  refine Finset.sum_bij (fun k _ ↦ n - 1 - k)
    (fun k hk ↦ by have := Finset.mem_range.mp hk; exact Finset.mem_range.mpr (by omega))
    (fun k₁ hk₁ k₂ hk₂ _ ↦ by
      have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
    (fun j hj ↦ by
      have := Finset.mem_range.mp hj; exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩)
    fun k hk ↦ by rw [homeomorph_symm_iterate_top_sub e (Finset.mem_range.mp hk) x]

private def orbitRevEquiv {Z : Type*} [TopologicalSpace Z] (e : Z ≃ₜ Z) (n : ℕ) : Z ≃ Z where
  toFun x := e^[n - 1] x
  invFun x := (e.symm)^[n - 1] x
  left_inv x := homeomorph_symm_iterate_iterate_apply e (n - 1) x
  right_inv x := homeomorph_symm_iterate_iterate_apply e.symm (n - 1) x

/-- Exact equality of separated partition sums for a homeomorphism `e` and its inverse `e.symm`
at every horizon `n` and scale `ε`. -/
theorem singleSepPartitionSum_homeomorph_symm (e : Y ≃ₜ Y) (ψ : Y → ℝ) (n : ℕ) (ε : ℝ) :
    singleSepPartitionSum e.symm ψ n ε = singleSepPartitionSum e ψ n ε := by
  have hle : ∀ d : Y ≃ₜ Y, singleSepPartitionSum d ψ n ε ≤ singleSepPartitionSum d.symm ψ n ε :=
    fun d ↦ iSup₂_le fun E hE ↦ by
      let g := orbitRevEquiv d n
      have hsep : IsSingleSeparated d.symm n ε ((E.map g.toEmbedding : Finset Y) : Set Y) := by
        intro u hu v hv huv
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
        rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
        obtain ⟨j, hj, hdist⟩ := hE x hx y hy fun h ↦ huv (congrArg g h)
        refine ⟨n - 1 - j, by omega, ?_⟩
        change ε < dist ((d.symm)^[n - 1 - j] (d^[n - 1] x)) ((d.symm)^[n - 1 - j] (d^[n - 1] y))
        rw [homeomorph_symm_iterate_top_sub d (by omega : n - 1 - j < n),
          homeomorph_symm_iterate_top_sub d (by omega : n - 1 - j < n),
          show n - 1 - (n - 1 - j) = j by omega]
        exact hdist
      refine (le_singleSepPartitionSum (ψ := ψ) hsep).trans_eq' ?_; rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ ↦
        congrArg (fun r ↦ ENNReal.ofReal (Real.exp r)) (birkhoffSum_homeomorph_symm_top d ψ n x)
  exact le_antisymm (hle e.symm) (hle e)

/-- Exact equality of spanning partition sums for a homeomorphism `e` and its inverse `e.symm`
at every horizon `n` and scale `ε`. -/
theorem singleSpanPartitionSum_homeomorph_symm (e : Y ≃ₜ Y) (ψ : Y → ℝ) (n : ℕ) (ε : ℝ) :
    singleSpanPartitionSum e.symm ψ n ε = singleSpanPartitionSum e ψ n ε := by
  have hle : ∀ d : Y ≃ₜ Y,
      singleSpanPartitionSum d.symm ψ n ε ≤ singleSpanPartitionSum d ψ n ε :=
    fun d ↦ le_iInf₂ fun F hF ↦ by
      let g := orbitRevEquiv d n
      have hspan : IsSingleSpanning d.symm n ε ((F.map g.toEmbedding : Finset Y) : Set Y) := by
        intro u; obtain ⟨y, hy, hdist⟩ := hF (g.symm u)
        refine ⟨g y, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨y, hy, rfl⟩), fun k hk ↦ ?_⟩
        rw [(g.apply_symm_apply u).symm]
        change dist ((d.symm)^[k] (d^[n - 1] (g.symm u))) ((d.symm)^[k] (d^[n - 1] y)) ≤ ε
        rw [homeomorph_symm_iterate_top_sub d hk, homeomorph_symm_iterate_top_sub d hk]
        exact hdist (n - 1 - k) (by omega)
      refine (singleSpanPartitionSum_le (ψ := ψ) hspan).trans_eq ?_; rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ ↦
        congrArg (fun r ↦ ENNReal.ofReal (Real.exp r)) (birkhoffSum_homeomorph_symm_top d ψ n x)
  exact le_antisymm (hle e) (hle e.symm)

/-- **Homeomorphism inversion symmetry of Bowen--Walters topological pressure**:
$P(e^{-1}, \psi) = P(e, \psi)$ for every homeomorphism `e : Y ≃ₜ Y` of a pseudometric space. -/
theorem topologicalPressure_homeomorph_symm (e : Y ≃ₜ Y) (ψ : Y → ℝ) :
    Dynamics.topologicalPressure e.symm ψ Set.univ =
      Dynamics.topologicalPressure e ψ Set.univ := by
  rw [← iSup_expGrowthSup_singleSepPartitionSum e.symm ψ,
    ← iSup_expGrowthSup_singleSepPartitionSum e ψ]
  simp_rw [singleSepPartitionSum_homeomorph_symm]

end SingleMapPartitionSums

/-! ### Part 3: Inverse skew-product pressure formula and free semigroup pressure inversion -/

section InverseSkewPressureAndMainTheorem

private lemma pow_mul_inv_pow_mul {m : ℕ} [NeZero m] (n : ℕ) (S : ℝ≥0∞) :
    (m : ℝ≥0∞) ^ n * (((m : ℝ≥0∞) ^ n)⁻¹ * S) = S := by
  rw [← mul_assoc, ENNReal.mul_inv_cancel (pow_ne_zero n (Nat.cast_ne_zero.mpr (NeZero.ne m)))
    (ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)), one_mul]

private lemma suffixAt_shiftWindow_neg_zero {m : ℕ} (ω : ShiftSpace m) {n k : ℕ} (hk : k < n)
    (hw : (shiftWindow ω (-((n - 1 : ℕ) : ℤ)) 0 (by omega)).length = n) :
    (shiftWindow ω (-((n - 1 : ℕ) : ℤ)) 0 (by omega)).suffixAt ⟨k, by omega⟩ =
      shiftWindow ω (-(k : ℤ)) 0 (by omega) := by
  apply Word.ext; rw [Word.toList_suffixAt]; simp only [hw, toList_shiftWindow]
  refine List.ext_getElem (by simp only [List.length_drop, List.length_ofFn]; omega)
    fun j hj1 _ ↦ ?_
  simp only [List.getElem_drop, List.getElem_ofFn]; congr 1; omega

private lemma skewProductHomeomorph_symm_iterate_fst {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) (k : ℕ) (p : ShiftSpace m × X) :
    (((skewProductHomeomorph f).symm)^[k] p).1 = ((bernoulliShift m).symm)^[k] p.1 := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rfl
  · exact congrArg Prod.fst
      (skewProductHomeomorph_symm_iterate f (Nat.one_le_iff_ne_zero.mpr hk0) p.1 p.2)

private lemma skewProductHomeomorph_symm_iterate_snd_symm {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) {n k : ℕ} (hk : k < n) (ω : ShiftSpace m) (z : X)
    (hw : (shiftWindow ω (-((n - 1 : ℕ) : ℤ)) 0 (by omega)).length = n) :
    (((skewProductHomeomorph f).symm)^[k] (ω, (f (ω 0)).symm z)).2 =
      semigroupAct (fun i ↦ (f i).symm)
        ((shiftWindow ω (-((n - 1 : ℕ) : ℤ)) 0 (by omega)).suffixAt ⟨k, by omega⟩) z := by
  rw [suffixAt_shiftWindow_neg_zero ω hk hw]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [shiftWindow_self]
  · rw [skewProductHomeomorph_symm_iterate f (Nat.one_le_iff_ne_zero.mpr hk0) ω ((f (ω 0)).symm z)]
    simp only
    have hwin : shiftWindow ω (-(k : ℤ)) 0 (by omega) =
        shiftWindow ω (-(k : ℤ)) (-1) (by omega) * Word.singleton (ω 0) :=
      (shiftWindow_congr (h₂ := by omega) (fun _ _ _ ↦ rfl) rfl
        (show (0 : ℤ) = -1 + 1 by omega)).trans
        (by simpa using shiftWindow_mul_singleton ω (-(k : ℤ)) (-1) (by omega))
    rw [hwin, semigroupAct_mul_apply, semigroupAct_singleton]

private lemma birkhoffSum_skewProductHomeomorph_symm_eq {m : ℕ} {X : Type*} [TopologicalSpace X]
    (f : Fin m → X ≃ₜ X) (φ : C(X, ℝ)) {n : ℕ} (hn : 1 ≤ n) (ω : ShiftSpace m) (z : X) :
    birkhoffSum (skewProductHomeomorph f).symm (skewPotential φ) n (ω, (f (ω 0)).symm z) =
      wordBirkhoffSum (fun i ↦ (f i).symm) φ
        (shiftWindow ω (-((n - 1 : ℕ) : ℤ)) 0 (by omega)) z := by
  have hw : (shiftWindow ω (-((n - 1 : ℕ) : ℤ)) 0 (by omega)).length = n := by simp; omega
  change (∑ k ∈ Finset.range n,
      skewPotential φ (((skewProductHomeomorph f).symm)^[k] (ω, (f (ω 0)).symm z))) = _
  rw [wordBirkhoffSum_eq_sum_suffixAt, ← Fin.sum_univ_eq_sum_range _ n]
  refine Fintype.sum_equiv (Fin.castOrderIso hw.symm).toEquiv _ _ fun j ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, skewPotential_apply]
  rw [skewProductHomeomorph_symm_iterate_snd_symm f j.isLt ω z hw]; rfl

private def embedWordInv {m : ℕ} [NeZero m] (w : Word m) : ShiftSpace m :=
  ⟨fun i : ℤ ↦
    if h : 0 ≤ i + ((w.length - 1 : ℕ) : ℤ) ∧
        (i + ((w.length - 1 : ℕ) : ℤ)).toNat < w.toList.length then
      w.toList[(i + ((w.length - 1 : ℕ) : ℤ)).toNat]'h.2
    else 0⟩

private lemma shiftWindow_embedWordInv {m : ℕ} [NeZero m] {w : Word m} {n : ℕ}
    (_hn : 1 ≤ n) (hw : w.length = n) :
    shiftWindow (embedWordInv w) (-((n - 1 : ℕ) : ℤ)) 0 (by omega) = w := by
  apply Word.ext; have hlen : w.toList.length = n := hw
  refine List.ext_getElem (by simp only [toList_shiftWindow, List.length_ofFn, hlen]; omega)
    fun j _ hj2 ↦ ?_
  simp only [toList_shiftWindow, List.getElem_ofFn, embedWordInv]
  have hidx : (-((n - 1 : ℕ) : ℤ) + (j : ℕ)) + ((w.length - 1 : ℕ) : ℤ) = (j : ℤ) := by
    rw [hw]; omega
  have hcond : 0 ≤ (-((n - 1 : ℕ) : ℤ) + (j : ℕ)) + ((w.length - 1 : ℕ) : ℤ) ∧
      ((-((n - 1 : ℕ) : ℤ) + (j : ℕ)) + ((w.length - 1 : ℕ) : ℤ)).toNat < w.toList.length := by
    rw [hidx]; exact ⟨Nat.cast_nonneg j, by simpa using hj2⟩
  split_ifs; congr 1; rw [hidx, Int.toNat_natCast]

/-- Lower partition-sum estimate for the inverse skew-product transformation: for `1 ≤ n` and
`ε ≤ 1 / 2`, `m ^ n * semigroupSepPartitionSum (fun i ↦ (f i).symm) φ n ε` is bounded above by
`singleSepPartitionSum (skewProductHomeomorph f).symm (skewPotential φ) n ε`. -/
theorem le_singleSepPartitionSum_skewProductHomeomorph_symm {m : ℕ} [NeZero m] {X : Type*}
    [PseudoMetricSpace X] (f : Fin m → X ≃ₜ X) (φ : C(X, ℝ)) {n : ℕ} (hn : 1 ≤ n)
    {ε : ℝ} (hε : ε ≤ 1 / 2) :
    (m : ℝ≥0∞) ^ n * semigroupSepPartitionSum (fun i ↦ (f i).symm) φ n ε ≤
      singleSepPartitionSum (skewProductHomeomorph f).symm (skewPotential φ) n ε := by
  classical
  let f_inv : Fin m → X → X := fun i ↦ (f i).symm
  change (m : ℝ≥0∞) ^ n * (((m : ℝ≥0∞) ^ n)⁻¹ *
    ∑ w ∈ wordsOfLength m n, wordSepPartitionSum f_inv φ w ε) ≤ _
  rw [pow_mul_inv_pow_mul]
  let ι : Word m → Type _ := fun w ↦ {E : Finset X // IsWordSeparated f_inv w ε (E : Set X)}
  have : ∀ w, Nonempty (ι w) := fun _ ↦ ⟨⟨∅, by simp⟩⟩
  simp_rw [show ∀ w : Word m, wordSepPartitionSum f_inv φ w ε =
    ⨆ E : ι w, ∑ z ∈ E.1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f_inv φ w z)) from
    fun _ ↦ iSup_subtype']
  refine (finset_sum_iSup_le (wordsOfLength m n)
    (fun w (E : ι w) ↦ ∑ z ∈ E.1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f_inv φ w z)))).trans
    (iSup_le fun c ↦ ?_)
  let embPair : Word m → X ↪ ShiftSpace m × X := fun w ↦
    ⟨fun z ↦ (embedWordInv w, (f (embedWordInv w 0)).symm z),
      fun _ _ h ↦ (f (embedWordInv w 0)).symm.injective (Prod.mk.inj h).2⟩
  have hemb_apply : ∀ w z, embPair w z = (embedWordInv w, (f (embedWordInv w 0)).symm z) :=
    fun _ _ ↦ rfl
  have hembed_inj : ∀ w₁ ∈ wordsOfLength m n, ∀ w₂ ∈ wordsOfLength m n,
      embedWordInv w₁ = embedWordInv w₂ → w₁ = w₂ := fun w₁ hw₁ w₂ hw₂ hemb ↦ by
    rw [← shiftWindow_embedWordInv hn (mem_wordsOfLength.mp hw₁),
      ← shiftWindow_embedWordInv hn (mem_wordsOfLength.mp hw₂), hemb]
  let S : Finset (ShiftSpace m × X) :=
    (wordsOfLength m n).biUnion fun w ↦ (c w).1.map (embPair w)
  have hS_sep : IsSingleSeparated (skewProductHomeomorph f).symm n ε
      (S : Set (ShiftSpace m × X)) := by
    intro p hp q hq hpq
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hp) with ⟨w₁, hw₁, hp_map⟩
    rcases Finset.mem_map.mp hp_map with ⟨z₁, hz₁, rfl⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hq) with ⟨w₂, hw₂, hq_map⟩
    rcases Finset.mem_map.mp hq_map with ⟨z₂, hz₂, rfl⟩
    have hl₁ := mem_wordsOfLength.mp hw₁; have hl₂ := mem_wordsOfLength.mp hw₂
    by_cases hw_eq : w₁ = w₂
    · subst hw_eq
      obtain ⟨w', hw', hdist⟩ := lt_wordDist_iff.mp
        ((c w₁).2 z₁ hz₁ z₂ hz₂ fun h ↦ hpq (congrArg (embPair w₁) h))
      let idx := w₁.suffixEquiv.symm ⟨w', hw'⟩
      have hidx_eq : w₁.suffixAt idx = w' :=
        congrArg Subtype.val (w₁.suffixEquiv.apply_symm_apply ⟨w', hw'⟩)
      have hidx_lt : idx.val < n := by have := idx.isLt; omega
      refine ⟨idx.val, hidx_lt, ?_⟩; rw [Prod.dist_eq]; refine lt_max_of_lt_right ?_
      have hwin := shiftWindow_embedWordInv hn hl₁
      have hlen_emb :
          (shiftWindow (embedWordInv w₁) (-((n - 1 : ℕ) : ℤ)) 0 (by omega)).length = n := by
        rw [hwin]; exact hl₁
      rw [hemb_apply, hemb_apply,
        skewProductHomeomorph_symm_iterate_snd_symm f hidx_lt (embedWordInv w₁) z₁ hlen_emb,
        skewProductHomeomorph_symm_iterate_snd_symm f hidx_lt (embedWordInv w₁) z₂ hlen_emb]
      have hcast : ∀ (v₁ v₂ : Word m) (_ : v₁ = v₂) (hv₁ : idx.val < v₁.length)
          (hv₂ : idx.val < v₂.length), v₁.suffixAt ⟨idx.val, hv₁⟩ = v₂.suffixAt ⟨idx.val, hv₂⟩ := by
        rintro v₁ _ rfl _ _; rfl
      rw [hcast _ _ hwin _ idx.isLt, hidx_eq]; exact hdist
    · have hex_k : ∃ k : Fin n, embedWordInv w₁ (-(k.val : ℤ)) ≠
          embedWordInv w₂ (-(k.val : ℤ)) := by
        by_contra hall; push Not at hall; apply hw_eq
        rw [← shiftWindow_embedWordInv hn hl₁, ← shiftWindow_embedWordInv hn hl₂]
        refine shiftWindow_congr (fun i hi_lo hi_hi ↦ ?_) rfl rfl
        have hi_call := hall ⟨(-i).toNat, by omega⟩; dsimp only at hi_call
        rwa [show -((((-i).toNat : ℕ) : ℤ)) = i by omega] at hi_call
      obtain ⟨k, hk_ne⟩ := hex_k; refine ⟨k.val, k.isLt, ?_⟩
      rw [Prod.dist_eq, skewProductHomeomorph_symm_iterate_fst,
        skewProductHomeomorph_symm_iterate_fst, dist_shiftSpace_eq]
      refine lt_max_of_lt_left ?_
      have h0_ne : (((bernoulliShift m).symm)^[k.val] (embedWordInv w₁)) 0 ≠
          (((bernoulliShift m).symm)^[k.val] (embedWordInv w₂)) 0 := by simpa using hk_ne
      rw [hemb_apply, hemb_apply]; dsimp only; rw [shiftDist_eq_one_of_zero_ne h0_ne]; linarith
  have hdisj : (wordsOfLength m n : Set (Word m)).PairwiseDisjoint
      (fun w ↦ (c w).1.map (embPair w)) :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦ by
      rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨_, _, hpair⟩
      exact hne (hembed_inj w₁ hw₁ w₂ hw₂ (Prod.mk.inj hpair).1.symm)
  calc ∑ w ∈ wordsOfLength m n,
          ∑ z ∈ (c w).1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f_inv φ w z))
      = ∑ w ∈ wordsOfLength m n, ∑ z ∈ (c w).1, ENNReal.ofReal (Real.exp
          (birkhoffSum (skewProductHomeomorph f).symm (skewPotential φ) n (embPair w z))) :=
        Finset.sum_congr rfl fun w hw ↦ Finset.sum_congr rfl fun z _ ↦ by
          have hb := birkhoffSum_skewProductHomeomorph_symm_eq f φ hn (embedWordInv w) z
          rw [shiftWindow_embedWordInv hn (mem_wordsOfLength.mp hw)] at hb
          exact congrArg (fun r ↦ ENNReal.ofReal (Real.exp r)) hb.symm
    _ = ∑ p ∈ S, ENNReal.ofReal (Real.exp
          (birkhoffSum (skewProductHomeomorph f).symm (skewPotential φ) n p)) := by
        rw [Finset.sum_biUnion hdisj]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_map]
    _ ≤ singleSepPartitionSum (skewProductHomeomorph f).symm (skewPotential φ) n ε :=
        le_singleSepPartitionSum hS_sep

private def liftedSeq {m : ℕ} [NeZero m] (C n : ℕ) (w : Word m)
    (u : Fin (2 * C) → Fin m) : ShiftSpace m :=
  ⟨fun i : ℤ ↦
    if -((n - 1 : ℕ) : ℤ) ≤ i ∧ i ≤ 0 then embedWordInv w i
    else if hL : -((n - 1 + C : ℕ) : ℤ) ≤ i ∧ i < -((n - 1 : ℕ) : ℤ) then
      u ⟨(i + ((n - 1 + C : ℕ) : ℤ)).toNat, by omega⟩
    else if hR : 1 ≤ i ∧ i ≤ (C : ℤ) then u ⟨C + (i - 1).toNat, by omega⟩
    else 0⟩

private lemma shiftWindow_liftedSeq {m : ℕ} [NeZero m] (C : ℕ) {n : ℕ} (hn : 1 ≤ n)
    {w : Word m} (hw : w.length = n) (u : Fin (2 * C) → Fin m) :
    shiftWindow (liftedSeq C n w u) (-((n - 1 : ℕ) : ℤ)) 0 (by omega) = w :=
  (shiftWindow_congr (fun i hi_lo hi_hi ↦ by
      simp only [liftedSeq, ShiftSpace.mk_apply]
      exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hi_lo, hi_hi⟩).elim) rfl rfl).trans
    (shiftWindow_embedWordInv hn hw)

private def extractWings {m : ℕ} (C n : ℕ) (ω : ShiftSpace m) : Fin (2 * C) → Fin m :=
  fun r ↦ if r.val < C then ω (-((n - 1 + C : ℕ) : ℤ) + (r.val : ℤ))
    else ω (1 + ((r.val - C : ℕ) : ℤ))

private lemma liftedSeq_extractWings_eq {m : ℕ} [NeZero m] (C : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (ω : ShiftSpace m) {i : ℤ} (hlo : -((n - 1 + C : ℕ) : ℤ) ≤ i) (hhi : i ≤ (C : ℤ)) :
    liftedSeq C n (shiftWindow ω (-((n - 1 : ℕ) : ℤ)) 0 (by omega))
      (extractWings C n ω) i = ω i := by
  let w := shiftWindow ω (-((n - 1 : ℕ) : ℤ)) 0 (by omega)
  have hw : w.length = n := by simp [w]; omega
  simp only [liftedSeq, ShiftSpace.mk_apply]; split_ifs with hmid hL hR
  · have hwin : shiftWindow (embedWordInv w) (-((n - 1 : ℕ) : ℤ)) 0 (by omega) = w :=
      shiftWindow_embedWordInv hn hw
    have h1 : (shiftWindow (embedWordInv w) (-((n - 1 : ℕ) : ℤ)) 0 (by omega)).toList.length = n :=
      by simp; omega
    have h2 : w.toList.length = n := hw
    have hget := congrArg (fun v : Word m ↦ v.toList[(i + ((n - 1 : ℕ) : ℤ)).toNat]?) hwin
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
      Option.some.injEq] at hget
    simp only [w, toList_shiftWindow, List.getElem_ofFn] at hget
    rwa [show -((n - 1 : ℕ) : ℤ) + ((((i + ((n - 1 : ℕ) : ℤ)).toNat : ℕ) : ℤ)) = i by omega] at hget
  · let r : ℕ := (i + ((n - 1 + C : ℕ) : ℤ)).toNat; have hrC : r < C := by omega
    change (if r < C then ω (-((n - 1 + C : ℕ) : ℤ) + (r : ℤ))
      else ω (1 + ((r - C : ℕ) : ℤ))) = ω i
    rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hrC).elim]; congr 1; omega
  · let s : ℕ := (i - 1).toNat; have hnotC : ¬ (C + s < C) := by omega
    change (if C + s < C then ω (-((n - 1 + C : ℕ) : ℤ) + ((C + s : ℕ) : ℤ))
      else ω (1 + ((C + s - C : ℕ) : ℤ))) = ω i
    rw [ite_eq_right_iff.mpr fun hlt ↦ (hnotC hlt).elim]; congr 1; omega
  · omega

/-- Upper partition-sum estimate for the inverse skew-product transformation: for `0 < ε`, there
exists `K > 0` depending only on `m` and `ε` such that for all `1 ≤ n`,
`singleSpanPartitionSum (skewProductHomeomorph f).symm (skewPotential φ) n ε` is at most
`K * m ^ n * semigroupSpanPartitionSum (fun i ↦ (f i).symm) φ n ε`. -/
theorem singleSpanPartitionSum_skewProductHomeomorph_symm_le {m : ℕ} [NeZero m] {X : Type*}
    [PseudoMetricSpace X] (f : Fin m → X ≃ₜ X) (φ : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 1 ≤ n →
      singleSpanPartitionSum (skewProductHomeomorph f).symm (skewPotential φ) n ε ≤
        ENNReal.ofReal K * (m : ℝ≥0∞) ^ n *
          semigroupSpanPartitionSum (fun i ↦ (f i).symm) φ n ε := by
  classical
  let f_inv : Fin m → X → X := fun i ↦ (f i).symm
  obtain ⟨C, hC_lt⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have hC : ((2 : ℝ) ^ C)⁻¹ ≤ ε := le_of_lt (by simpa [one_div, inv_pow] using hC_lt)
  let K : ℝ := (m : ℝ) ^ (2 * C)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hK_pos : 0 < K := pow_pos hm_pos (2 * C)
  refine ⟨K, hK_pos, fun n hn ↦ ?_⟩
  change _ ≤ ENNReal.ofReal K * (m : ℝ≥0∞) ^ n *
    (((m : ℝ≥0∞) ^ n)⁻¹ * ∑ w ∈ wordsOfLength m n, wordSpanPartitionSum f_inv φ w ε)
  rw [mul_assoc, pow_mul_inv_pow_mul]
  by_cases hall : ∀ w ∈ wordsOfLength m n, ∃ F : Finset X, IsWordSpanning f_inv w ε (F : Set X)
  · let ι : {w : Word m // w ∈ wordsOfLength m n} → Type _ :=
      fun w ↦ {F : Finset X // IsWordSpanning f_inv w.1 ε (F : Set X)}
    have : ∀ w, Nonempty (ι w) := fun w ↦ let ⟨F, hF⟩ := hall w.1 w.2; ⟨⟨F, hF⟩⟩
    have hsum_attach : ∑ w ∈ wordsOfLength m n, wordSpanPartitionSum f_inv φ w ε =
        ∑ w ∈ (wordsOfLength m n).attach,
          ⨅ F : ι w, ∑ z ∈ F.1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f_inv φ w.1 z)) := by
      rw [← Finset.sum_attach]; exact Finset.sum_congr rfl fun w _ ↦ iInf_subtype'
    rw [hsum_attach]
    refine le_ofReal_mul_sum_iInf (wordsOfLength m n).attach
      (fun w (F : ι w) ↦ ∑ z ∈ F.1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f_inv φ w.1 z)))
      hK_pos fun c ↦ ?_
    let U_wings : Finset (Fin (2 * C) → Fin m) := Finset.univ
    let idxSet : Finset (Σ w : {w : Word m // w ∈ wordsOfLength m n},
        (Fin (2 * C) → Fin m) × X) :=
      (wordsOfLength m n).attach.sigma fun w ↦ U_wings ×ˢ (c w).1
    let pt : (Σ w : {w : Word m // w ∈ wordsOfLength m n}, (Fin (2 * C) → Fin m) × X) →
        ShiftSpace m × X :=
      fun q ↦ (liftedSeq C n q.1.1 q.2.1, (f (liftedSeq C n q.1.1 q.2.1 0)).symm q.2.2)
    let F_span : Finset (ShiftSpace m × X) := idxSet.image pt
    have hF_span : IsSingleSpanning (skewProductHomeomorph f).symm n ε
        (F_span : Set (ShiftSpace m × X)) := by
      rintro ⟨ω, x⟩
      let w := shiftWindow ω (-((n - 1 : ℕ) : ℤ)) 0 (by omega)
      have hw_len : w.length = n := by simp [w]; omega
      have hw_mem : w ∈ wordsOfLength m n := mem_wordsOfLength.mpr hw_len
      let u := extractWings C n ω; let ω' := liftedSeq C n w u; let z₀ : X := f (ω 0) x
      obtain ⟨z, hz_mem, hz_dist⟩ := (c ⟨w, hw_mem⟩).2 z₀
      have hq_mem : (⟨⟨w, hw_mem⟩, (u, z)⟩ :
          Σ v : {v : Word m // v ∈ wordsOfLength m n}, (Fin (2 * C) → Fin m) × X) ∈ idxSet :=
        Finset.mem_sigma.mpr ⟨Finset.mem_attach _ _,
          Finset.mem_product.mpr ⟨Finset.mem_univ u, hz_mem⟩⟩
      refine ⟨pt ⟨⟨w, hw_mem⟩, (u, z)⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem pt hq_mem), fun k hk ↦ ?_⟩
      rw [Prod.dist_eq]; refine max_le ?_ ?_
      · rw [skewProductHomeomorph_symm_iterate_fst, skewProductHomeomorph_symm_iterate_fst,
          dist_shiftSpace_eq]
        refine (shiftDist_le_two_pow_inv_iff.mpr fun j hj ↦ ?_).trans hC
        rw [bernoulliShift_symm_iterate_apply, bernoulliShift_symm_iterate_apply]
        have habs : |j| < (C : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hj
        rw [abs_lt] at habs; exact (liftedSeq_extractWings_eq C hn ω (by omega) (by omega)).symm
      · have hx_eq : x = (f (ω 0)).symm z₀ := ((f (ω 0)).symm_apply_apply x).symm
        have hwin' : shiftWindow ω' (-((n - 1 : ℕ) : ℤ)) 0 (by omega) = w :=
          shiftWindow_liftedSeq C hn hw_len u
        have hlen' : (shiftWindow ω' (-((n - 1 : ℕ) : ℤ)) 0 (by omega)).length = n := by
          rw [hwin']; exact hw_len
        change dist ((((skewProductHomeomorph f).symm)^[k] (ω, x)).2)
          ((((skewProductHomeomorph f).symm)^[k] (ω', (f (ω' 0)).symm z)).2) ≤ ε
        rw [hx_eq, skewProductHomeomorph_symm_iterate_snd_symm f hk ω z₀ hw_len,
          skewProductHomeomorph_symm_iterate_snd_symm f hk ω' z hlen']
        have hcast : ∀ (v₁ v₂ : Word m) (_ : v₁ = v₂) (hv₁ : k < v₁.length)
            (hv₂ : k < v₂.length), v₁.suffixAt ⟨k, hv₁⟩ = v₂.suffixAt ⟨k, hv₂⟩ := by
          rintro v₁ _ rfl _ _; rfl
        rw [hcast _ _ hwin' _ (by omega)]
        exact (dist_semigroupAct_le_wordDist f_inv (w.suffixAt_le _) z₀ z).trans hz_dist
    have hcard_wings : (U_wings.card : ℝ≥0∞) = ENNReal.ofReal K := by
      have hc : U_wings.card = m ^ (2 * C) := by simp [U_wings]
      rw [hc]; dsimp [K]; rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_natCast, Nat.cast_pow]
    calc singleSpanPartitionSum (skewProductHomeomorph f).symm (skewPotential φ) n ε
        ≤ ∑ p ∈ F_span, ENNReal.ofReal (Real.exp
            (birkhoffSum (skewProductHomeomorph f).symm (skewPotential φ) n p)) :=
          singleSpanPartitionSum_le hF_span
      _ ≤ ∑ q ∈ idxSet, ENNReal.ofReal (Real.exp
            (birkhoffSum (skewProductHomeomorph f).symm (skewPotential φ) n (pt q))) :=
          finset_sum_image_le_ennreal idxSet pt _
      _ = ∑ w ∈ (wordsOfLength m n).attach, ∑ _u ∈ U_wings,
            ∑ z ∈ (c w).1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f_inv φ w.1 z)) := by
          rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.sum_product]; refine Finset.sum_congr rfl fun u _ ↦
            Finset.sum_congr rfl fun z _ ↦ ?_
          have hb := birkhoffSum_skewProductHomeomorph_symm_eq f φ hn (liftedSeq C n w.1 u) z
          rw [shiftWindow_liftedSeq C hn (mem_wordsOfLength.mp w.2) u] at hb
          exact congrArg (fun r ↦ ENNReal.ofReal (Real.exp r)) hb
      _ = ENNReal.ofReal K * ∑ w ∈ (wordsOfLength m n).attach,
            ∑ z ∈ (c w).1, ENNReal.ofReal (Real.exp (wordBirkhoffSum f_inv φ w.1 z)) := by
          simp only [Finset.sum_const, _root_.nsmul_eq_mul, hcard_wings]; rw [← Finset.mul_sum]
  · push Not at hall; obtain ⟨w₀, hw₀_mem, hw₀_no⟩ := hall
    have hw₀_top : wordSpanPartitionSum f_inv φ w₀ ε = ⊤ :=
      top_unique (le_iInf₂ fun F hF ↦ (hw₀_no F hF).elim)
    have hsum_top : ∑ w ∈ wordsOfLength m n, wordSpanPartitionSum f_inv φ w ε = ⊤ :=
      top_unique (hw₀_top ▸ Finset.single_le_sum
        (f := fun w ↦ wordSpanPartitionSum f_inv φ w ε) (fun _ _ ↦ bot_le) hw₀_mem)
    rw [hsum_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']; exact le_top

/-- **Inverse skew-product topological pressure formula**: on a compact metric space `X` with
`1 ≤ m` (`[NeZero m]`) and homeomorphism generators `f : Fin m → X ≃ₜ X`, the Bowen--Walters
topological pressure of `(skewProductHomeomorph f).symm` with respect to `skewPotential φ` equals
`Real.log m + freeSemigroupPressure (fun i ↦ (f i).symm) φ`. -/
theorem topologicalPressure_skewProductHomeomorph_symm {m : ℕ} [NeZero m] {X : Type*}
    [MetricSpace X] [CompactSpace X] (f : Fin m → X ≃ₜ X) (φ : C(X, ℝ)) :
    Dynamics.topologicalPressure (skewProductHomeomorph f).symm (skewPotential φ) Set.univ =
      (Real.log m : EReal) + freeSemigroupPressure (fun i ↦ (f i).symm) φ := by
  let f_inv : Fin m → X → X := fun i ↦ (f i).symm
  let F_inv := (skewProductHomeomorph f).symm; let g := skewPotential (m := m) φ
  apply le_antisymm
  · rw [← iSup_expGrowthSup_singleSpanPartitionSum F_inv g]; refine iSup₂_le fun ε hε ↦ ?_
    obtain ⟨K, _, hK_bound⟩ := singleSpanPartitionSum_skewProductHomeomorph_symm_le f φ hε
    have hev : (fun n ↦ singleSpanPartitionSum F_inv g n ε) ≤ᶠ[atTop]
        fun n ↦ ENNReal.ofReal K * ((m : ℝ≥0∞) ^ n * semigroupSpanPartitionSum f_inv φ n ε) := by
      filter_upwards [eventually_ge_atTop 1] with n hn; simpa [mul_assoc] using hK_bound n hn
    calc ExpGrowth.expGrowthSup (fun n ↦ singleSpanPartitionSum F_inv g n ε)
        ≤ ExpGrowth.expGrowthSup
            (fun n ↦ (m : ℝ≥0∞) ^ n * semigroupSpanPartitionSum f_inv φ n ε) :=
          expGrowthSup_le_of_eventually_le ENNReal.ofReal_ne_top hev
      _ = (Real.log m : EReal) + semigroupSpanPressureEps f_inv φ ε :=
          expGrowthSup_nat_pow_mul (fun n ↦ semigroupSpanPartitionSum f_inv φ n ε)
      _ ≤ (Real.log m : EReal) + freeSemigroupPressure f_inv φ := by
          rw [freeSemigroupPressure_def]
          exact add_le_add_right
            (le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦ semigroupSpanPressureEps f_inv φ r) ε hε) _
  · rw [freeSemigroupPressure_eq_sep f_inv φ, freeSemigroupSepPressure_def,
      ← iSup_expGrowthSup_singleSepPartitionSum F_inv g, ereal_coe_add_le_iff]
    refine iSup₂_le fun ε₀ hε₀ ↦ ?_; rw [← ereal_coe_add_le_iff]
    let ε : ℝ := min ε₀ (1 / 2); have hε_pos : 0 < ε := lt_min hε₀ (by norm_num)
    have hev : (fun n ↦ (m : ℝ≥0∞) ^ n * semigroupSepPartitionSum f_inv φ n ε) ≤ᶠ[atTop]
        fun n ↦ singleSepPartitionSum F_inv g n ε := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact le_singleSepPartitionSum_skewProductHomeomorph_symm f φ hn (min_le_right _ _)
    calc (Real.log m : EReal) + semigroupSepPressureEps f_inv φ ε₀
        ≤ (Real.log m : EReal) + semigroupSepPressureEps f_inv φ ε :=
          add_le_add_right (semigroupSepPressureEps_antitone f_inv φ (min_le_left _ _)) _
      _ = ExpGrowth.expGrowthSup
            (fun n ↦ (m : ℝ≥0∞) ^ n * semigroupSepPartitionSum f_inv φ n ε) :=
          (expGrowthSup_nat_pow_mul (fun n ↦ semigroupSepPartitionSum f_inv φ n ε)).symm
      _ ≤ ExpGrowth.expGrowthSup (fun n ↦ singleSepPartitionSum F_inv g n ε) :=
          expGrowthSup_eventually_monotone hev
      _ ≤ ⨆ r > (0 : ℝ), ExpGrowth.expGrowthSup (fun n ↦ singleSepPartitionSum F_inv g n r) :=
          le_iSup₂ (f := fun (r : ℝ) (_ : 0 < r) ↦
            ExpGrowth.expGrowthSup (fun n ↦ singleSepPartitionSum F_inv g n r)) ε hε_pos

/-- **Inversion symmetry of free semigroup topological pressure**: for homeomorphisms
`f : Fin m → X ≃ₜ X` of a compact metric space `X` and `φ : C(X, ℝ)`, the topological pressure of
the forward free semigroup action equals that of the inverse generators:
$P(f_0, \ldots, f_{m-1}, \varphi) = P(f_0^{-1}, \ldots, f_{m-1}^{-1}, \varphi)$. -/
theorem freeSemigroupPressure_inv {m : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : Fin m → X ≃ₜ X) (φ : C(X, ℝ)) :
    freeSemigroupPressure (fun i ↦ f i) φ =
      freeSemigroupPressure (fun i ↦ (f i).symm) φ := by
  rcases eq_or_ne m 0 with rfl | hm
  · exact congrArg (freeSemigroupPressure · φ) (funext fun i ↦ i.elim0)
  · have : NeZero m := ⟨hm⟩
    refine ereal_coe_add_cancel_left (Real.log m) ?_
    rw [← topologicalPressure_skewProduct (fun i ↦ f i) φ,
      ← topologicalPressure_skewProductHomeomorph_symm f φ, ← coe_skewProductHomeomorph f]
    exact (topologicalPressure_homeomorph_symm (skewProductHomeomorph f) (skewPotential φ)).symm

/-- Inversion symmetry of separated free semigroup topological pressure on a compact metric space:
`freeSemigroupSepPressure (fun i ↦ f i) φ = freeSemigroupSepPressure (fun i ↦ (f i).symm) φ`. -/
theorem freeSemigroupSepPressure_inv {m : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : Fin m → X ≃ₜ X) (φ : C(X, ℝ)) :
    freeSemigroupSepPressure (fun i ↦ f i) φ =
      freeSemigroupSepPressure (fun i ↦ (f i).symm) φ := by
  rw [← freeSemigroupPressure_eq_sep (fun i ↦ f i) φ,
    ← freeSemigroupPressure_eq_sep (fun i ↦ (f i).symm) φ, freeSemigroupPressure_inv f φ]

/-- Zero-potential specialization of `freeSemigroupPressure_inv`: the free semigroup topological
entropy (pressure at zero potential) of homeomorphisms on a compact metric space equals that of
their inverses. -/
theorem freeSemigroupPressure_inv_zero {m : ℕ} {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : Fin m → X ≃ₜ X) :
    freeSemigroupPressure (fun i ↦ f i) 0 =
      freeSemigroupPressure (fun i ↦ (f i).symm) 0 :=
  freeSemigroupPressure_inv f (0 : C(X, ℝ))

end InverseSkewPressureAndMainTheorem

end Papers.arxiv_2012_15457
