module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Zhou, Ness Shroff, Adam Wierman,
   "Asymptotically Optimal Load Balancing in Large-scale Heterogeneous Systems with Multiple
   Dispatchers", arXiv:2002.08908 (v1), https://arxiv.org/abs/2002.08908v1. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2002_08908.Model
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Fin

/-!
# Flagship LED Policy Examples, Update Rules, Errata Counterexamples, and Concrete Witness

Explicit dispatching/update strategies (`arXiv:2002.08908v1`, Section 3.2),
`README.md#formalization-notes`
counterexamples, and a concrete heterogeneous heavy-traffic family (`M = 2`, `N = 3`).
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2002_08908

/-! ### Private PMF, measure, and combinatorial helpers -/

private lemma slotExogPMF_apply {M N : ℕ} (sys : LoadBalancingSystem M N) (pol : LEDPolicy M N)
    (z : LEDState M N) (arr : Fin M → ℕ) (dest : Fin M → Fin N) (serv : Fin N → ℕ) :
    slotExogPMF sys pol z (arr, dest, serv) = sys.arrLaw arr *
      (PMF.pi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) dest * PMF.pi sys.servLaw serv) := by
  have h1 := PMF.toMeasure_apply_singleton (slotExogPMF sys pol z) (arr, dest, serv)
    (measurableSet_singleton _)
  rw [slotExogPMF_toMeasure, show ({(arr, dest, serv)} : Set _) = {arr} ×ˢ ({dest} ×ˢ {serv})
    from by ext; simp [Prod.ext_iff], Measure.prod_prod, Measure.prod_prod] at h1
  simpa only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] using h1.symm
private lemma slotSamplePMF_pos_of_parts {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) {arr : Fin M → ℕ} {dest : Fin M → Fin N}
    {serv : Fin N → ℕ} {upd : Fin M → Fin N → Bool} (harr : sys.arrLaw arr ≠ 0)
    (hdest : PMF.pi (fun m ↦ pol.dispatch.routePMF m (z.2 m)) dest ≠ 0)
    (hserv : PMF.pi sys.servLaw serv ≠ 0) (hupd : pol.update.updPMF z arr dest serv upd ≠ 0) :
    0 < slotSamplePMF sys pol z (arr, dest, serv, upd) := by
  rw [slotSamplePMF_def, PMF.bind_apply]; refine lt_of_lt_of_le ?_ (le_tsum _ (arr, dest, serv))
  refine pos_iff_ne_zero.mpr (mul_ne_zero ((slotExogPMF_apply sys pol z arr dest serv).symm ▸
    mul_ne_zero harr (mul_ne_zero hdest hserv)) ?_); rw [PMF.map_apply]
  exact (lt_of_lt_of_le (by simpa using pos_iff_ne_zero.mpr hupd) (le_tsum _ upd)).ne'
private lemma updateProb_eq_toReal_lintegral {M N : ℕ} (sys : LoadBalancingSystem M N)
    (pol : LEDPolicy M N) (z : LEDState M N) (m : Fin M) (n : Fin N) :
    updateProb sys pol z m n = (∫⁻ e, ((pol.update.updPMF z e.1 e.2.1 e.2.2).map
      (fun u ↦ u m n)) true ∂(slotExogPMF sys pol z).toMeasure).toReal := by
  rw [updateProb_def, Measure.real]; congr 1
  rw [show {ω : SlotSample M N | ω.2.2.2 m n = true} = (fun ω : SlotSample M N ↦ ω.2.2.2 m n) ⁻¹'
      {true} from rfl, ← PMF.toMeasure_map_apply _ _ _ Measurable.of_discrete
      (measurableSet_singleton true), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    slotSamplePMF_def, PMF.map_bind, PMF.bind_apply, lintegral_countable']
  exact tsum_congr fun e ↦ by
    rw [PMF.map_comp, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]; rfl
private lemma lintegral_comp_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) (g : β → ℝ≥0∞) : (∫⁻ x, g (f x) ∂μ) = ∫⁻ y, g y ∂ν := by
  rw [← hf.map_eq, lintegral_map Measurable.of_discrete hf.measurable]
private lemma choose_pred_div_choose {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) :
    ((N - 1).choose (d - 1) : ℝ) / (N.choose d : ℝ) = (d : ℝ) / (N : ℝ) := by
  have h := Nat.add_one_mul_choose_eq (N - 1) (d - 1)
  rw [Nat.sub_add_cancel (hd1.trans hdN), Nat.sub_add_cancel hd1] at h
  rw [div_eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos hdN)).ne'
    (Nat.cast_pos.mpr (hd1.trans hdN)).ne']
  exact_mod_cast (by linarith [h] : (N - 1).choose (d - 1) * N = d * N.choose d)
private lemma card_powersetCard_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) {d : ℕ} (hd : 1 ≤ d) :
    ((s.powersetCard d).filter (a ∈ ·)).card = (s.card - 1).choose (d - 1) := by
  rw [← Finset.card_erase_of_mem ha, ← Finset.card_powersetCard (d - 1) (s.erase a)]
  exact Finset.card_bij (fun S _ ↦ S.erase a) (fun S hS ↦ Finset.mem_powersetCard.mpr
    ⟨Finset.erase_subset_erase a (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1, by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2,
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]⟩)
    (fun _ h₁ _ h₂ h ↦ by rw [← Finset.insert_erase (Finset.mem_filter.mp h₁).2,
      ← Finset.insert_erase (Finset.mem_filter.mp h₂).2, h])
    fun T hT ↦ let ⟨hs, hc⟩ := Finset.mem_powersetCard.mp hT
      have haT : a ∉ T := (Finset.notMem_erase a s <| hs ·)
      ⟨insert a T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.insert_subset ha
        (hs.trans (Finset.erase_subset a s)), by rw [Finset.card_insert_of_notMem haT, hc,
          Nat.sub_add_cancel hd]⟩, Finset.mem_insert_self _ _⟩, Finset.erase_insert haT⟩

/-! ### 1. Dispatching strategy examples (`main.tex:54-74`) and `README.md#formalization-notes` Item
1 -/

section DispatchExamples

/-- **Local--Join-Shortest-Queue (L-JSQ)** dispatching strategy (`main.tex:55-60`). -/
noncomputable def ljsqStrategy {M N : ℕ} [NeZero N] (sel : Fin M → (Fin N → ℕ) → Fin N)
    (_hsel : ∀ m est, est (sel m est) = queueMin est) : DispatchStrategy M N where
  routePMF := fun m est ↦ PMF.pure (sel m est)
lemma ljsqStrategy_routePMF {M N : ℕ} [NeZero N] (sel : Fin M → (Fin N → ℕ) → Fin N)
    (hsel : ∀ m est, est (sel m est) = queueMin est) (m : Fin M) (est : Fin N → ℕ) :
    (ljsqStrategy sel hsel).routePMF m est = PMF.pure (sel m est) := by rfl
@[simp] theorem ljsqStrategy_routeProb {M N : ℕ} [NeZero N] (sel : Fin M → (Fin N → ℕ) → Fin N)
    (hsel : ∀ m est, est (sel m est) = queueMin est) (m : Fin M) (est : Fin N → ℕ) (n : Fin N) :
    (ljsqStrategy sel hsel).routeProb m est n = if n = sel m est then 1 else 0 := by
  rw [DispatchStrategy.routeProb_def, ljsqStrategy_routePMF, PMF.pure_apply]; split_ifs <;> simp

/-- Canonical deterministic L-JSQ policy breaking ties via `Tuple.sort est 0`. -/
noncomputable def ljsqCanonical (M N : ℕ) [NeZero N] : DispatchStrategy M N :=
  ljsqStrategy (fun _ est ↦ Tuple.sort est ⟨0, NeZero.pos N⟩) fun _ est ↦
    (isEstSortingPerm_iff.mpr (Tuple.monotone_sort est)).apply_zero_eq_queueMin
lemma ljsqCanonical_def (M N : ℕ) [NeZero N] : ljsqCanonical M N =
    ljsqStrategy (fun _ est ↦ Tuple.sort est ⟨0, NeZero.pos N⟩) fun _ est ↦
      (isEstSortingPerm_iff.mpr (Tuple.monotone_sort est)).apply_zero_eq_queueMin := by rfl

/-- L-JSQ is unconditionally `δ`-tilted (`δ = μ_min / μ_Σ`) on `N ≥ 2` servers (`main.tex:59`). -/
theorem ljsqStrategy_isUnconditionalDeltaTilted {M N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (sel : Fin M → (Fin N → ℕ) → Fin N) (hsel : ∀ m est, est (sel m est) = queueMin est)
    {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j) (m : Fin M) :
    (ljsqStrategy sel hsel).IsUnconditionalDeltaTiltedAt μ m
      (Finset.univ.inf' Finset.univ_nonempty μ / ∑ j : Fin N, μ j) := by
  let μ_min := Finset.univ.inf' Finset.univ_nonempty μ; let μ_sum := ∑ j : Fin N, μ j
  have hμ_min : 0 < μ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hμ j
  have hμ_sum : 0 < μ_sum := Finset.sum_pos (fun j _ ↦ hμ j) Finset.univ_nonempty
  rw [DispatchStrategy.isUnconditionalDeltaTiltedAt_iff]
  refine ⟨div_pos hμ_min hμ_sum, fun est ↦ ?_⟩
  let i0 : Fin N := ⟨0, NeZero.pos N⟩; let i1 : Fin N := ⟨1, by omega⟩
  let σ₀ := Tuple.sort est; let σ := σ₀ * Equiv.swap i0 (σ₀.symm (sel m est))
  have hσ₀ : IsEstSortingPerm est σ₀ := isEstSortingPerm_iff.mpr (Tuple.monotone_sort est)
  have hest (x : Fin N) : est (σ x) = est (σ₀ x) := by
    change est (σ₀ (Equiv.swap i0 (σ₀.symm (sel m est)) x)) = est (σ₀ x)
    rw [Equiv.swap_apply_def]; split_ifs with h1 h2
    exacts [h1 ▸ by simpa [hsel, i0] using hσ₀.apply_zero_eq_queueMin.symm,
      h2 ▸ by simpa [hsel, i0] using hσ₀.apply_zero_eq_queueMin, rfl]
  have hσ0 : σ i0 = sel m est := by simp [σ]
  have hfirst : μ_min / μ_sum ≤ dispatchPref μ (ljsqStrategy sel hsel) m est σ i0 := by
    rw [dispatchPref_def, dispatchBeta_def, ljsqStrategy_routeProb]; simp only [hσ0, ↓reduceIte]
    rw [le_sub_iff_add_le, ← add_div, div_le_one hμ_sum]
    have hadd := Finset.add_le_sum (fun j _ ↦ (hμ j).le) (mem_univ (σ i0)) (mem_univ (σ i1))
      (σ.injective.ne (by simp [Fin.ext_iff, i0, i1]))
    rw [hσ0] at hadd; linarith [Finset.inf'_le μ (mem_univ (σ i1))]
  have hge (n : Fin N) (hn : i1 ≤ n) :
      dispatchPref μ (ljsqStrategy sel hsel) m est σ n ≤ -(μ_min / μ_sum) := by
    have hn0 : n ≠ i0 := fun h ↦ by have := Fin.le_def.mp (h ▸ hn); dsimp [i0, i1] at *; omega
    rw [dispatchPref_def, dispatchBeta_def, ljsqStrategy_routeProb]
    simp only [hσ0 ▸ σ.injective.ne hn0, ↓reduceIte, zero_sub, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (Finset.inf'_le μ (mem_univ (σ n))) hμ_sum.le
  exact ⟨σ, isEstSortingPerm_iff.mpr fun a b hab ↦ by
      simp only [hest]; exact Tuple.monotone_sort est hab,
    ⟨i1, le_rfl, fun n hn ↦ (Fin.ext (by
        have := Fin.lt_def.mp hn; dsimp [i0, i1] at *; omega) : n = i0) ▸
        (div_pos hμ_min hμ_sum).le.trans hfirst,
      fun n hn ↦ (hge n hn).trans (neg_nonpos.mpr (by positivity))⟩,
    hfirst, hge ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      (Fin.le_def.mpr (by dsimp [i1]; omega))⟩
theorem ljsqStrategy_isDeltaTilted {M N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (sel : Fin M → (Fin N → ℕ) → Fin N) (hsel : ∀ m est, est (sel m est) = queueMin est)
    {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j) : (ljsqStrategy sel hsel).IsDeltaTilted μ
      (Finset.univ.inf' Finset.univ_nonempty μ / ∑ j : Fin N, μ j) :=
  DispatchStrategy.isDeltaTilted_iff.mpr fun m ↦
    (ljsqStrategy_isUnconditionalDeltaTilted hN sel hsel hμ m).isDeltaTiltedAt
theorem ljsqStrategy_isTilted {M N : ℕ} [NeZero N] (hN : 2 ≤ N) (sel : Fin M → (Fin N → ℕ) → Fin N)
    (hsel : ∀ m est, est (sel m est) = queueMin est) {μ : Fin N → ℝ} (hμ : ∀ j, 0 < μ j) :
    (ljsqStrategy sel hsel).IsTilted μ := (ljsqStrategy_isDeltaTilted hN sel hsel hμ).isTilted

/-- **Errata Counterexample 1A (`README.md#formalization-notes` Item 1):** `ljsqCanonical 1 2` fails
`IsLiteralOverlapTiltedAt` on `![0, 1]`. -/
theorem not_isLiteralOverlapTiltedAt_ljsq {μ : Fin 2 → ℝ} (hμ0 : 0 < μ 0) (hμ1 : 0 < μ 1) :
    ¬ (ljsqCanonical 1 2).IsLiteralOverlapTiltedAt μ 0 := by
  rw [DispatchStrategy.isLiteralOverlapTiltedAt_iff]; rintro ⟨k, hk1, hall⟩
  obtain ⟨σ, hσ, hle, _⟩ := hall ![0, 1]
  have hσ1 : σ 1 = 1 := by
    by_contra h1
    have h10 : σ 1 = 0 := Fin.ext (by have := Fin.val_ne_of_ne h1; omega)
    have h01 : σ 0 = 1 := Fin.ext (by
      have := Fin.val_ne_of_ne (h10 ▸ σ.injective.ne (by decide : (0 : Fin 2) ≠ 1)); omega)
    exact absurd ((isEstSortingPerm_iff.mp hσ) (by decide : (0 : Fin 2) ≤ 1)) (by simp [h10, h01])
  have hpref := hle 1 (Fin.le_def.mpr (by change 1 ≤ k.1; omega))
  rw [dispatchPref_def, dispatchBeta_def, ljsqCanonical_def, ljsqStrategy_routeProb,
    Tuple.sort_eq_refl_iff_monotone.mpr fun a b hab ↦ by fin_cases a <;> fin_cases b <;>
      simp_all] at hpref
  simp [hσ1, Fin.sum_univ_two] at hpref; linarith [div_pos hμ1 (add_pos hμ0 hμ1)]

/-- Subset `𝒜(est) = {n | est n ≤ queueAvg est}` of servers at or below the average estimate. -/
noncomputable def belowAvgSet {N : ℕ} (est : Fin N → ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun n ↦ (est n : ℝ) ≤ queueAvg est
lemma belowAvgSet_def {N : ℕ} (est : Fin N → ℕ) :
    belowAvgSet est = Finset.univ.filter fun n ↦ (est n : ℝ) ≤ queueAvg est := by rfl
theorem belowAvgSet_nonempty {N : ℕ} [NeZero N] (est : Fin N → ℕ) : (belowAvgSet est).Nonempty := by
  obtain ⟨n₀, hn₀⟩ := exists_eq_queueMin est; refine ⟨n₀, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rw [queueAvg_def, le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos N)), queueL1_def, hn₀]
  exact (by simp [mul_comm] : (queueMin est : ℝ) * N = ∑ _n : Fin N, (queueMin est : ℝ)).trans_le
    (Finset.sum_le_sum fun n _ ↦ Nat.cast_le.mpr (queueMin_le est n))

/-- **Local--Join-Below-Average (L-JBA)** dispatching strategy (`main.tex:62-66`). -/
noncomputable def ljbaStrategy (M N : ℕ) [NeZero N] (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j) :
    DispatchStrategy M N where
  routePMF := fun _ est ↦
    let S := belowAvgSet est; let w : Fin N → ℝ := fun i ↦ if i ∈ S then μ i / ∑ j ∈ S, μ j else 0
    have hS : 0 < ∑ j ∈ S, μ j := Finset.sum_pos (fun j _ ↦ hμ j) (belowAvgSet_nonempty est)
    have hw0 (i : Fin N) : 0 ≤ w i := by
      dsimp [w]; split_ifs; exacts [div_nonneg (hμ i).le hS.le, le_rfl]
    have hwsum : ∑ i : Fin N, ENNReal.ofReal (w i) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw0 i, show ∑ i : Fin N, w i = 1 from by
        simp only [w, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [← Finset.sum_div, div_self hS.ne'], ENNReal.ofReal_one]
    ⟨fun i ↦ ENNReal.ofReal (w i), hwsum ▸ hasSum_fintype _⟩
@[simp] theorem ljbaStrategy_routeProb {M N : ℕ} [NeZero N] (μ : Fin N → ℝ) (hμ : ∀ j, 0 < μ j)
    (m : Fin M) (est : Fin N → ℕ) (i : Fin N) : (ljbaStrategy M N μ hμ).routeProb m est i =
      if i ∈ belowAvgSet est then μ i / ∑ j ∈ belowAvgSet est, μ j else 0 := by
  have hS := Finset.sum_pos (fun j _ ↦ hμ j) (belowAvgSet_nonempty est)
  rw [DispatchStrategy.routeProb_def]; dsimp [ljbaStrategy]
  exact ENNReal.toReal_ofReal (by split_ifs; exacts [div_nonneg (hμ i).le hS.le, le_rfl])
private lemma mem_sort_belowAvgSet_iff {N : ℕ} (est : Fin N → ℕ) (n : Fin N) :
    Tuple.sort est n ∈ belowAvgSet est ↔ n.1 < (belowAvgSet est).card := by
  let σ := Tuple.sort est
  have hdown {a b : Fin N} (hab : a ≤ b) (hb : σ b ∈ belowAvgSet est) : σ a ∈ belowAvgSet est :=
    Finset.mem_filter.mpr ⟨mem_univ _, le_trans (Nat.cast_le.mpr (Tuple.monotone_sort est hab))
      (Finset.mem_filter.mp hb).2⟩
  refine ⟨fun hn ↦ ?_, fun hlt ↦ ?_⟩
  · have hle := Finset.card_le_card (Finset.image_subset_iff.mpr fun i hi ↦
      hdown (mem_Iic.mp hi) hn)
    rw [Finset.card_image_of_injective _ σ.injective, Fin.card_Iic] at hle
    omega
  · by_contra hnot
    have hsub : belowAvgSet est ⊆ (Finset.Iio n).image σ := fun y hy ↦
      Finset.mem_image.mpr ⟨σ.symm y, Finset.mem_Iio.mpr (lt_of_not_ge fun h ↦
        hnot (hdown h (by simpa [σ] using hy))), σ.apply_symm_apply y⟩
    have hle := (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (Fin.card_Iio n))
    omega

/-- L-JBA is `δ`-tilted on `N ≥ 2` servers with `δ = μ_min^2 / (μ_Σ * (μ_Σ - μ_min))`. -/
theorem ljbaStrategy_isDeltaTilted {M N : ℕ} [NeZero N] (hN : 2 ≤ N) (μ : Fin N → ℝ)
    (hμ : ∀ j, 0 < μ j) : (ljbaStrategy M N μ hμ).IsDeltaTilted μ
      (Finset.univ.inf' Finset.univ_nonempty μ ^ 2 /
        ((∑ j : Fin N, μ j) * (∑ j : Fin N, μ j - Finset.univ.inf' Finset.univ_nonempty μ))) := by
  let μ_min := Finset.univ.inf' Finset.univ_nonempty μ; let μ_sum := ∑ j : Fin N, μ j
  have hμ_min : 0 < μ_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hμ j
  have hμ_sum : 0 < μ_sum := Finset.sum_pos (fun j _ ↦ hμ j) Finset.univ_nonempty
  have hN_min : (N : ℝ) * μ_min ≤ μ_sum := by
    have hconst : (N : ℝ) * μ_min = ∑ _j : Fin N, μ_min := by simp [mul_comm]
    rw [hconst]
    exact Finset.sum_le_sum fun j _ ↦ Finset.inf'_le μ (mem_univ j)
  have h2min : 2 * μ_min ≤ μ_sum := by
    nlinarith [show (2 : ℝ) ≤ N from by exact_mod_cast hN]
  have hdiff : 0 < μ_sum - μ_min := by linarith
  simp only [DispatchStrategy.isDeltaTilted_iff, DispatchStrategy.isDeltaTiltedAt_iff]
  refine fun m ↦ ⟨by positivity, fun est ↦ ?_⟩; let S := belowAvgSet est; let σ := Tuple.sort est
  have hσ : IsEstSortingPerm est σ := isEstSortingPerm_iff.mpr (Tuple.monotone_sort est)
  by_cases hS_univ : S = Finset.univ
  · have hz (n : Fin N) : dispatchPref μ (ljbaStrategy M N μ hμ) m est σ n = 0 := by
      rw [dispatchPref_def, dispatchBeta_def, ljbaStrategy_routeProb]; simp [S, hS_univ]
    refine ⟨σ, hσ, ⟨⟨1, by omega⟩, le_rfl, fun n _ ↦ (hz n).ge, fun n _ ↦ (hz n).le⟩, fun hlt ↦ ?_⟩
    obtain ⟨n₀, hn₀⟩ := exists_eq_queueMin est; obtain ⟨n₁, hn₁⟩ := exists_eq_queueMax est
    have havg : queueAvg est < (est n₁ : ℝ) := by
      rw [queueAvg_def, div_lt_iff₀ (Nat.cast_pos.mpr (NeZero.pos N)), queueL1_def]
      exact (Finset.sum_lt_sum (fun n _ ↦ Nat.cast_le.mpr (hn₁ ▸ le_queueMax est n))
        ⟨n₀, mem_univ _, Nat.cast_lt.mpr (hn₀ ▸ hn₁ ▸ hlt)⟩).trans_eq (by simp [mul_comm])
    exact absurd (Finset.mem_filter.mp (hS_univ ▸ mem_univ n₁ : n₁ ∈ S)).2 (not_le_of_gt havg)
  · obtain ⟨j_out, hj_out⟩ : ∃ j : Fin N, j ∉ S := by
      by_contra! h; exact hS_univ (eq_univ_iff_forall.mpr h)
    have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr (belowAvgSet_nonempty est)
    have hS_lt : S.card < N := by simpa using Finset.card_lt_card (ssubset_univ_iff.mpr hS_univ)
    let k : Fin N := ⟨S.card, hS_lt⟩; let μ_S := ∑ j ∈ S, μ j
    have hμ_S : 0 < μ_S := Finset.sum_pos (fun j _ ↦ hμ j) (belowAvgSet_nonempty est)
    have hμ_S_le : μ_S ≤ μ_sum - μ_min := by
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ (insert j_out S))
        fun j _ _ ↦ (hμ j).le
      rw [Finset.sum_insert hj_out] at hsub; linarith [Finset.inf'_le μ (mem_univ j_out)]
    have hmem_S (n : Fin N) : σ n ∈ belowAvgSet est ↔ n < k := by
      simpa [Fin.lt_def, k, S, σ] using mem_sort_belowAvgSet_iff est n
    have hpref_in (n : Fin N) (hn : n < k) : dispatchPref μ (ljbaStrategy M N μ hμ) m est σ n =
        μ (σ n) * (μ_sum - μ_S) / (μ_S * μ_sum) := by
      rw [dispatchPref_def, dispatchBeta_def, ljbaStrategy_routeProb]
      simp only [(hmem_S n).mpr hn, ↓reduceIte]; change μ (σ n) / μ_S - μ (σ n) / μ_sum = _
      field_simp [hμ_S.ne', hμ_sum.ne']
    have hneg (n : Fin N) (hn : k ≤ n) : dispatchPref μ (ljbaStrategy M N μ hμ) m est σ n ≤
        -(μ_min ^ 2 / (μ_sum * (μ_sum - μ_min))) := by
      rw [dispatchPref_def, dispatchBeta_def, ljbaStrategy_routeProb]
      simp only [mt (hmem_S n).mp (not_lt.mpr hn), ↓reduceIte, zero_sub, neg_le_neg_iff, sq,
        mul_div_mul_comm]
      exact ((mul_le_mul_of_nonneg_left ((div_le_one hdiff).mpr (by linarith)) (div_nonneg hμ_min.le
        hμ_sum.le)).trans_eq (mul_one _)).trans (div_le_div_of_nonneg_right
        (Finset.inf'_le μ (mem_univ _)) hμ_sum.le)
    refine ⟨σ, hσ, ⟨k, hS_pos, fun n hn ↦ hpref_in n hn ▸ div_nonneg (mul_nonneg (hμ _).le
      (by linarith [hμ j_out])) (mul_pos hμ_S hμ_sum).le, fun n hn ↦ (hneg n hn).trans
      (neg_nonpos.mpr (by positivity))⟩, fun _ ↦ ⟨?_, hneg ⟨N - 1, Nat.sub_lt (NeZero.pos N)
      Nat.one_pos⟩ (Fin.le_def.mpr (by dsimp [k]; omega))⟩⟩
    rw [hpref_in _ (Fin.lt_def.mpr (by dsimp [k]; omega)), sq]
    exact div_le_div₀ (mul_nonneg (hμ _).le (by linarith [hμ j_out])) (mul_le_mul (Finset.inf'_le μ
      (mem_univ _)) (by linarith [Finset.inf'_le μ (mem_univ j_out)]) hμ_min.le (hμ _).le)
      (mul_pos hμ_S hμ_sum) (by nlinarith)
theorem ljbaStrategy_isTilted {M N : ℕ} [NeZero N] (hN : 2 ≤ N) (μ : Fin N → ℝ)
    (hμ : ∀ j, 0 < μ j) : (ljbaStrategy M N μ hμ).IsTilted μ :=
  (ljbaStrategy_isDeltaTilted hN μ hμ).isTilted

/-- **Errata Counterexample 1B (`README.md#formalization-notes` Item 1):** `ljbaStrategy 1 3` fails
fixed-`k`
`IsLiteralOverlapTiltedAt` (`![0, 2, 2]` vs `![0, 0, 3]`). -/
theorem not_isLiteralOverlapTiltedAt_ljba :
    ¬ (ljbaStrategy 1 3 (fun _ ↦ 1) (by simp)).IsLiteralOverlapTiltedAt (fun _ ↦ 1) 0 := by
  rw [DispatchStrategy.isLiteralOverlapTiltedAt_iff]; rintro ⟨k, hk1, hall⟩
  rcases (by fin_cases k <;> simp_all : k = 1 ∨ k = 2) with rfl | rfl
  · obtain ⟨σ, hσ, _, hge⟩ := hall ![0, 0, 3]
    have h0 : ∀ x : Fin 3, x ≠ 2 → (![0, 0, 3] : Fin 3 → ℕ) x = 0 := by decide
    have hσ2 : σ 2 = 2 := by
      by_contra hne
      obtain ⟨i, hi⟩ := σ.surjective 2
      exact absurd
        ((isEstSortingPerm_iff.mp hσ) (Fin.le_def.mpr (by omega : i.1 ≤ (2 : Fin 3).1)))
        (by simp [hi, h0 _ hne])
    have hmem : σ 1 ∈ belowAvgSet ![0, 0, 3] := Finset.mem_filter.mpr ⟨mem_univ _, by
      rw [queueAvg_def, queueL1_def, Fin.sum_univ_three, h0 _ (hσ2 ▸ σ.injective.ne (by decide))]
      simp⟩
    have heq : belowAvgSet (![0, 0, 3] : Fin 3 → ℕ) = {0, 1} := by
      ext x; fin_cases x <;> simp [belowAvgSet, queueAvg_def, queueL1_def, Fin.sum_univ_three]
    have hpref := hge 1 le_rfl; rw [dispatchPref_def, dispatchBeta_def, ljbaStrategy_routeProb]
      at hpref; simp only [hmem, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      at hpref; rw [heq, Finset.card_pair (by decide : (0 : Fin 3) ≠ 1)] at hpref; norm_num at hpref
  · obtain ⟨σ, hσ, hle, _⟩ := hall ![0, 2, 2]
    have h2 : ∀ x : Fin 3, x ≠ 0 → (![0, 2, 2] : Fin 3 → ℕ) x = 2 := by decide
    have hσ0 : σ 0 = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ := σ.surjective 0
      exact absurd ((isEstSortingPerm_iff.mp hσ) (Fin.zero_le i)) (by simp [hi, h2 _ hne])
    have hnot : σ 1 ∉ belowAvgSet ![0, 2, 2] := by
      rw [belowAvgSet, Finset.mem_filter, not_and]; intro _; rw [queueAvg_def, queueL1_def,
        Fin.sum_univ_three, h2 _ (hσ0 ▸ σ.injective.ne (by decide))]; simp; norm_num
    have hpref := hle 1 (by decide); rw [dispatchPref_def, dispatchBeta_def,
      ljbaStrategy_routeProb] at hpref; simp [hnot] at hpref; norm_num at hpref

/-- **Errata Counterexample 1C (`README.md#formalization-notes` Item 1):** `ljbaStrategy 1 2` fails
`IsUnconditionalDeltaTiltedAt` at `est = 0`. -/
theorem not_isUnconditionalDeltaTiltedAt_ljba : ¬ ∃ δ,
    (ljbaStrategy 1 2 (fun _ ↦ 1) (by simp)).IsUnconditionalDeltaTiltedAt (fun _ ↦ 1) 0 δ := by
  rintro ⟨δ, h⟩
  obtain ⟨hδ0, hall⟩ := DispatchStrategy.isUnconditionalDeltaTiltedAt_iff.mp h
  obtain ⟨σ, _, _, h1, _⟩ := hall 0
  have hall_univ : belowAvgSet (0 : Fin 2 → ℕ) = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun _ ↦ by simp [belowAvgSet, queueAvg_def, queueL1_def]
  rw [dispatchPref_def, dispatchBeta_def, ljbaStrategy_routeProb] at h1
  simp [hall_univ] at h1; linarith

/-- Finset of all `d`-element subsets of `Fin N`. -/
def dSubsets (N d : ℕ) : Finset (Finset (Fin N)) := Finset.univ.powersetCard d
lemma dSubsets_def (N d : ℕ) : dSubsets N d = Finset.univ.powersetCard d := by rfl
theorem dSubsets_card (N d : ℕ) : (dSubsets N d).card = N.choose d := by simp [dSubsets_def]
theorem dSubsets_nonempty {N d : ℕ} (hdN : d ≤ N) : (dSubsets N d).Nonempty :=
  Finset.card_pos.mp (by rw [dSubsets_card]; exact Nat.choose_pos hdN)

/-- **Local--Power-of-`d` (L-Pod)** dispatching strategy (`main.tex:69-74`). -/
noncomputable def lpodStrategy (M N d : ℕ) [NeZero N] (_hd1 : 1 ≤ d) (hdN : d ≤ N) :
    DispatchStrategy M N where
  routePMF := fun _ est ↦
    (PaperLib.PMF.uniformOfFinset (dSubsets N d) (dSubsets_nonempty hdN)).map fun S ↦
      if hS : S.Nonempty then Tuple.sort est ((S.image (Tuple.sort est).symm).min' (hS.image _))
      else ⟨0, NeZero.pos N⟩
theorem lpodStrategy_routeProb_sort {M N d : ℕ} [NeZero N] (hd1 : 1 ≤ d) (hdN : d ≤ N)
    (m : Fin M) (est : Fin N → ℕ) (j : Fin N) : (lpodStrategy M N d hd1 hdN).routeProb m est
      (Tuple.sort est j) = ((N - 1 - j.1).choose (d - 1) : ℝ) / (N.choose d : ℝ) := by
  rw [DispatchStrategy.routeProb_def]
  change (((PaperLib.PMF.uniformOfFinset (dSubsets N d) (dSubsets_nonempty hdN)).map _)
    (Tuple.sort est j)).toReal = _
  rw [PaperLib.InformationTheory.toReal_map_uniformOfFinset (dSubsets_nonempty hdN), dSubsets_card]
  congr 2
  let σ := Tuple.sort est; let U : Finset (Fin N) := (Finset.Ici j).image σ
  have hU_sub : U.card - 1 = N - 1 - j.1 := by
    rw [Finset.card_image_of_injective _ σ.injective, show Finset.Ici j = insert j (Finset.Ioi j)
      from by ext x; simp [le_iff_eq_or_lt], Finset.card_insert_of_notMem Finset.notMem_Ioi_self,
      Fin.card_Ioi]; omega
  have hfilt : ((dSubsets N d).filter fun S ↦ (if hS : S.Nonempty then
      σ ((S.image σ.symm).min' (hS.image _)) else ⟨0, NeZero.pos N⟩) = σ j) =
      (U.powersetCard d).filter (σ j ∈ ·) := by
    ext S; simp only [Finset.mem_filter, dSubsets_def, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]; constructor
    · rintro ⟨hcard, hmin⟩; have hSne : S.Nonempty := Finset.card_pos.mp (hcard ▸ hd1)
      split_ifs at hmin; have hmj : (S.image σ.symm).min' (hSne.image _) = j := σ.injective hmin
      refine ⟨⟨fun y hy ↦ Finset.mem_image.mpr ⟨σ.symm y, Finset.mem_Ici.mpr (hmj ▸
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ hy)), σ.apply_symm_apply y⟩, hcard⟩, ?_⟩
      obtain ⟨y, _, hyj⟩ := Finset.mem_image.mp (hmj ▸ Finset.min'_mem _ (hSne.image _))
      rwa [← hyj, σ.apply_symm_apply]
    · rintro ⟨⟨hSU, hcard⟩, hjS⟩; have hSne : S.Nonempty := ⟨σ j, hjS⟩; refine ⟨hcard, ?_⟩
      split_ifs; refine congrArg σ ((Finset.min'_eq_iff _ _ j).mpr ⟨Finset.mem_image.mpr ⟨σ j, hjS,
        σ.symm_apply_apply j⟩, fun x hx ↦ ?_⟩); obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (hSU hyS); simpa using Finset.mem_Ici.mp hz
  rw [hfilt, card_powersetCard_mem (Finset.mem_image_of_mem σ (Finset.mem_Ici.mpr le_rfl)) hd1,
    hU_sub]
private lemma div_sum_const {N : ℕ} [NeZero N] {μ : Fin N → ℝ} {c : ℝ} (hc : 0 < c)
    (hμ : ∀ j, μ j = c) (k : Fin N) : μ k / ∑ j : Fin N, μ j = 1 / (N : ℝ) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N); simp_rw [hμ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hc.ne', hN.ne']

/-- At rank `0`, L-Pod with `1 ≤ d ≤ N` and homogeneous rates has `Δ_0 = (d - 1) / N`. -/
theorem dispatchPref_lpodStrategy_zero {M N d : ℕ} [NeZero N] (hd1 : 1 ≤ d) (hdN : d ≤ N)
    {μ : Fin N → ℝ} {c : ℝ} (hc : 0 < c) (hμ : ∀ j, μ j = c) (m : Fin M) (est : Fin N → ℕ) :
    dispatchPref μ (lpodStrategy M N d hd1 hdN) m est (Tuple.sort est) ⟨0, NeZero.pos N⟩ =
      ((d : ℝ) - 1) / (N : ℝ) := by
  rw [dispatchPref_def, dispatchBeta_def, lpodStrategy_routeProb_sort]
  simp only [Nat.sub_zero, choose_pred_div_choose hd1 hdN, div_sum_const hc hμ]; ring

/-- At rank `N - 1`, L-Pod with `2 ≤ d ≤ N` and homogeneous rates has `Δ_{N-1} = -1 / N`. -/
theorem dispatchPref_lpodStrategy_last {M N d : ℕ} [NeZero N] (hd2 : 2 ≤ d) (hdN : d ≤ N)
    {μ : Fin N → ℝ} {c : ℝ} (hc : 0 < c) (hμ : ∀ j, μ j = c) (m : Fin M) (est : Fin N → ℕ) :
    dispatchPref μ (lpodStrategy M N d (by omega) hdN) m est (Tuple.sort est)
      ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ = -1 / (N : ℝ) := by
  rw [dispatchPref_def, dispatchBeta_def, lpodStrategy_routeProb_sort, Nat.sub_self,
    Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div, zero_sub, div_sum_const hc hμ]
  ring

/-- L-Pod (`2 ≤ d ≤ N`) is unconditionally `(1 / N)`-tilted for homogeneous servers. -/
theorem lpodStrategy_isUnconditionalDeltaTilted {M N d : ℕ} [NeZero N] (hd2 : 2 ≤ d)
    (hdN : d ≤ N) {μ : Fin N → ℝ} {c : ℝ} (hc : 0 < c) (hμ : ∀ j, μ j = c) (m : Fin M) :
    (lpodStrategy M N d (by omega) hdN).IsUnconditionalDeltaTiltedAt μ m (1 / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [DispatchStrategy.isUnconditionalDeltaTiltedAt_iff]; refine ⟨div_pos one_pos hN, fun est ↦ ?_⟩
  let σ := Tuple.sort est; let Δ := dispatchPref μ (lpodStrategy M N d (by omega) hdN) m est σ
  have hΔ_anti : Antitone Δ := fun a b hab ↦ by
    dsimp [Δ]; rw [dispatchPref_def, dispatchBeta_def, dispatchPref_def, dispatchBeta_def,
      lpodStrategy_routeProb_sort, lpodStrategy_routeProb_sort, div_sum_const hc hμ,
      div_sum_const hc hμ]
    refine sub_le_sub_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) _
    exact_mod_cast Nat.choose_le_choose (d - 1) (Nat.sub_le_sub_left (Fin.le_def.mp hab) (N - 1))
  have h0_ge : 1 / (N : ℝ) ≤ Δ ⟨0, NeZero.pos N⟩ := (div_le_div_of_nonneg_right
    (by linarith [show (2 : ℝ) ≤ d from by exact_mod_cast hd2]) hN.le).trans_eq
    (dispatchPref_lpodStrategy_zero (by omega) hdN hc hμ m est).symm
  have hN_le : Δ ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ ≤ -(1 / (N : ℝ)) := by
    dsimp [Δ]; rw [dispatchPref_lpodStrategy_last hd2 hdN hc hμ m est]; ring_nf; exact le_rfl
  let negSet : Finset (Fin N) := Finset.univ.filter fun j ↦ Δ j < 0
  have hneg_ne : negSet.Nonempty := ⟨⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩,
    Finset.mem_filter.mpr ⟨mem_univ _, by linarith [hN_le, div_pos one_pos hN]⟩⟩
  let k := negSet.min' hneg_ne
  have hk_mem : Δ k < 0 := (Finset.mem_filter.mp (Finset.min'_mem negSet hneg_ne)).2
  have hk1 : 1 ≤ k.1 := by
    by_contra hk0; rw [show k = ⟨0, NeZero.pos N⟩ from Fin.ext (by change k.1 = 0; omega)]
      at hk_mem; linarith [h0_ge, div_pos one_pos hN]
  refine ⟨σ, isEstSortingPerm_iff.mpr (Tuple.monotone_sort est), ⟨k, hk1, fun j hj ↦ by
      by_contra! hlt; exact not_lt_of_ge (Finset.min'_le negSet j
        (Finset.mem_filter.mpr ⟨mem_univ _, hlt⟩)) hj,
    fun j hj ↦ (hΔ_anti hj).trans hk_mem.le⟩, h0_ge, hN_le⟩
theorem lpodStrategy_isDeltaTilted {M N d : ℕ} [NeZero N] (hd2 : 2 ≤ d) (hdN : d ≤ N)
    {μ : Fin N → ℝ} {c : ℝ} (hc : 0 < c) (hμ : ∀ j, μ j = c) :
    (lpodStrategy M N d (by omega) hdN).IsDeltaTilted μ (1 / (N : ℝ)) :=
  DispatchStrategy.isDeltaTilted_iff.mpr fun m ↦
    (lpodStrategy_isUnconditionalDeltaTilted hd2 hdN hc hμ m).isDeltaTiltedAt

end DispatchExamples

/-! ### 2. Push-Update, Pull-Update, and `README.md#formalization-notes` Item 2 Counterexample -/

section UpdateExamples

private noncomputable def pushDispatcherPMF (N d : ℕ) (hdN : d ≤ N) (pHat : ℝ) (hp0 : 0 < pHat)
    (hp1 : pHat ≤ 1) (arrCount : ℕ) : PMF (Fin N → Bool) :=
  if 0 < arrCount then (coinPMF pHat hp0.le hp1).bind fun b ↦ if b then
    (PaperLib.PMF.uniformOfFinset (dSubsets N d) (dSubsets_nonempty hdN)).map fun S n ↦
      decide (n ∈ S)
    else PMF.pure (fun _ ↦ false) else PMF.pure (fun _ ↦ false)
private lemma pushDispatcherPMF_map_eval {N d : ℕ} (hd1 : 1 ≤ d) (hdN : d ≤ N) (pHat : ℝ)
    (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) (arrCount : ℕ) (n : Fin N) :
    ((pushDispatcherPMF N d hdN pHat hp0 hp1 arrCount).map (fun v ↦ v n)) true =
      if 0 < arrCount then ENNReal.ofReal (pHat * (d : ℝ) / (N : ℝ)) else 0 := by
  dsimp [pushDispatcherPMF]; split_ifs
  · rw [PMF.map_bind, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, coinPMF_apply,
      PMF.map_comp, PMF.pure_map, PMF.pure_apply, mul_zero, add_zero]
    have hc : ((dSubsets N d).filter fun S ↦ decide (n ∈ S) = true).card =
        (N - 1).choose (d - 1) := by
      simpa [dSubsets_def] using card_powersetCard_mem (mem_univ n) hd1
    have hmap : ((PaperLib.PMF.uniformOfFinset (dSubsets N d) (dSubsets_nonempty hdN)).map
        (fun S ↦ decide (n ∈ S))) true = ENNReal.ofReal ((d : ℝ) / (N : ℝ)) := by
      rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
        PaperLib.InformationTheory.toReal_map_uniformOfFinset (dSubsets_nonempty hdN), hc,
        dSubsets_card, choose_pred_div_choose hd1 hdN]
    dsimp only [Function.comp_def]
    rw [hmap, ← ENNReal.ofReal_mul hp0.le, mul_div_assoc']
  · simp [PMF.pure_map, PMF.pure_apply]

/-- **Push-Update** end-of-slot memory update strategy (`main.tex:77-81`). -/
noncomputable def pushUpdateStrategy (M N d : ℕ) (_hd1 : 1 ≤ d) (hdN : d ≤ N) (pHat : ℝ)
    (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) : UpdateStrategy M N where
  updPMF := fun _ arr _ _ ↦ PMF.pi fun m ↦ pushDispatcherPMF N d hdN pHat hp0 hp1 (arr m)

/-- Push-Update satisfies `HasUniformUpdateProb` (`p = sys.p₀ * pHat * d / N`). -/
theorem hasUniformUpdateProb_pushUpdate {M N : ℕ} (sys : LoadBalancingSystem M N)
    (dispatch : DispatchStrategy M N) (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) (pHat : ℝ)
    (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) : HasUniformUpdateProb sys
      ⟨dispatch, pushUpdateStrategy M N d hd1 hdN pHat hp0 hp1⟩
      (sys.p₀ * pHat * (d : ℝ) / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (hd1.trans hdN); have := sys.hp₀
  rw [hasUniformUpdateProb_iff]; refine ⟨by positivity, fun z m n ↦ ?_⟩
  rw [updateProb_eq_toReal_lintegral]; let c := ENNReal.ofReal (pHat * (d : ℝ) / (N : ℝ))
  simp_rw [show ∀ e : (Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ),
      (((pushUpdateStrategy M N d hd1 hdN pHat hp0 hp1).updPMF z e.1 e.2.1 e.2.2).map
        (fun u ↦ u m n)) true = if 0 < e.1 m then c else 0 from fun e ↦ by
    change ((PMF.pi _).map
        ((fun v : Fin N → Bool ↦ v n) ∘ fun u : Fin M → Fin N → Bool ↦ u m)) true = _
    rw [← PMF.map_comp, pmfPi_map_eval, pushDispatcherPMF_map_eval hd1 hdN pHat hp0 hp1]]
  rw [lintegral_comp_mp (show MeasurePreserving Prod.fst (slotExogPMF sys ⟨dispatch,
        pushUpdateStrategy M N d hd1 hdN pHat hp0 hp1⟩ z).toMeasure sys.arrLaw.toMeasure from
      slotExogPMF_toMeasure _ _ _ ▸ MeasureTheory.measurePreserving_fst)
      (fun a : Fin M → ℕ ↦ if 0 < a m then c else 0),
    show (fun a : Fin M → ℕ ↦ if 0 < a m then c else 0) =
      {a : Fin M → ℕ | 0 < a m}.indicator (fun _ ↦ c) from by ext a; simp [Set.indicator_apply],
    lintegral_indicator_const MeasurableSet.of_discrete, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  exact (mul_le_mul_of_nonneg_left (sys.hArrPos m) (by positivity)).trans_eq' (by ring)

/-- Under support clearing for `m`, Push-Update satisfies `HasZeroQueueUpdateStep`. -/
theorem hasZeroQueueUpdateStep_pushUpdate {M N : ℕ} (sys : LoadBalancingSystem M N)
    (dispatch : DispatchStrategy M N) (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N) (pHat : ℝ)
    (hp0 : 0 < pHat) (hp1 : pHat ≤ 1)
    (hsupp : ∀ m : Fin M, ∃ a : Fin M → ℕ, 0 < sys.arrLaw a ∧ 0 < a m ∧
      ∀ n : Fin N, ∃ s : ℕ, totalArrival a ≤ s ∧ 0 < sys.servLaw n s) :
    HasZeroQueueUpdateStep sys ⟨dispatch, pushUpdateStrategy M N d hd1 hdN pHat hp0 hp1⟩ := by
  rw [hasZeroQueueUpdateStep_iff]; intro est m n; obtain ⟨arr, harr_pos, ham_pos, hs⟩ := hsupp m
  choose serv hserv_ge hserv_pos using hs
  obtain ⟨dest, hdest⟩ := (PMF.pi fun m' ↦ dispatch.routePMF m' (est m')).support_nonempty
  obtain ⟨S', hS'⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase n) (n := d - 1)
    (by rw [Finset.card_erase_of_mem (mem_univ n), Finset.card_univ, Fintype.card_fin]; omega)
  have hS : insert n S' ∈ dSubsets N d := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
    rw [Finset.card_insert_of_notMem fun h ↦ (Finset.mem_erase.mp (hS'.1 h)).1 rfl, hS'.2,
      Nat.sub_add_cancel hd1]⟩
  choose udef hudef using fun m' : Fin M ↦
    (pushDispatcherPMF N d hdN pHat hp0 hp1 (arr m')).support_nonempty
  let upd : Fin M → Fin N → Bool :=
    fun m' ↦ if m' = m then (fun i ↦ decide (i ∈ insert n S')) else udef m'
  refine ⟨(arr, dest, serv, upd), slotSamplePMF_pos_of_parts sys _ (0, est) harr_pos.ne'
    ((PMF.mem_support_iff _ _).mp hdest) ((PMF.pi_apply sys.servLaw serv).symm ▸
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hserv_pos i).ne') ?_, ?_, by simp [upd]⟩
  · change PMF.pi (fun m' ↦ pushDispatcherPMF N d hdN pHat hp0 hp1 (arr m')) upd ≠ 0
    rw [PMF.pi_apply, Finset.prod_ne_zero_iff]; intro m' _; dsimp [upd]; split_ifs with hm'
    · subst hm'; dsimp [pushDispatcherPMF]; simp only [ham_pos, ↓reduceIte, PMF.bind_apply]
      refine ne_of_gt (lt_of_lt_of_le ?_ (le_tsum _ true))
      refine pos_iff_ne_zero.mpr (mul_ne_zero (by simpa using hp0) ?_)
      simp only [↓reduceIte, PMF.map_apply]; refine ne_of_gt (lt_of_lt_of_le ?_ (le_tsum _
        (insert n S')))
      simp [PaperLib.PMF.uniformOfFinset_def, hS, ENNReal.inv_pos, ENNReal.natCast_ne_top]
    · exact (PMF.mem_support_iff _ _).mp (hudef m')
  · ext i; simp only [nextQueue_apply, Pi.zero_apply, zero_add]
    exact Nat.sub_eq_zero_of_le ((le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (mem_univ i)) (sum_routedArrivals arr dest).le).trans (hserv_ge i))
private noncomputable def pullServerPMF (M : ℕ) [NeZero M] (pHat : ℝ) (hp0 : 0 < pHat)
    (hp1 : pHat ≤ 1) (trig idle : Bool) : PMF (Option (Fin M)) :=
  if trig then if idle then
    (PaperLib.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty).map some
    else (coinPMF pHat hp0.le hp1).bind fun b ↦ if b then
      (PaperLib.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty).map some
      else PMF.pure none
  else PMF.pure none
private lemma pullServerPMF_some_ge {M : ℕ} [NeZero M] (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1)
    (idle : Bool) (m : Fin M) :
    ENNReal.ofReal (pHat / (M : ℝ)) ≤ pullServerPMF M pHat hp0 hp1 true idle (some m) := by
  have hunif : ((PaperLib.PMF.uniformOfFinset (Finset.univ : Finset (Fin M))
      Finset.univ_nonempty).map some) (some m) = (M : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single m (fun _ _ h ↦ by simp [Ne.symm h])
      (fun hm ↦ absurd (mem_univ m) hm)]
    simp [PaperLib.PMF.uniformOfFinset_def]
  rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (NeZero.pos M)), ENNReal.ofReal_natCast,
    div_eq_mul_inv]; dsimp [pullServerPMF]; split_ifs
  · exact hunif ▸ (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_one.mpr hp1)
      (by positivity)).trans_eq (one_mul _)
  · rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]; simp [hunif]
private lemma pull_map_eval {M N : ℕ} (h : Fin N → PMF (Option (Fin M))) (m : Fin M) (n : Fin N) :
    (((PMF.pi h).map fun report m' n' ↦ report n' == some m').map fun u ↦ u m n) true =
      h n (some m) := by
  rw [PMF.map_comp]
  change ((PMF.pi h).map ((fun o : Option (Fin M) ↦ o == some m) ∘ fun r ↦ r n)) true = _
  rw [← PMF.map_comp, pmfPi_map_eval, PMF.map_apply]; simp only [eq_comm (a := true), beq_iff_eq]
  exact tsum_ite_eq (some m) (h n)
private noncomputable def pullUpdateOf (M N : ℕ) [NeZero M] (pHat : ℝ) (hp0 : 0 < pHat)
    (hp1 : pHat ≤ 1)
    (trig : LEDState M N → (Fin M → ℕ) → (Fin M → Fin N) → (Fin N → ℕ) → Fin N → Bool) :
    UpdateStrategy M N where
  updPMF := fun z arr dest serv ↦ (PMF.pi fun n ↦ pullServerPMF M pHat hp0 hp1
    (trig z arr dest serv n) (decide (nextQueue z.1 (routedArrivals arr dest) serv n = 0))).map
    fun report m n ↦ report n == some m

/-- **Pull-Update** end-of-slot memory update strategy (`main.tex:83-91`). -/
noncomputable def pullUpdateStrategy (M N : ℕ) [NeZero M] (pHat : ℝ) (hp0 : 0 < pHat)
    (hp1 : pHat ≤ 1) : UpdateStrategy M N :=
  pullUpdateOf M N pHat hp0 hp1 fun _ _ _ serv n ↦ decide (0 < serv n)

/-- Uniform update lower bound for `pullUpdateStrategy`, depending only on `(M, pHat, servLaw)`. -/
noncomputable def pullUpdateLowerBound (M : ℕ) {N : ℕ} (servLaw : Fin N → PMF ℕ) (pHat : ℝ) : ℝ :=
  if hN : N = 0 then pHat / (M : ℝ)
  else (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩)
    fun n : Fin N ↦ (servLaw n).toMeasure.real {s : ℕ | 0 < s}) * (pHat / (M : ℝ))
lemma pullUpdateLowerBound_def (M : ℕ) {N : ℕ} (servLaw : Fin N → PMF ℕ) (pHat : ℝ) :
    pullUpdateLowerBound M servLaw pHat = if hN : N = 0 then pHat / (M : ℝ)
      else (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩)
        fun n : Fin N ↦ (servLaw n).toMeasure.real {s : ℕ | 0 < s}) * (pHat / (M : ℝ)) := by rfl
theorem pullUpdateLowerBound_pos {M N : ℕ} [NeZero M] (sys : LoadBalancingSystem M N)
    {pHat : ℝ} (hp0 : 0 < pHat) : 0 < pullUpdateLowerBound M sys.servLaw pHat := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M); rw [pullUpdateLowerBound_def]
  split_ifs with hN
  · exact div_pos hp0 hM
  · refine mul_pos ((Finset.lt_inf'_iff _).mpr fun n _ ↦ ?_) (div_pos hp0 hM)
    obtain ⟨s₀, hs₀, hpos⟩ := sys.exists_pos_servLaw n
    exact (ENNReal.toReal_pos hpos.ne' ((sys.servLaw n).apply_ne_top s₀)).trans_le
      (pmf_le_toMeasure_real (sys.servLaw n) hs₀)

/-- Pull-Update satisfies `HasUniformUpdateProb` (`p = pullUpdateLowerBound M sys.servLaw pHat`). -/
theorem hasUniformUpdateProb_pullUpdate {M N : ℕ} [NeZero M] (sys : LoadBalancingSystem M N)
    (dispatch : DispatchStrategy M N) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    HasUniformUpdateProb sys ⟨dispatch, pullUpdateStrategy M N pHat hp0 hp1⟩
      (pullUpdateLowerBound M sys.servLaw pHat) := by
  rw [hasUniformUpdateProb_iff]; refine ⟨pullUpdateLowerBound_pos sys hp0, fun z m n ↦ ?_⟩
  rw [updateProb_eq_toReal_lintegral]; let c := ENNReal.ofReal (pHat / (M : ℝ))
  have hlint_le : c * (sys.servLaw n).toMeasure {s : ℕ | 0 < s} ≤
      ∫⁻ e, (((pullUpdateStrategy M N pHat hp0 hp1).updPMF z e.1 e.2.1 e.2.2).map (fun u ↦ u m n))
        true ∂(slotExogPMF sys ⟨dispatch, pullUpdateStrategy M N pHat hp0 hp1⟩ z).toMeasure := by
    rw [← lintegral_indicator_const MeasurableSet.of_discrete, ← lintegral_comp_mp (show
      MeasurePreserving (fun e : (Fin M → ℕ) × (Fin M → Fin N) × (Fin N → ℕ) ↦ e.2.2 n)
        (slotExogPMF sys ⟨dispatch, pullUpdateStrategy M N pHat hp0 hp1⟩ z).toMeasure
        (sys.servLaw n).toMeasure from slotExogPMF_toMeasure _ _ _ ▸
        (measurePreserving_eval_pmfPi sys.servLaw n).comp (measurePreserving_snd.comp
          measurePreserving_snd))]
    refine lintegral_mono fun e ↦ ?_
    change {s : ℕ | 0 < s}.indicator (fun _ ↦ c) (e.2.2 n) ≤
      (((PMF.pi _).map fun report m' n' ↦ report n' == some m').map fun u ↦ u m n) true
    rw [pull_map_eval, Set.indicator_apply]; split_ifs with hs
    · change c ≤ pullServerPMF M pHat hp0 hp1 (decide (0 < e.2.2 n)) _ (some m)
      rw [decide_eq_true (show 0 < e.2.2 n from hs)]; exact pullServerPMF_some_ge pHat hp0 hp1 _ m
    · exact bot_le
  have hr := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
    ((lintegral_mono fun _ ↦ PMF.coe_le_one _ _).trans_eq (by simp))) hlint_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr
  refine le_trans ?_ hr; rw [pullUpdateLowerBound_def]; split_ifs with hN
  · subst hN; exact Fin.elim0 n
  · rw [mul_comm (pHat / (M : ℝ))]
    exact mul_le_mul_of_nonneg_right (Finset.inf'_le _ (mem_univ n)) (by positivity)

/-- Pull-Update satisfies `HasZeroQueueUpdateStep` unconditionally. -/
theorem hasZeroQueueUpdateStep_pullUpdate {M N : ℕ} [NeZero M] (sys : LoadBalancingSystem M N)
    (dispatch : DispatchStrategy M N) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) :
    HasZeroQueueUpdateStep sys ⟨dispatch, pullUpdateStrategy M N pHat hp0 hp1⟩ := by
  rw [hasZeroQueueUpdateStep_iff]; intro est m n
  choose serv hserv1 hserv_pos using sys.exists_pos_servLaw
  obtain ⟨dest, hdest⟩ := (PMF.pi fun m' ↦ dispatch.routePMF m' (est m')).support_nonempty
  let upd : Fin M → Fin N → Bool := fun m' _ ↦ (some m : Option (Fin M)) == some m'
  refine ⟨(0, dest, serv, upd), slotSamplePMF_pos_of_parts sys _ (0, est) sys.hZeroArr.ne'
    ((PMF.mem_support_iff _ _).mp hdest) ((PMF.pi_apply sys.servLaw serv).symm ▸
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hserv_pos i).ne') ?_, by ext i; simp, by simp [upd]⟩
  change ((PMF.pi _).map fun r m' n' ↦ r n' == some m') upd ≠ 0; rw [PMF.map_apply]
  refine (lt_of_lt_of_le ?_ (le_tsum _ (fun _ ↦ some m))).ne'
  simp only [upd, ↓reduceIte, PMF.pi_apply]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_)
  rw [decide_eq_true (Nat.pos_of_ne_zero (by have := hserv1 i; omega)),
    show decide (nextQueue 0 (routedArrivals 0 dest) serv i = 0) = true by simp]
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (div_pos hp0 (Nat.cast_pos.mpr (NeZero.pos M))))
    (pullServerPMF_some_ge pHat hp0 hp1 true m)).ne'

/-- **Errata variant (`README.md#formalization-notes` Item 2):** Pull-Update triggered on actual
task completions
`0 < min (Q_n + A_n) S_n` (`main.tex:84`). -/
noncomputable def pullUpdateActualStrategy (M N : ℕ) [NeZero M] (pHat : ℝ) (hp0 : 0 < pHat)
    (hp1 : pHat ≤ 1) : UpdateStrategy M N := pullUpdateOf M N pHat hp0 hp1 fun z arr dest serv n ↦
  decide (0 < min (z.1 n + routedArrivals arr dest n) (serv n))

/-- **Errata Counterexample 2 (`README.md#formalization-notes` Item 2):** on `M = 1, N = 2` with
`ljsqCanonical 1 2`
at `initLEDState 1 2`, `pullUpdateActualStrategy` has zero update probability at server `1`. -/
theorem updateProb_pullUpdateActual_eq_zero (sys : LoadBalancingSystem 1 2) (pHat : ℝ)
    (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) : updateProb sys ⟨ljsqCanonical 1 2,
      pullUpdateActualStrategy 1 2 pHat hp0 hp1⟩ (initLEDState 1 2) 0 1 = 0 := by
  rw [updateProb_eq_toReal_lintegral]
  let pol : LEDPolicy 1 2 := ⟨ljsqCanonical 1 2, pullUpdateActualStrategy 1 2 pHat hp0 hp1⟩
  have hzero : (∫⁻ e, ((pol.update.updPMF (initLEDState 1 2) e.1 e.2.1 e.2.2).map
      (fun u ↦ u 0 1)) true ∂(slotExogPMF sys pol (initLEDState 1 2)).toMeasure) = 0 := by
    rw [lintegral_countable', tsum_eq_zero_iff]; rintro ⟨arr, dest, serv⟩
    by_cases hd0 : dest 0 = 0
    · dsimp [pol, pullUpdateActualStrategy, pullUpdateOf]
      change (((PMF.pi _).map fun (r : Fin 2 → Option (Fin 1)) m' n' ↦ r n' == some m').map
        fun u ↦ u 0 1) true * _ = 0
      rw [pull_map_eval, show decide (0 < min ((initLEDState 1 2).1 1 + routedArrivals arr dest 1)
        (serv 1)) = false by simp [initLEDState_def, routedArrivals_def, hd0]]; simp [pullServerPMF]
    · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), slotExogPMF_apply]
      have hsort : Tuple.sort (0 : Fin 2 → ℕ) = Equiv.refl _ :=
        Tuple.sort_eq_refl_iff_monotone.mpr fun _ _ _ ↦ le_rfl
      have hr0 : pol.dispatch.routePMF 0 ((initLEDState 1 2).2 0) (dest 0) = 0 := by
        dsimp [pol]; rw [initLEDState_def]; change (ljsqCanonical 1 2).routePMF 0 0 (dest 0) = 0
        rw [ljsqCanonical_def, ljsqStrategy_routePMF, PMF.pure_apply, hsort, Equiv.refl_apply]
        simp [hd0]
      simp [PMF.pi_apply, hr0]
  rw [hzero, ENNReal.toReal_zero]
theorem not_hasUniformUpdateProb_pullUpdateActual (sys : LoadBalancingSystem 1 2) (pHat : ℝ)
    (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) : ¬ ∃ p, HasUniformUpdateProb sys
      ⟨ljsqCanonical 1 2, pullUpdateActualStrategy 1 2 pHat hp0 hp1⟩ p := by
  rintro ⟨p, hp⟩; rw [hasUniformUpdateProb_iff] at hp; have h0 := hp.2 (initLEDState 1 2) 0 1
  rw [updateProb_pullUpdateActual_eq_zero] at h0; linarith [hp.1]

end UpdateExamples

/-! ### 3. Concrete non-degenerate `M = 2, N = 3` heterogeneous heavy-traffic family -/

section ConcreteWitness

/-- Heterogeneous Bernoulli service rates `(1/6, 1/4, 1/3)` summing to `μ_Σ = 3/4`. -/
noncomputable def concreteServRate (n : Fin 3) : ℝ :=
  if n = 0 then 1 / 6 else if n = 1 then 1 / 4 else 1 / 3

/-- Heterogeneous Bernoulli offered-service `PMF ℕ` on `{0, 1}` with mean `concreteServRate n`. -/
noncomputable def concreteServPMF (n : Fin 3) : PMF ℕ :=
  finsetRealPMF {0, 1} (fun s ↦ if s = 1 then concreteServRate n else 1 - concreteServRate n)
    (fun s _ ↦ by fin_cases n <;> simp [concreteServRate] <;> split_ifs <;> norm_num)
    (by fin_cases n <;> simp [concreteServRate])
private lemma concreteServPMF_mean (n : Fin 3) :
    (∫ s : ℕ, (s : ℝ) ∂(concreteServPMF n).toMeasure) = concreteServRate n := by
  rw [concreteServPMF, (integral_finsetRealPMF _ _ _ _ fun s : ℕ ↦ (s : ℝ)).2,
    Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]; simp
private def concreteArr10 : Fin 2 → ℕ := fun m ↦ if m = 0 then 1 else 0
private def concreteArr01 : Fin 2 → ℕ := fun m ↦ if m = 1 then 1 else 0
private lemma concreteArr_ne : (0 : Fin 2 → ℕ) ≠ concreteArr10 ∧
    (0 : Fin 2 → ℕ) ≠ concreteArr01 ∧ concreteArr10 ≠ concreteArr01 := by decide
private noncomputable def concreteArrWeight (ε : ℝ) (a : Fin 2 → ℕ) : ℝ :=
  if a = 0 then 1 - (3 / 4 - ε)
  else if a = concreteArr10 then (3 / 4 - ε) / 3 else 2 * (3 / 4 - ε) / 3
private lemma sum_arrSupport (f : (Fin 2 → ℕ) → ℝ) :
    (∑ a ∈ ({0, concreteArr10, concreteArr01} : Finset (Fin 2 → ℕ)), f a) =
      f 0 + f concreteArr10 + f concreteArr01 := by
  rcases concreteArr_ne with ⟨h01, h02, h12⟩
  rw [sum_insert (by simp [h01, h02]), sum_insert (by simp [h12]), sum_singleton]; ring

/-- Heterogeneous single-arrival exogenous `PMF (Fin 2 → ℕ)` with arrival rates
`λ₀(ε) = (3/4 - ε)/3` and `λ₁(ε) = 2(3/4 - ε)/3` for `ε ∈ (0, 1/4)`. -/
noncomputable def concreteArrPMF (ε : ℝ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) : PMF (Fin 2 → ℕ) :=
  finsetRealPMF {0, concreteArr10, concreteArr01} (concreteArrWeight ε)
    (fun a _ ↦ by rcases hε with ⟨_, _⟩; dsimp [concreteArrWeight]; split_ifs <;> linarith)
    (by rcases concreteArr_ne with ⟨h01, h02, h12⟩; rw [sum_arrSupport]
        simp [concreteArrWeight, h01.symm, h02.symm, h12.symm]; ring)
private lemma integral_concreteArrPMF {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (f : (Fin 2 → ℕ) → ℝ) : (∫ a, f a ∂(concreteArrPMF ε hε).toMeasure) =
      (1 - (3 / 4 - ε)) * f 0 + (3 / 4 - ε) / 3 * f concreteArr10 +
        (2 * (3 / 4 - ε) / 3) * f concreteArr01 := by
  rcases concreteArr_ne with ⟨h01, h02, h12⟩
  rw [concreteArrPMF, (integral_finsetRealPMF _ _ _ _ f).2, sum_arrSupport]
  simp [concreteArrWeight, h01.symm, h02.symm, h12.symm]
private lemma totalArrival_concreteArr :
    totalArrival concreteArr10 = 1 ∧ totalArrival concreteArr01 = 1 := by
  simp [totalArrival_def, concreteArr10, concreteArr01]

/-- Concrete `LoadBalancingSystem 2 3` at heavy-traffic slack `ε` (clamped outside `(0, 1/4)`). -/
noncomputable def concreteSystem (ε : ℝ) : LoadBalancingSystem 2 3 :=
  let ε' := if ε ∈ Set.Ioo (0 : ℝ) (1 / 4) then ε else 1 / 8
  have hε' : ε' ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
    dsimp [ε']; split_ifs with h
    · exact h
    · constructor <;> norm_num
  { arrLaw := concreteArrPMF ε' hε', servLaw := concreteServPMF, p₀ := 1 / 6, hp₀ := by norm_num
    θ₁ := 1, θ₂ := 1, D₁ := Real.exp 1, D₂ := Real.exp 1, hθ₁ := one_pos, hθ₂ := one_pos
    hZeroArr := finsetRealPMF_pos _ _ (by simp) (by
      simp [concreteArrWeight]; linarith [hε'.1, hε'.2])
    hArrPos := fun m ↦ by
      have hm (a₀ : Fin 2 → ℕ) (ha₀ : 0 < a₀ m) (hle : 1 / 6 ≤ concreteArrWeight ε' a₀)
          (ha : a₀ ∈ ({0, concreteArr10, concreteArr01} : Finset (Fin 2 → ℕ))) :
          1 / 6 ≤ (concreteArrPMF ε' hε').toMeasure.real {a : Fin 2 → ℕ | 0 < a m} := by
        refine hle.trans (le_trans (le_of_eq ?_) (pmf_le_toMeasure_real _ ha₀))
        rw [concreteArrPMF, finsetRealPMF_apply]
        simp [ha, ENNReal.toReal_ofReal (show 0 ≤ concreteArrWeight ε' a₀ by linarith)]
      fin_cases m
      · exact hm concreteArr10 (by decide)
          (by simp [concreteArrWeight, concreteArr_ne.1.symm]; linarith [hε'.2]) (by simp)
      · exact hm concreteArr01 (by decide) (by simp [concreteArrWeight,
          concreteArr_ne.2.1.symm, concreteArr_ne.2.2.symm]; linarith [hε'.2]) (by simp)
    hLightArr := ⟨(integral_finsetRealPMF _ _ _ _ _).1, by
      rw [integral_concreteArrPMF, totalArrival_zero, totalArrival_concreteArr.1,
        totalArrival_concreteArr.2]; simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one,
        Real.exp_zero]; nlinarith [Real.one_le_exp zero_le_one,
          show 0 ≤ 1 - (3 / 4 - ε') by linarith [hε'.1, hε'.2]]⟩
    hLightServ := fun n ↦ ⟨(integral_finsetRealPMF _ _ _ _ _).1, by
      rw [concreteServPMF, (integral_finsetRealPMF _ _ _ _ _).2,
        Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
      have : 0 ≤ 1 - concreteServRate n := by fin_cases n <;> simp [concreteServRate] <;> norm_num
      simp; nlinarith [Real.one_le_exp zero_le_one]⟩
    hServMeanPos := fun n ↦ by rw [concreteServPMF_mean]; fin_cases n <;> simp [concreteServRate] }
private lemma concreteSystem_arrLaw {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (concreteSystem ε).arrLaw = concreteArrPMF ε hε := by
  dsimp [concreteSystem]; split_ifs with h
  · rfl
  · exact absurd hε h
private lemma concreteSystem_serviceMean (ε : ℝ) (n : Fin 3) :
    (concreteSystem ε).serviceMean n = concreteServRate n :=
  (LoadBalancingSystem.serviceMean_def _ _).symm ▸ concreteServPMF_mean n
private lemma concreteSystem_totalArrivalVar {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (concreteSystem ε).totalArrivalVar = (3 / 4 - ε) - (3 / 4 - ε) ^ 2 := by
  rw [LoadBalancingSystem.totalArrivalVar_def, variance_eq_sub
      (concreteSystem ε).memLp_totalArrival_two, concreteSystem_arrLaw hε, integral_concreteArrPMF,
    integral_concreteArrPMF]; simp [totalArrival_concreteArr.1, totalArrival_concreteArr.2]; ring

/-- Concrete non-degenerate `M = 2, N = 3` heterogeneous heavy-traffic family on `ε ∈ (0, 1/4)`
with Bernoulli service rates `(1/6, 1/4, 1/3)` (`μ_Σ = 3/4`) and unequal single-arrival rates. -/
noncomputable def concreteHeavyTrafficFamily : HeavyTrafficFamily 2 3 :=
  { ε₀ := 1 / 4, hε₀ := by norm_num, servLaw := concreteServPMF, sys := concreteSystem
    hServ := fun _ _ ↦ rfl
    hSlack := fun ε hε ↦ by
      rw [LoadBalancingSystem.slack_def, LoadBalancingSystem.totalServiceMean_def,
        Fin.sum_univ_three, LoadBalancingSystem.totalArrivalMean_def, concreteSystem_arrLaw hε,
        integral_concreteArrPMF]; simp only [concreteSystem_serviceMean, concreteServRate,
        totalArrival_zero, totalArrival_concreteArr.1, totalArrival_concreteArr.2, Nat.cast_zero,
        Nat.cast_one]; norm_num; ring
    θ₁ := 1, θ₂ := 1, D₁ := Real.exp 1, D₂ := Real.exp 1
    hUniformLight := fun _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, σSq := 3 / 16
    hVarTendsto := by
      rw [tendsto_congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4))
        fun _ hε ↦ concreteSystem_totalArrivalVar hε)]
      convert (((by fun_prop : Continuous fun ε : ℝ ↦ (3 / 4 - ε) - (3 / 4 - ε) ^ 2).continuousAt
        (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)); norm_num }
lemma concreteHeavyTrafficFamily_servLaw :
    concreteHeavyTrafficFamily.servLaw = concreteServPMF := by rfl
lemma concreteHeavyTrafficFamily_ε₀ : concreteHeavyTrafficFamily.ε₀ = 1 / 4 := by rfl
lemma concreteHeavyTrafficFamily_sys : concreteHeavyTrafficFamily.sys = concreteSystem := by rfl
theorem concreteHeavyTrafficFamily_arrivalMean_ne {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    (concreteHeavyTrafficFamily.sys ε).arrivalMean 0 ≠
      (concreteHeavyTrafficFamily.sys ε).arrivalMean 1 := by
  rw [LoadBalancingSystem.arrivalMean_def, LoadBalancingSystem.arrivalMean_def,
    concreteHeavyTrafficFamily_sys, concreteSystem_arrLaw hε, integral_concreteArrPMF,
    integral_concreteArrPMF]; simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, zero_add,
      concreteArr10, concreteArr01, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, Nat.cast_one]; linarith [hε.2]
theorem concreteHeavyTrafficFamily_serviceMean_lt (ε : ℝ) :
    (concreteHeavyTrafficFamily.sys ε).serviceMean 0 <
        (concreteHeavyTrafficFamily.sys ε).serviceMean 1 ∧
      (concreteHeavyTrafficFamily.sys ε).serviceMean 1 <
        (concreteHeavyTrafficFamily.sys ε).serviceMean 2 := by
  simp_rw [concreteHeavyTrafficFamily_sys, concreteSystem_serviceMean, concreteServRate]; norm_num
theorem concreteHeavyTrafficFamily_pushUpdate (dispatch : DispatchStrategy 2 3) (d : ℕ)
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) (pHat : ℝ) (hp0 : 0 < pHat) (hp1 : pHat ≤ 1)
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasUniformUpdateProb (concreteHeavyTrafficFamily.sys ε)
        ⟨dispatch, pushUpdateStrategy 2 3 d hd1 hd3 pHat hp0 hp1⟩
        ((1 / 6) * pHat * (d : ℝ) / 3) ∧
      HasZeroQueueUpdateStep (concreteHeavyTrafficFamily.sys ε)
        ⟨dispatch, pushUpdateStrategy 2 3 d hd1 hd3 pHat hp0 hp1⟩ := by
  have hp₀ : (concreteHeavyTrafficFamily.sys ε).p₀ = 1 / 6 := rfl
  refine ⟨?_, hasZeroQueueUpdateStep_pushUpdate _ dispatch d hd1 hd3 pHat hp0 hp1 fun m ↦ ?_⟩
  · rw [← hp₀, show (3 : ℝ) = ↑(3 : ℕ) from by norm_num]
    exact hasUniformUpdateProb_pushUpdate _ dispatch d hd1 hd3 pHat hp0 hp1
  have harr : (concreteHeavyTrafficFamily.sys ε).arrLaw = concreteArrPMF ε hε :=
    concreteHeavyTrafficFamily_sys ▸ concreteSystem_arrLaw hε
  have hs (n : Fin 3) : 0 < concreteServPMF n 1 :=
    finsetRealPMF_pos _ _ (by simp) (by fin_cases n <;> simp [concreteServRate])
  fin_cases m
  · exact ⟨concreteArr10, harr ▸ finsetRealPMF_pos _ _ (by simp) (by
      simp [concreteArrWeight, concreteArr_ne.1.symm]; linarith [hε.2]), by decide,
      fun n ↦ ⟨1, le_of_eq totalArrival_concreteArr.1, hs n⟩⟩
  · exact ⟨concreteArr01, harr ▸ finsetRealPMF_pos _ _ (by simp) (by
      simp [concreteArrWeight, concreteArr_ne.2.1.symm, concreteArr_ne.2.2.symm]; linarith [hε.2]),
      by decide, fun n ↦ ⟨1, le_of_eq totalArrival_concreteArr.2, hs n⟩⟩
theorem concreteHeavyTrafficFamily_pullUpdate (dispatch : DispatchStrategy 2 3) (pHat : ℝ)
    (hp0 : 0 < pHat) (hp1 : pHat ≤ 1) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    HasUniformUpdateProb (concreteHeavyTrafficFamily.sys ε)
        ⟨dispatch, pullUpdateStrategy 2 3 pHat hp0 hp1⟩
        (pullUpdateLowerBound 2 concreteHeavyTrafficFamily.servLaw pHat) ∧
      HasZeroQueueUpdateStep (concreteHeavyTrafficFamily.sys ε)
        ⟨dispatch, pullUpdateStrategy 2 3 pHat hp0 hp1⟩ :=
  ⟨concreteHeavyTrafficFamily.hServ ε hε ▸ hasUniformUpdateProb_pullUpdate _ dispatch pHat hp0 hp1,
    hasZeroQueueUpdateStep_pullUpdate _ dispatch pHat hp0 hp1⟩

end ConcreteWitness

end Papers.arxiv_2002_08908
