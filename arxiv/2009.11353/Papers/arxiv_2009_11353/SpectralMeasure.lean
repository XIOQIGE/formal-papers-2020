module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Andrei Bobu,
   Maximilien Dreveton, "Higher-Order Spectral Clustering for Geometric Graphs",
   arXiv:2009.11353 (accepted author version, Journal of Fourier Analysis and Applications 27:22,
   2021), https://arxiv.org/abs/2009.11353, DOI:
   https://doi.org/10.1007/s00041-021-09825-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2009_11353.MomentMethod
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.McDiarmid.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

import all Papers.arxiv_2009_11353.Defs
import TauCeti.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Limiting Spectral Measure Convergence for the Soft Geometric Block Model

Formalizes Section 3.1 (`thm:eigenspectrum_adjacency_matrix`) of `arXiv:2009.11353`:

* Closed walk decomposition and expected trace moment convergence `E[Tr(A^m) / (2k)^m] → μ(P_m)`
  for `m ≥ 4`.
* Sequential McDiarmid concentration for `Tr(A^m) / (2k)^m` and Borel--Cantelli almost-sure
  convergence on the infinite product SGBM probability space `sgbmSeqMeasure`.
* Theorem 1 (`thm_eigenspectrum_adjacency_matrix`): almost-sure convergence of the empirical
  spectral measure `μ_{2k}` to the limiting Fourier spectral measure `μ` on every Borel continuity
  set bounded away from `0`.

## Main declarations

* `Papers.arxiv_2009_11353.tendsto_expected_trace_pow`: convergence of the expected normalized
  `m`-th trace moment `E[Tr(A^m) / (2k)^m]` to `∫ t, t^m dμ(t)` for `m ≥ 4`.
* `Papers.arxiv_2009_11353.sgbm_trace_pow_concentration`: exponential tail concentration of
  `Tr(A^m) / (2k)^m` around its expectation via sequential bounded differences.
* `Papers.arxiv_2009_11353.sgbmSeqMeasure`: infinite product probability measure of independent
  SGBM realizations across `k ∈ ℕ`.
* `Papers.arxiv_2009_11353.ae_tendsto_empiricalSpectralMeasure_pow`: almost-sure convergence of
  all empirical spectral moments of order `m ≥ 4`.
* `Papers.arxiv_2009_11353.thm_eigenspectrum_adjacency_matrix`: Theorem 1 establishing
  almost-sure convergence `μ_{2k}(B) → μ(B)` on Borel continuity sets bounded away from `0`.

## Source correspondence

* Section 3.1 (`thm:eigenspectrum_adjacency_matrix`,
  `hosc_main_text_modified_after_reviews.tex:145-315`): `tendsto_expected_trace_pow`,
  `sgbm_trace_pow_concentration`, `sgbmSeqMeasure`, `ae_tendsto_empiricalSpectralMeasure_pow`,
  `thm_eigenspectrum_adjacency_matrix`.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2009_11353

open scoped Papers.arxiv_2009_11353

private theorem sgbmMeasure_def_priv (d k : ℕ) :
    sgbmMeasure d k =
      (balancedLabelingMeasure k).prod
        ((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
          (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand))) := by
  rfl

private theorem balancedLabelingMeasure_def_priv (k : ℕ) :
    balancedLabelingMeasure k = (Fintype.card (BalancedLabeling k) : ℝ≥0∞)⁻¹ • Measure.count := by
  rfl

private theorem sgbmAdjMatrix_apply_priv {d k : ℕ} (FIn FOut : Torus d → ℝ)
    (ω : SGBMSpace d k) (i j : Fin (2 * k)) :
    sgbmAdjMatrix FIn FOut ω i j =
      if hij : i < j then
        if (ω.2.2 ⟨(i, j), hij⟩ : ℝ) ≤
            sgbmKernel FIn FOut (ω.2.1 i - ω.2.1 j) (ω.1.1 i) (ω.1.1 j)
        then 1 else 0
      else if hji : j < i then
        if (ω.2.2 ⟨(j, i), hji⟩ : ℝ) ≤
            sgbmKernel FIn FOut (ω.2.1 j - ω.2.1 i) (ω.1.1 j) (ω.1.1 i)
        then 1 else 0
      else 0 := by
  rfl

/-! ### Walk Counting and Expected Trace Moment Convergence -/

private abbrev modSucc {m : ℕ} (hm : 1 ≤ m) (j : Fin m) : Fin m :=
  ⟨(j.1 + 1) % m, Nat.mod_lt _ hm⟩

private lemma modSucc_ne {m : ℕ} (hm : 2 ≤ m) (j : Fin m) : j ≠ modSucc (by omega) j := by
  intro h
  have hval : j.1 = (j.1 + 1) % m := congrArg Fin.val h
  rcases (show j.1 + 1 < m ∨ j.1 + 1 = m by omega) with h1 | h2
  · rw [Nat.mod_eq_of_lt h1] at hval; omega
  · rw [h2, Nat.mod_self] at hval; omega

private lemma modSucc_symm_false {m : ℕ} (hm : 3 ≤ m) {j₁ j₂ : Fin m}
    (h1 : j₁ = modSucc (by omega) j₂) (h2 : modSucc (by omega) j₁ = j₂) : False := by
  have hva : j₁.1 = (j₂.1 + 1) % m := congrArg Fin.val h1
  have hvb : (j₁.1 + 1) % m = j₂.1 := congrArg Fin.val h2
  rcases (show j₂.1 + 1 < m ∨ j₂.1 + 1 = m by omega) with c1 | c2
  · rw [Nat.mod_eq_of_lt c1] at hva
    rcases (show j₁.1 + 1 < m ∨ j₁.1 + 1 = m by omega) with d1 | d2
    · rw [Nat.mod_eq_of_lt d1] at hvb; omega
    · rw [d2, Nat.mod_self] at hvb; omega
  · rw [c2, Nat.mod_self] at hva
    rw [hva, Nat.mod_eq_of_lt (by omega : 0 + 1 < m)] at hvb; omega

private def walkUpperPair {n m : ℕ} (hm : 2 ≤ m) (α : Fin m → Fin n)
    (hα : Function.Injective α) (j : Fin m) : UpperPair n :=
  let j' := modSucc (by omega) j
  if h : α j < α j' then ⟨(α j, α j'), h⟩
  else ⟨(α j', α j), lt_of_le_of_ne (not_lt.mp h) (Ne.symm (hα.ne (modSucc_ne hm j)))⟩

private lemma walkUpperPair_injective {n m : ℕ} (hm : 3 ≤ m) (α : Fin m → Fin n)
    (hα : Function.Injective α) :
    Function.Injective (walkUpperPair (by omega) α hα) := by
  intro j₁ j₂ heq
  have hpair := congrArg Subtype.val heq
  dsimp only [walkUpperPair] at hpair
  split_ifs at hpair with h1 h2 h2
  · exact hα (Prod.mk.inj hpair).1
  · exact False.elim (modSucc_symm_false hm (hα (Prod.mk.inj hpair).1) (hα (Prod.mk.inj hpair).2))
  · exact False.elim (modSucc_symm_false hm (hα (Prod.mk.inj hpair).2) (hα (Prod.mk.inj hpair).1))
  · exact hα (Prod.mk.inj hpair).2

private lemma integral_unitInterval_indicator_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ u : UnitRand, (if (u : ℝ) ≤ p then (1 : ℝ) else 0) ∂volume = p := by
  have hset : {u : UnitRand | (u : ℝ) ≤ p} = Subtype.val ⁻¹' Icc (0 : ℝ) p := by
    ext u; exact ⟨fun h ↦ ⟨u.2.1, h⟩, fun h ↦ h.2⟩
  have hm' : MeasurableSet ((Subtype.val : UnitRand → ℝ) ⁻¹' Icc (0 : ℝ) p) :=
    measurable_subtype_coe measurableSet_Icc
  have hind : (fun u : UnitRand ↦ if (u : ℝ) ≤ p then (1 : ℝ) else 0) =
      ({u : UnitRand | (u : ℝ) ≤ p}).indicator 1 := funext fun u ↦ by simp [Set.indicator]
  rw [hind, integral_indicator_one (hset ▸ hm'), Measure.real, hset, unitInterval.volume_def,
    Measure.comap_apply Subtype.val Subtype.val_injective
      (fun s hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs)
      volume hm']
  have hinter : (Subtype.val : UnitRand → ℝ) '' ((Subtype.val : UnitRand → ℝ) ⁻¹' Icc (0 : ℝ) p) =
      Icc (0 : ℝ) p := by
    ext x; exact ⟨by rintro ⟨u, hu, rfl⟩; exact hu, fun hx ↦ ⟨⟨x, hx.1, hx.2.trans hp1⟩, hx, rfl⟩⟩
  rw [hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hp0]

private lemma sgbmAdjMatrix_walk_step_eq {d k m : ℕ} (hm : 2 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) (X : Fin (2 * k) → Torus d) (U : UpperPair (2 * k) → UnitRand)
    (α : Fin m → Fin (2 * k)) (hα : Function.Injective α) (j : Fin m) :
    sgbmAdjMatrix FIn FOut (σ, X, U) (α j) (α (modSucc (by omega) j)) =
      if (U (walkUpperPair hm α hα j) : ℝ) ≤
        sgbmKernel FIn FOut (X (α j) - X (α (modSucc (by omega) j)))
          (σ.1 (α j)) (σ.1 (α (modSucc (by omega) j)))
      then 1 else 0 := by
  set j' := modSucc (by omega) j
  have hne : α j ≠ α j' := hα.ne (modSucc_ne hm j)
  by_cases hlt : α j < α j'
  · have hw : walkUpperPair hm α hα j = ⟨(α j, α j'), hlt⟩ := by
      simp only [walkUpperPair, j', hlt, ↓reduceDIte]
    rw [hw]; simp only [sgbmAdjMatrix_apply_priv, hlt, ↓reduceDIte]
  · have hgt : α j' < α j := lt_of_le_of_ne (not_lt.mp hlt) hne.symm
    have hw : walkUpperPair hm α hα j = ⟨(α j', α j), hgt⟩ := by
      simp only [walkUpperPair, j', hlt, ↓reduceDIte]
    have hker : sgbmKernel FIn FOut (X (α j') - X (α j)) (σ.1 (α j')) (σ.1 (α j)) =
        sgbmKernel FIn FOut (X (α j) - X (α j')) (σ.1 (α j)) (σ.1 (α j')) := by
      have hneg : X (α j') - X (α j) = -(X (α j) - X (α j')) := by abel
      by_cases hs : σ.1 (α j) = σ.1 (α j')
      · rw [hs, sgbmKernel_self, sgbmKernel_self, hneg, hIn.even]
      · rw [sgbmKernel_of_ne _ _ _ (Ne.symm hs), sgbmKernel_of_ne _ _ _ hs, hneg, hOut.even]
    rw [hw]; simp only [sgbmAdjMatrix_apply_priv, hlt, hgt, ↓reduceDIte, hker]

private lemma integral_walkProd_U {d k m : ℕ} (hm : 3 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) (X : Fin (2 * k) → Torus d)
    (α : Fin m → Fin (2 * k)) (hα : Function.Injective α) :
    (∫ U : UpperPair (2 * k) → UnitRand,
        ∏ j : Fin m, sgbmAdjMatrix FIn FOut (σ, X, U) (α j) (α (modSucc (by omega) j))
        ∂(Measure.pi fun _ ↦ volume)) =
      ∏ j : Fin m, sgbmKernel FIn FOut (X (α j) - X (α (modSucc (by omega) j)))
        (σ.1 (α j)) (σ.1 (α (modSucc (by omega) j))) := by
  let e : Fin m ↪ UpperPair (2 * k) :=
    ⟨walkUpperPair (by omega) α hα, walkUpperPair_injective hm α hα⟩
  have hmp := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)) e
  let fJ : Fin m → UnitRand → ℝ := fun j u ↦
    if (u : ℝ) ≤ sgbmKernel FIn FOut (X (α j) - X (α (modSucc (by omega) j)))
      (σ.1 (α j)) (σ.1 (α (modSucc (by omega) j))) then 1 else 0
  let g : (Fin m → UnitRand) → ℝ := fun u ↦ ∏ j : Fin m, fJ j (u j)
  have hg_meas : Measurable g := Finset.measurable_prod Finset.univ fun j _ ↦
    Measurable.ite (measurableSet_le (measurable_pi_apply j).subtype_val measurable_const)
      measurable_const measurable_const
  have hcomp : (fun U : UpperPair (2 * k) → UnitRand ↦
      ∏ j : Fin m, sgbmAdjMatrix FIn FOut (σ, X, U) (α j) (α (modSucc (by omega) j))) =
      fun U ↦ g ((fun U i ↦ U (e i)) U) :=
    funext fun U ↦ Finset.prod_congr rfl fun j _ ↦
      sgbmAdjMatrix_walk_step_eq (by omega) hIn hOut σ X U α hα j
  rw [hcomp, ← integral_map (Measurable.of_eval fun i ↦ measurable_pi_apply (e i)).aemeasurable
    hg_meas.aestronglyMeasurable, hmp.map_eq, ← MeasureTheory.volume_pi]
  dsimp only [g]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod fJ]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hmem : sgbmKernel FIn FOut (X (α j) - X (α (modSucc (by omega) j)))
      (σ.1 (α j)) (σ.1 (α (modSucc (by omega) j))) ∈ Icc (0 : ℝ) 1 := by
    by_cases hs : σ.1 (α j) = σ.1 (α (modSucc (by omega) j))
    · rw [hs, sgbmKernel_self]; exact hIn.mem_Icc _
    · rw [sgbmKernel_of_ne _ _ _ hs]; exact hOut.mem_Icc _
  exact integral_unitInterval_indicator_le hmem.1 hmem.2

/-- Measurability of each entry `ω ↦ sgbmAdjMatrix FIn FOut ω a b` on `SGBMSpace d k`. -/
theorem measurable_sgbmAdjMatrix_entry {d k : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : Measurable FIn) (hOut : Measurable FOut)
    (a b : Fin (2 * k)) :
    Measurable (fun ω : SGBMSpace d k ↦ sgbmAdjMatrix FIn FOut ω a b) := by
  classical
  have hm_pair : ∀ (u v : Fin (2 * k)) (huv : u < v),
      Measurable (fun ω : SGBMSpace d k ↦
        if (ω.2.2 ⟨(u, v), huv⟩ : ℝ) ≤ sgbmKernel FIn FOut (ω.2.1 u - ω.2.1 v) (ω.1.1 u) (ω.1.1 v)
        then (1 : ℝ) else 0) := fun u v huv ↦ by
    have hm1 : Measurable (fun ω : SGBMSpace d k ↦ (ω.2.2 ⟨(u, v), huv⟩ : ℝ)) :=
      measurable_subtype_coe.comp
        ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
    have hm_diff : Measurable (fun ω : SGBMSpace d k ↦ ω.2.1 u - ω.2.1 v) :=
      ((measurable_pi_apply u).comp (measurable_fst.comp measurable_snd)).sub
        ((measurable_pi_apply v).comp (measurable_fst.comp measurable_snd))
    have hm_eq : MeasurableSet {ω : SGBMSpace d k | ω.1.1 u = ω.1.1 v} := by
      have h1 : Measurable (fun ω : SGBMSpace d k ↦ ω.1.1 u) :=
        (measurable_pi_apply u).comp (measurable_subtype_coe.comp measurable_fst)
      have h2 : Measurable (fun ω : SGBMSpace d k ↦ ω.1.1 v) :=
        (measurable_pi_apply v).comp (measurable_subtype_coe.comp measurable_fst)
      exact (h1.prodMk h2) measurableSet_diagonal
    have hker_eq : (fun ω : SGBMSpace d k ↦
        sgbmKernel FIn FOut (ω.2.1 u - ω.2.1 v) (ω.1.1 u) (ω.1.1 v)) =
        fun ω ↦ if ω.1.1 u = ω.1.1 v then FIn (ω.2.1 u - ω.2.1 v) else FOut (ω.2.1 u - ω.2.1 v) :=
      funext fun ω ↦ by
        by_cases h : ω.1.1 u = ω.1.1 v
        · rw [h, sgbmKernel_self, ite_eq_left rfl]
        · rw [sgbmKernel_of_ne _ _ _ h, ite_eq_right h]
    have hm2 : Measurable (fun ω : SGBMSpace d k ↦
        sgbmKernel FIn FOut (ω.2.1 u - ω.2.1 v) (ω.1.1 u) (ω.1.1 v)) := by
      rw [hker_eq]
      exact Measurable.ite hm_eq (hIn.comp hm_diff) (hOut.comp hm_diff)
    exact Measurable.ite ((hm1.prodMk hm2)
      (isClosed_le continuous_fst continuous_snd).measurableSet) measurable_const measurable_const
  simp_rw [sgbmAdjMatrix_apply_priv]
  split_ifs with h1 h2
  · exact hm_pair a b h1
  · exact hm_pair b a h2
  · exact measurable_const

private lemma abs_walkProd_le_one {d k m : ℕ} (hm : 1 ≤ m)
    (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k) (α : Fin m → Fin (2 * k)) :
    |∏ j : Fin m, sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc hm j))| ≤ 1 := by
  rw [Finset.abs_prod]
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.prod_insert hj]
      have hle1 : |sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc hm j))| ≤ 1 := by
        rcases sgbmAdjMatrix_mem_zero_one FIn FOut ω (α j) (α (modSucc hm j)) with h | h <;>
          simp [h]
      have h0j : 0 ≤ |sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc hm j))| := abs_nonneg _
      have h0s : 0 ≤ ∏ i ∈ s, |sgbmAdjMatrix FIn FOut ω (α i) (α (modSucc hm i))| :=
        Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith

private def walkSameSteps {n m : ℕ} (hm : 1 ≤ m) (σ : Fin n → Fin 2) (α : Fin m → Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ σ (α j) = σ (α (modSucc hm j))).card

private lemma integral_walkProd_XU {d k m : ℕ} (hm : 3 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) (α : Fin m → Fin (2 * k)) (hα : Function.Injective α) :
    (∫ p : (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand),
        ∏ j : Fin m, sgbmAdjMatrix FIn FOut (σ, p.1, p.2) (α j) (α (modSucc (by omega) j))
        ∂((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
          (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)))) =
      mixedIterConvZero FIn FOut m (walkSameSteps (by omega) σ.1 α) := by
  have hint_prod : Integrable
      (fun p : (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand) ↦
        ∏ j : Fin m, sgbmAdjMatrix FIn FOut (σ, p.1, p.2) (α j) (α (modSucc (by omega) j)))
      ((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
        (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand))) :=
    Integrable.of_bound ((Finset.measurable_prod Finset.univ fun j _ ↦
      (measurable_sgbmAdjMatrix_entry hIn.measurable hOut.measurable
        (α j) (α (modSucc (by omega) j))).comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_walkProd_le_one (by omega) FIn FOut (σ, p.1, p.2) α)
  rw [integral_prod _ hint_prod]
  simp_rw [integral_walkProd_U hm hIn hOut σ _ α hα]
  let eX : Fin m ↪ Fin (2 * k) := ⟨α, hα⟩
  have hmpX := TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))) eX
  let Fs : Fin m → Torus d → ℝ := fun j ↦
    if j ∈ Finset.univ.filter (fun j : Fin m ↦ σ.1 (α j) = σ.1 (α (modSucc (by omega) j)))
    then FIn else FOut
  have hFs_m : ∀ j : Fin m, Measurable (Fs j) := fun j ↦ by
    dsimp only [Fs]; split_ifs; exacts [hIn.measurable, hOut.measurable]
  let gX : (Fin m → Torus d) → ℝ := fun z ↦ ∏ j : Fin m, Fs j (z j - z (modSucc (by omega) j))
  have hgX_m : Measurable gX := Finset.measurable_prod Finset.univ fun j _ ↦
    (hFs_m j).comp ((measurable_pi_apply j).sub (measurable_pi_apply _))
  have hcompX : (fun X : Fin (2 * k) → Torus d ↦
      ∏ j : Fin m, sgbmKernel FIn FOut (X (α j) - X (α (modSucc (by omega) j)))
        (σ.1 (α j)) (σ.1 (α (modSucc (by omega) j)))) =
      fun X ↦ gX ((fun X i ↦ X (eX i)) X) := by
    funext X; refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [gX, eX, Fs]
    by_cases hs : σ.1 (α j) = σ.1 (α (modSucc (by omega) j))
    · rw [hs]; simp [hs]
    · simp [hs]
  rw [hcompX, ← integral_map (Measurable.of_eval fun i ↦ measurable_pi_apply (eX i)).aemeasurable
    hgX_m.aestronglyMeasurable, hmpX.map_eq, ← MeasureTheory.volume_pi]
  have hFs_b : ∀ j : Fin m, ∃ C : ℝ, ∀ x, |Fs j x| ≤ C := fun j ↦ by
    dsimp only [Fs]; split_ifs; exacts [⟨1, hIn.abs_le_one⟩, ⟨1, hOut.abs_le_one⟩]
  rw [← torusListConv_zero_eq_integral (by omega) hFs_m hFs_b]
  exact torusListConv_ite_zero (by omega) hIn hOut _

private lemma card_non_injective_walks_le (m n : ℕ) :
    (Finset.univ.filter fun α : Fin m → Fin n ↦ ¬ Function.Injective α).card ≤
      m ^ 2 * n ^ (m - 1) := by
  classical
  let badPair : (Fin m × Fin m) → Finset (Fin m → Fin n) := fun p ↦
    Finset.univ.filter fun α : Fin m → Fin n ↦ α p.1 = α p.2
  have hsub : (Finset.univ.filter fun α : Fin m → Fin n ↦ ¬ Function.Injective α) ⊆
      (Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 ≠ p.2).biUnion badPair := by
    intro α hα; rw [Finset.mem_filter] at hα; unfold Function.Injective at hα; push Not at hα
    obtain ⟨a, b, hab, hne⟩ := hα.2
    exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  have hpair_card : ∀ p ∈ Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1 ≠ p.2),
      (badPair p).card ≤ n ^ (m - 1) := fun ⟨a, b⟩ hp ↦ by
    rw [Finset.mem_filter] at hp
    let emb : ({j : Fin m // j ≠ b} → Fin n) ↪ (Fin m → Fin n) :=
      { toFun := fun γ j ↦ if h : j = b then γ ⟨a, hp.2⟩ else γ ⟨j, h⟩
        inj' := fun _ _ h ↦ funext fun ⟨j, hj⟩ ↦ by
          have h' := congrFun h j; simp only [hj, ↓reduceDIte] at h'; exact h' }
    have hmap : badPair (a, b) ⊆ Finset.univ.map emb := by
      intro α hα; rw [Finset.mem_filter] at hα
      refine Finset.mem_map.mpr ⟨fun r ↦ α r.1, Finset.mem_univ _, funext fun j ↦ ?_⟩
      by_cases hj : j = b
      · subst hj; simp [emb, hα.2]
      · simp [emb, hj]
    refine (Finset.card_le_card hmap).trans ?_
    rw [Finset.card_map, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_subtype_compl]; simp
  refine (Finset.sum_le_sum hpair_card).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans (by simp [sq]))

private lemma card_injective_walks_with_profile {k m : ℕ} (σ : BalancedLabeling k)
    (c : Fin m → Fin 2) :
    (Finset.univ.filter fun α : Fin m → Fin (2 * k) ↦
      Function.Injective α ∧ ∀ j : Fin m, σ.1 (α j) = c j).card =
      k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 0).card *
        k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 1).card := by
  classical
  have hc1 : ∀ j : Fin m, c j ≠ 0 → c j = 1 := fun j hj ↦
    match h : c j with | 0 => absurd h hj | 1 => rfl
  have hV₀ : Fintype.card {v : Fin (2 * k) // σ.1 v = 0} = k := by
    rw [Fintype.card_subtype]; exact σ.2.1.trans (by omega)
  have hV₁ : Fintype.card {v : Fin (2 * k) // σ.1 v = 1} = k := by
    rw [Fintype.card_subtype]; exact σ.2.2.trans (by omega)
  let equivW : {α : Fin m → Fin (2 * k) // Function.Injective α ∧ ∀ j, σ.1 (α j) = c j} ≃
      ({j : Fin m // c j = 0} ↪ {v : Fin (2 * k) // σ.1 v = 0}) ×
      ({j : Fin m // c j = 1} ↪ {v : Fin (2 * k) // σ.1 v = 1}) :=
    { toFun := fun α ↦
        (⟨fun j ↦ ⟨α.1 j.1, (α.2.2 j.1).trans j.2⟩,
            fun _ _ h ↦ Subtype.ext (α.2.1 (congrArg Subtype.val h))⟩,
         ⟨fun j ↦ ⟨α.1 j.1, (α.2.2 j.1).trans j.2⟩,
            fun _ _ h ↦ Subtype.ext (α.2.1 (congrArg Subtype.val h))⟩)
      invFun := fun ⟨f₀, f₁⟩ ↦
        ⟨fun j ↦ if hj : c j = 0 then (f₀ ⟨j, hj⟩).1 else (f₁ ⟨j, hc1 j hj⟩).1,
         ⟨fun j₁ j₂ h ↦ by
            by_cases h1 : c j₁ = 0 <;> by_cases h2 : c j₂ = 0 <;>
              simp only [h1, h2, ↓reduceDIte] at h
            · exact congrArg Subtype.val (f₀.injective (Subtype.ext h))
            · have h0 := (f₀ ⟨j₁, h1⟩).2; rw [h, (f₁ ⟨j₂, hc1 j₂ h2⟩).2] at h0; cases h0
            · have h0 := (f₀ ⟨j₂, h2⟩).2; rw [← h, (f₁ ⟨j₁, hc1 j₁ h1⟩).2] at h0; cases h0
            · exact congrArg Subtype.val (f₁.injective (Subtype.ext h)),
          fun j ↦ by
            by_cases hj : c j = 0
            · simp only [hj, ↓reduceDIte]; exact (f₀ ⟨j, hj⟩).2
            · simp only [hj, ↓reduceDIte]; rw [(f₁ ⟨j, hc1 j hj⟩).2, hc1 j hj]⟩⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : c j = 0 <;> simp only [hj, ↓reduceDIte] <;> rfl)
      right_inv := fun _ ↦ by
        ext ⟨j, hj⟩
        · simp [hj]
        · have hj0 : c j ≠ 0 := by rw [hj]; decide
          simp [hj0] }
  rw [← Fintype.card_subtype, Fintype.card_congr equivW, Fintype.card_prod,
    Fintype.card_embedding_eq, Fintype.card_embedding_eq, hV₀, hV₁,
    Fintype.card_subtype, Fintype.card_subtype]

private def profileSameSteps {m : ℕ} (hm : 1 ≤ m) (c : Fin m → Fin 2) : ℕ :=
  (Finset.univ.filter fun j : Fin m ↦ c j = c (modSucc hm j)).card

private def openWalkPoly : ℕ → Fin 2 → Fin 2 → Polynomial ℝ
  | 0, a, b => if a = b then 1 else 0
  | r + 1, a, b => Polynomial.X * openWalkPoly r a b + openWalkPoly r a (1 - b)

private lemma two_mul_openWalkPoly : ∀ (r : ℕ) (a b : Fin 2),
    (2 : Polynomial ℝ) * openWalkPoly r a b =
      (Polynomial.X + 1) ^ r + (if a = b then 1 else -1) * (Polynomial.X - 1) ^ r
  | 0, a, b => by fin_cases a <;> fin_cases b <;> simp [openWalkPoly] <;> ring
  | r + 1, a, b => by
      have ih1 := two_mul_openWalkPoly r a b
      have ih2 := two_mul_openWalkPoly r a (1 - b)
      simp only [openWalkPoly]
      calc (2 : Polynomial ℝ) * (Polynomial.X * openWalkPoly r a b + openWalkPoly r a (1 - b))
          = Polynomial.X * ((2 : Polynomial ℝ) * openWalkPoly r a b) +
              (2 : Polynomial ℝ) * openWalkPoly r a (1 - b) := by ring
        _ = Polynomial.X * ((Polynomial.X + 1) ^ r +
              (if a = b then 1 else -1) * (Polynomial.X - 1) ^ r) +
              ((Polynomial.X + 1) ^ r +
              (if a = 1 - b then 1 else -1) * (Polynomial.X - 1) ^ r) := by rw [ih1, ih2]
        _ = (Polynomial.X + 1) ^ (r + 1) +
              (if a = b then 1 else -1) * (Polynomial.X - 1) ^ (r + 1) := by
            fin_cases a <;> fin_cases b <;> simp [pow_succ'] <;> ring

private lemma card_filter_fin_succ {r : ℕ} (p : Fin (r + 1) → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card =
      (Finset.univ.filter fun j : Fin r ↦ p j.castSucc).card +
        if p (Fin.last r) then 1 else 0 := by
  have hset : Finset.univ.filter p =
      (Finset.univ.filter fun j : Fin r ↦ p j.castSucc).map
        ⟨Fin.castSucc, Fin.castSucc_injective r⟩ ∪
        if p (Fin.last r) then {Fin.last r} else ∅ := by
    ext j; refine Fin.lastCases ?_ (fun i ↦ ?_) j <;>
      by_cases hlast : p (Fin.last r) <;> simp [hlast, Fin.castSucc_ne_last]
  have hdisj : Disjoint
      ((Finset.univ.filter fun j : Fin r ↦ p j.castSucc).map
        ⟨Fin.castSucc, Fin.castSucc_injective r⟩)
      (if p (Fin.last r) then {Fin.last r} else ∅) := by
    by_cases hlast : p (Fin.last r) <;> simp [hlast, Fin.castSucc_ne_last]
  rw [hset, Finset.card_union_of_disjoint hdisj, Finset.card_map]
  by_cases hlast : p (Fin.last r) <;> simp [hlast]

private def snocFin2 {r : ℕ} (b : Fin 2) : (Fin (r + 1) → Fin 2) ↪ (Fin (r + 2) → Fin 2) :=
  ⟨fun c ↦ Fin.snoc c b, fun _ _ h ↦ funext fun i ↦ by simpa using congrFun h i.castSucc⟩

@[simp]
private lemma snocFin2_eq {r : ℕ} (b : Fin 2) (c : Fin (r + 1) → Fin 2) :
    snocFin2 b c = Fin.snoc c b := rfl

private lemma snoc_step_card {r : ℕ} (b : Fin 2) (c : Fin (r + 1) → Fin 2) :
    (Finset.univ.filter fun j : Fin (r + 1) ↦
      snocFin2 b c j.castSucc = snocFin2 b c j.succ).card =
      (Finset.univ.filter fun j : Fin r ↦ c j.castSucc = c j.succ).card +
        if c (Fin.last r) = b then 1 else 0 := by
  rw [card_filter_fin_succ]
  simp only [snocFin2_eq, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
  congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← Fin.castSucc_succ, Fin.snoc_castSucc]

private lemma openWalkPoly_eq_sum : ∀ (r : ℕ) (a b : Fin 2),
    openWalkPoly r a b =
      ∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) → Fin 2 ↦ c 0 = a ∧ c (Fin.last r) = b),
        Polynomial.X ^ (Finset.univ.filter fun j : Fin r ↦ c j.castSucc = c j.succ).card
  | 0, a, b => by
      simp only [openWalkPoly, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
        pow_zero]
      by_cases hab : a = b
      · subst hab
        have hsing : (Finset.univ.filter fun c : Fin 1 → Fin 2 ↦ c 0 = a ∧ c (Fin.last 0) = a) =
            {fun _ ↦ a} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.last_zero, and_self]
          exact ⟨fun h ↦ funext fun i ↦ Fin.eq_zero i ▸ h, fun h ↦ h ▸ rfl⟩
        rw [hsing]; simp
      · have hemp : (Finset.univ.filter fun c : Fin 1 → Fin 2 ↦ c 0 = a ∧ c (Fin.last 0) = b) =
            ∅ := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_and, Fin.last_zero]
          exact fun h1 h2 ↦ hab (h1.symm.trans h2)
        rw [hemp]; simp [hab]
  | r + 1, a, b => by
      simp only [openWalkPoly]
      rw [openWalkPoly_eq_sum r a b, openWalkPoly_eq_sum r a (1 - b), Finset.mul_sum]
      let S₀ := (Finset.univ.filter (fun c : Fin (r + 1) → Fin 2 ↦
        c 0 = a ∧ c (Fin.last r) = b)).map (snocFin2 b)
      let S₁ := (Finset.univ.filter (fun c : Fin (r + 1) → Fin 2 ↦
        c 0 = a ∧ c (Fin.last r) = 1 - b)).map (snocFin2 b)
      have hdisj : Disjoint S₀ S₁ := by
        rw [Finset.disjoint_left]; intro c hc0 hc1
        obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_map.mp hc0
        obtain ⟨c₁, hc₁, heq⟩ := Finset.mem_map.mp hc1
        rw [Finset.mem_filter] at hc₀ hc₁
        have hlast : c₀ (Fin.last r) = c₁ (Fin.last r) := by
          have := congrFun heq (Fin.last r).castSucc
          simp only [snocFin2_eq, Fin.snoc_castSucc] at this; exact this.symm
        rw [hc₀.2.2, hc₁.2.2] at hlast; fin_cases b <;> cases hlast
      have hunion : (Finset.univ.filter (fun c : Fin (r + 2) → Fin 2 ↦
          c 0 = a ∧ c (Fin.last (r + 1)) = b)) = S₀ ∪ S₁ := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_map, S₀, S₁, snocFin2_eq]
        constructor
        · intro ⟨hc0, hcl⟩
          have hsnoc : Fin.snoc (fun i : Fin (r + 1) ↦ c i.castSucc) b = c := by
            rw [← hcl]; exact Fin.snoc_init_self c
          by_cases hlr : c (Fin.last r).castSucc = b
          · exact Or.inl ⟨fun i ↦ c i.castSucc, ⟨by simpa using hc0, hlr⟩, hsnoc⟩
          · have hlr' : c (Fin.last r).castSucc = 1 - b := by
              generalize hx : c (Fin.last r).castSucc = x at hlr ⊢
              fin_cases b <;> fin_cases x <;> simp_all
            exact Or.inr ⟨fun i ↦ c i.castSucc, ⟨by simpa using hc0, hlr'⟩, hsnoc⟩
        · rintro (⟨c₀, hc₀, rfl⟩ | ⟨c₁, hc₁, rfl⟩)
          · exact ⟨by simpa using hc₀.1, by simp⟩
          · exact ⟨by simpa using hc₁.1, by simp⟩
      rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
      congr 1
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        simp only [snoc_step_card, (Finset.mem_filter.mp hc).2.2, ↓reduceIte, pow_succ']
      · refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hne : c (Fin.last r) ≠ b := by
          rw [(Finset.mem_filter.mp hc).2.2]; fin_cases b <;> decide
        simp only [snoc_step_card, hne, ↓reduceIte, add_zero]

private lemma card_profiles_with_sameSteps {m p : ℕ} (hm : 1 ≤ m) (hp : p ≤ m) :
    ((Finset.univ.filter fun c : Fin m → Fin 2 ↦ profileSameSteps hm c = p).card : ℝ) =
      (m.choose p : ℝ) * (1 + (-1 : ℝ) ^ (m - p)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hpoly : (∑ c : Fin (r + 1) → Fin 2,
      (Polynomial.X : Polynomial ℝ) ^ profileSameSteps hm c) =
      (Polynomial.X + 1) ^ (r + 1) + (Polynomial.X - 1) ^ (r + 1) := by
    have hsplit : (∑ c : Fin (r + 1) → Fin 2,
        (Polynomial.X : Polynomial ℝ) ^ profileSameSteps hm c) =
        Polynomial.X * (openWalkPoly r 0 0 + openWalkPoly r 1 1) +
          (openWalkPoly r 0 1 + openWalkPoly r 1 0) := by
      have hfib : ∀ c : Fin (r + 1) → Fin 2,
          (Polynomial.X : Polynomial ℝ) ^ profileSameSteps hm c =
            (if c 0 = c (Fin.last r) then Polynomial.X else 1) *
              Polynomial.X ^ (Finset.univ.filter fun j : Fin r ↦ c j.castSucc = c j.succ).card := by
        intro c
        have hcard : profileSameSteps hm c =
            (Finset.univ.filter fun j : Fin r ↦ c j.castSucc = c j.succ).card +
              if c 0 = c (Fin.last r) then 1 else 0 := by
          dsimp only [profileSameSteps]; rw [card_filter_fin_succ]
          have hlast : modSucc hm (Fin.last r) = 0 := Fin.ext (by simp)
          have hstep : ∀ j : Fin r, modSucc hm j.castSucc = j.succ :=
            fun j ↦ Fin.ext (Nat.mod_eq_of_lt j.succ.2)
          simp only [hlast, hstep, eq_comm (a := c 0)]
        rw [hcard, pow_add]; by_cases hlast : c 0 = c (Fin.last r) <;> simp [hlast, mul_comm]
      simp_rw [hfib, openWalkPoly_eq_sum]
      have hfw := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin 2)) ×ˢ (Finset.univ : Finset (Fin 2)))
        (g := fun c : Fin (r + 1) → Fin 2 ↦ (c 0, c (Fin.last r)))
        (f := fun c : Fin (r + 1) → Fin 2 ↦
          (if c 0 = c (Fin.last r) then (Polynomial.X : Polynomial ℝ) else 1) *
            (Polynomial.X : Polynomial ℝ) ^
              (Finset.univ.filter fun j : Fin r ↦ c j.castSucc = c j.succ).card)
        (fun _ _ ↦ Finset.mem_univ _)
      rw [← hfw, Finset.sum_product, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      have hcongr : ∀ a b : Fin 2,
          (∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) → Fin 2 ↦ (c 0, c (Fin.last r)) = (a, b)),
            (if c 0 = c (Fin.last r) then (Polynomial.X : Polynomial ℝ) else 1) *
              (Polynomial.X : Polynomial ℝ) ^
                (Finset.univ.filter fun j : Fin r ↦ c j.castSucc = c j.succ).card) =
          (if a = b then (Polynomial.X : Polynomial ℝ) else 1) *
            ∑ c ∈ Finset.univ.filter (fun c : Fin (r + 1) → Fin 2 ↦ c 0 = a ∧ c (Fin.last r) = b),
              (Polynomial.X : Polynomial ℝ) ^
                (Finset.univ.filter fun j : Fin r ↦ c j.castSucc = c j.succ).card := fun a b ↦ by
        have hfilt : (Finset.univ.filter fun c : Fin (r + 1) → Fin 2 ↦
            (c 0, c (Fin.last r)) = (a, b)) =
            Finset.univ.filter fun c : Fin (r + 1) → Fin 2 ↦ c 0 = a ∧ c (Fin.last r) = b := by
          ext c; simp [Prod.mk.injEq]
        rw [hfilt, Finset.mul_sum]; refine Finset.sum_congr rfl fun c hc ↦ ?_
        rw [Finset.mem_filter] at hc; rw [hc.2.1, hc.2.2]
      rw [hcongr 0 0, hcongr 0 1, hcongr 1 0, hcongr 1 1]
      simp only [↓reduceIte, zero_ne_one, one_ne_zero]; ring
    rw [hsplit]; apply mul_left_cancel₀ (two_ne_zero (α := Polynomial ℝ))
    have h00 := two_mul_openWalkPoly r 0 0; have h11 := two_mul_openWalkPoly r 1 1
    have h01 := two_mul_openWalkPoly r 0 1; have h10 := two_mul_openWalkPoly r 1 0
    simp only [↓reduceIte, zero_ne_one, one_ne_zero] at h00 h11 h01 h10
    calc (2 : Polynomial ℝ) *
          (Polynomial.X * (openWalkPoly r 0 0 + openWalkPoly r 1 1) +
            (openWalkPoly r 0 1 + openWalkPoly r 1 0))
        = Polynomial.X * ((2 : Polynomial ℝ) * openWalkPoly r 0 0 +
            (2 : Polynomial ℝ) * openWalkPoly r 1 1) +
            ((2 : Polynomial ℝ) * openWalkPoly r 0 1 +
            (2 : Polynomial ℝ) * openWalkPoly r 1 0) := by ring
      _ = (2 : Polynomial ℝ) * ((Polynomial.X + 1) ^ (r + 1) + (Polynomial.X - 1) ^ (r + 1)) := by
          rw [h00, h11, h01, h10]; simp only [pow_succ']; ring
  have hcoeff := congrArg (fun q : Polynomial ℝ ↦ Polynomial.lcoeff ℝ p q) hpoly
  simp only [map_sum, map_add, Polynomial.lcoeff_apply, sub_eq_add_neg, add_pow,
    Polynomial.coeff_X_pow, one_pow, mul_one] at hcoeff
  have hlhs : (∑ x : Fin (r + 1) → Fin 2, if p = profileSameSteps hm x then (1 : ℝ) else 0) =
      ((Finset.univ.filter fun c : Fin (r + 1) → Fin 2 ↦ profileSameSteps hm c = p).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]; refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h : profileSameSteps hm c = p <;> simp [h, eq_comm (a := p)]
  have hterm1 : (∑ x ∈ Finset.range (r + 1 + 1),
      (Polynomial.X ^ x * ↑((r + 1).choose x)).coeff p) = ((r + 1).choose p : ℝ) := by
    rw [Finset.sum_eq_single p]
    · simp only [← map_natCast Polynomial.C, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
        ↓reduceIte, one_mul]
    · intro b _ hbp
      simp only [← map_natCast Polynomial.C, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow,
        Ne.symm hbp, ↓reduceIte, zero_mul]
    · intro hp_mem; exact False.elim (hp_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))
  have hterm2 : (∑ x ∈ Finset.range (r + 1 + 1),
      (Polynomial.X ^ x * (-1) ^ (r + 1 - x) * ↑((r + 1).choose x)).coeff p) =
      (-1 : ℝ) ^ (r + 1 - p) * ((r + 1).choose p : ℝ) := by
    rw [Finset.sum_eq_single p]
    · simp only [mul_assoc, ← map_neg Polynomial.C, ← map_one Polynomial.C,
        ← map_pow Polynomial.C, ← map_natCast Polynomial.C, ← map_mul Polynomial.C,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, ↓reduceIte, one_mul]
    · intro b _ hbp
      simp only [mul_assoc, ← map_neg Polynomial.C, ← map_one Polynomial.C,
        ← map_pow Polynomial.C, ← map_natCast Polynomial.C, ← map_mul Polynomial.C,
        Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, Ne.symm hbp, ↓reduceIte, zero_mul]
    · intro hp_mem; exact False.elim (hp_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))
  rw [hlhs, hterm1, hterm2] at hcoeff; linarith

private lemma tendsto_descFactorial_div_pow (a : ℕ) :
    Tendsto (fun k : ℕ ↦ (k.descFactorial a : ℝ) / (k : ℝ) ^ a) atTop (𝓝 1) := by
  induction a with
  | zero => simp
  | succ a ih =>
      have hfun : (fun k : ℕ ↦ (k.descFactorial (a + 1) : ℝ) / (k : ℝ) ^ (a + 1)) =ᶠ[atTop]
          fun k : ℕ ↦ ((k.descFactorial a : ℝ) / (k : ℝ) ^ a) * (1 - (a : ℝ) / (k : ℝ)) := by
        filter_upwards [Filter.eventually_ge_atTop (a + 1)] with k hk
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ, Nat.cast_sub (by omega)]
        field_simp [hk0]
      have hlim : Tendsto (fun k : ℕ ↦ ((k.descFactorial a : ℝ) / (k : ℝ) ^ a) *
          (1 - (a : ℝ) / (k : ℝ))) atTop (𝓝 (1 * (1 - 0))) :=
        ih.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop))
      rw [sub_zero, mul_one] at hlim; exact hlim.congr' hfun.symm

private lemma integrable_walkProd_sgbm {d k m : ℕ} (hm : 1 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (α : Fin m → Fin (2 * k)) :
    Integrable (fun ω : SGBMSpace d k ↦
      ∏ j : Fin m, sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc hm j))) (sgbmMeasure d k) :=
  Integrable.of_bound ((Finset.measurable_prod Finset.univ fun j _ ↦
    measurable_sgbmAdjMatrix_entry hIn.measurable hOut.measurable
      (α j) (α (modSucc hm j))).aestronglyMeasurable) 1
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_walkProd_le_one hm FIn FOut ω α)

private lemma integral_prod_walk_injective {d k m : ℕ} (hm : 3 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (α : Fin m → Fin (2 * k)) (hα : Function.Injective α) :
    (∫ ω : SGBMSpace d k,
        ∏ j : Fin m, sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc (by omega) j))
        ∂(sgbmMeasure d k)) =
      (Fintype.card (BalancedLabeling k) : ℝ)⁻¹ *
        ∑ σ : BalancedLabeling k,
          mixedIterConvZero FIn FOut m (profileSameSteps (by omega) (σ.1 ∘ α)) := by
  rw [sgbmMeasure_def_priv]
  rw [integral_prod _ (integrable_walkProd_sgbm (by omega) hIn hOut α)]
  simp_rw [integral_walkProd_XU hm hIn hOut _ α hα]
  rw [balancedLabelingMeasure_def_priv]
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, integral_count]
  simp only [smul_eq_mul, walkSameSteps, profileSameSteps, Function.comp_apply]

private lemma abs_integral_prod_walk_le_one {d k m : ℕ} (hm : 1 ≤ m)
    (FIn FOut : Torus d → ℝ) (α : Fin m → Fin (2 * k)) :
    |∫ ω : SGBMSpace d k,
        ∏ j : Fin m, sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc hm j))
        ∂(sgbmMeasure d k)| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (μ := sgbmMeasure d k)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_walkProd_le_one hm FIn FOut ω α)).trans (by simp)

private lemma sum_injective_walks_eq {d k m : ℕ} (hm : 3 ≤ m)
    (FIn FOut : Torus d → ℝ) (σ : BalancedLabeling k) :
    (∑ α ∈ Finset.univ.filter (fun α : Fin m → Fin (2 * k) ↦ Function.Injective α),
        mixedIterConvZero FIn FOut m (profileSameSteps (by omega) (σ.1 ∘ α))) =
      ∑ p ∈ Finset.range (m + 1),
        (∑ c ∈ Finset.univ.filter (fun c : Fin m → Fin 2 ↦ profileSameSteps (by omega) c = p),
          ((k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 0).card *
            k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 1).card : ℕ) : ℝ)) *
          mixedIterConvZero FIn FOut m p := by
  classical
  let InjWalks := Finset.univ.filter (fun α : Fin m → Fin (2 * k) ↦ Function.Injective α)
  have h1 : (∑ α ∈ InjWalks,
      mixedIterConvZero FIn FOut m (profileSameSteps (by omega) (σ.1 ∘ α))) =
      ∑ c : Fin m → Fin 2,
        ((k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 0).card *
          k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 1).card : ℕ) : ℝ) *
          mixedIterConvZero FIn FOut m (profileSameSteps (by omega) c) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := InjWalks) (t := Finset.univ)
      (g := fun α : Fin m → Fin (2 * k) ↦ σ.1 ∘ α) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hfilt : InjWalks.filter (fun α ↦ σ.1 ∘ α = c) =
        Finset.univ.filter (fun α : Fin m → Fin (2 * k) ↦
          Function.Injective α ∧ ∀ j : Fin m, σ.1 (α j) = c j) := by
      ext α; simp only [InjWalks, Finset.mem_filter, Finset.mem_univ, true_and, funext_iff,
        Function.comp_apply]
    rw [Finset.sum_congr rfl (fun _ hα ↦ by rw [(Finset.mem_filter.mp hα).2]),
      Finset.sum_const, nsmul_eq_mul, hfilt, card_injective_walks_with_profile σ c]
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (m + 1))
    (g := fun c : Fin m → Fin 2 ↦ profileSameSteps (by omega) c)
    (fun c _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin m))))]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c hc ↦ ?_; rw [(Finset.mem_filter.mp hc).2]

private lemma tendsto_inj_walk_term {m : ℕ} (c : Fin m → Fin 2) :
    Tendsto (fun k : ℕ ↦
      ((k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 0).card *
        k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 1).card : ℕ) : ℝ) /
        ((2 * k : ℕ) : ℝ) ^ m)
      atTop (𝓝 ((1 / 2 : ℝ) ^ m)) := by
  let a := (Finset.univ.filter fun j : Fin m ↦ c j = 0).card
  let b := (Finset.univ.filter fun j : Fin m ↦ c j = 1).card
  have hab : a + b = m := by
    have hfilt : (Finset.univ.filter fun j : Fin m ↦ c j = 1) =
        Finset.univ.filter fun j : Fin m ↦ ¬ c j = 0 := by
      ext j; rcases Fin.exists_fin_two.mp ⟨c j, rfl⟩ with h | h <;> simp [h]
    dsimp [a, b]
    rw [hfilt, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hfun : (fun k : ℕ ↦
      ((k.descFactorial a * k.descFactorial b : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) ^ m) =ᶠ[atTop]
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ m * ((k.descFactorial a : ℝ) / (k : ℝ) ^ a) *
        ((k.descFactorial b : ℝ) / (k : ℝ) ^ b) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k _
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← hab, pow_add (k : ℝ) a b,
      div_eq_mul_inv, mul_inv, mul_inv, one_div, inv_pow]; ring
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ m * ((k.descFactorial a : ℝ) / (k : ℝ) ^ a) *
      ((k.descFactorial b : ℝ) / (k : ℝ) ^ b)) atTop (𝓝 ((1 / 2 : ℝ) ^ m * 1 * 1)) :=
    ((tendsto_descFactorial_div_pow a).const_mul _).mul (tendsto_descFactorial_div_pow b)
  rw [mul_one, mul_one] at hlim; exact hlim.congr' hfun.symm

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Expected normalized `m`-th trace moment converges to the `m`-th moment of the limiting
spectral measure `μ` for every `m ≥ 4`. -/
theorem tendsto_expected_trace_pow {d m : ℕ} (hm : 4 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    Tendsto (fun k : ℕ ↦
      ∫ ω : SGBMSpace d k,
        Matrix.trace (sgbmAdjMatrix FIn FOut ω ^ m) / ((2 * k : ℕ) : ℝ) ^ m
        ∂(sgbmMeasure d k))
      atTop (𝓝 (∫ t : ℝ, t ^ m ∂(limitingSpectralMeasure FIn FOut))) := by
  have hm1 : 1 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  have hsplit : ∀ k : ℕ,
      (∫ ω : SGBMSpace d k,
        Matrix.trace (sgbmAdjMatrix FIn FOut ω ^ m) / ((2 * k : ℕ) : ℝ) ^ m
        ∂(sgbmMeasure d k)) =
      (∑ p ∈ Finset.range (m + 1),
        (∑ c ∈ Finset.univ.filter (fun c : Fin m → Fin 2 ↦ profileSameSteps hm1 c = p),
          ((k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 0).card *
            k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 1).card : ℕ) : ℝ) /
            ((2 * k : ℕ) : ℝ) ^ m) *
          mixedIterConvZero FIn FOut m p) +
      (∑ α ∈ Finset.univ.filter (fun α : Fin m → Fin (2 * k) ↦ ¬ Function.Injective α),
        ∫ ω : SGBMSpace d k,
          ∏ j : Fin m, sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc hm1 j))
          ∂(sgbmMeasure d k)) / ((2 * k : ℕ) : ℝ) ^ m := fun k ↦ by
    have htr : (fun ω : SGBMSpace d k ↦
        Matrix.trace (sgbmAdjMatrix FIn FOut ω ^ m) / ((2 * k : ℕ) : ℝ) ^ m) =
        fun ω ↦ (∑ α : Fin m → Fin (2 * k),
          ∏ j : Fin m, sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc hm1 j))) /
          ((2 * k : ℕ) : ℝ) ^ m := funext fun ω ↦ by rw [trace_pow_eq_sum_walks hm1]
    rw [htr, integral_div, integral_finsetSum _ (fun α _ ↦ integrable_walkProd_sgbm hm1 hIn hOut α),
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun α : Fin m → Fin (2 * k) ↦
        Function.Injective α), add_div]
    congr 1
    rw [Finset.sum_congr rfl (fun α hα ↦
        integral_prod_walk_injective hm3 hIn hOut α (Finset.mem_filter.mp hα).2),
      ← Finset.mul_sum, Finset.sum_comm]
    simp_rw [sum_injective_walks_eq hm3 FIn FOut]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [mul_div_right_comm, Finset.sum_div]
  have hlim_inj : Tendsto (fun k : ℕ ↦
      ∑ p ∈ Finset.range (m + 1),
        (∑ c ∈ Finset.univ.filter (fun c : Fin m → Fin 2 ↦ profileSameSteps hm1 c = p),
          ((k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 0).card *
            k.descFactorial (Finset.univ.filter fun j : Fin m ↦ c j = 1).card : ℕ) : ℝ) /
            ((2 * k : ℕ) : ℝ) ^ m) *
          mixedIterConvZero FIn FOut m p)
      atTop
      (𝓝 (∑ p ∈ Finset.range (m + 1),
        ((Finset.univ.filter fun c : Fin m → Fin 2 ↦ profileSameSteps hm1 c = p).card : ℝ) *
          (1 / 2 : ℝ) ^ m * mixedIterConvZero FIn FOut m p)) := by
    refine tendsto_finset_sum_real _ fun p _ ↦ ?_
    have hsum_c := tendsto_finset_sum_real
      (Finset.univ.filter fun c : Fin m → Fin 2 ↦ profileSameSteps hm1 c = p)
      fun c _ ↦ tendsto_inj_walk_term c
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_c; exact hsum_c.mul_const _
  have hlim_val : (∑ p ∈ Finset.range (m + 1),
      ((Finset.univ.filter fun c : Fin m → Fin 2 ↦ profileSameSteps hm1 c = p).card : ℝ) *
        (1 / 2 : ℝ) ^ m * mixedIterConvZero FIn FOut m p) =
      ∫ t : ℝ, t ^ m ∂(limitingSpectralMeasure FIn FOut) := by
    have h1 : (∑ p ∈ Finset.range (m + 1),
        ((Finset.univ.filter fun c : Fin m → Fin 2 ↦ profileSameSteps hm1 c = p).card : ℝ) *
          (1 / 2 : ℝ) ^ m * mixedIterConvZero FIn FOut m p) =
        (1 / 2 : ℝ) ^ m * ∑ p ∈ Finset.range (m + 1),
          (m.choose p : ℝ) * (1 + (-1 : ℝ) ^ (m - p)) * mixedIterConvZero FIn FOut m p := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [card_profiles_with_sameSteps hm1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp))]; ring
    rw [h1, binomial_torusIterConv_zero hm1 hIn hOut,
      integral_limitingSpectralMeasure_pow (by omega) hIn hOut]
    let Hp : Torus d → ℝ := fun x ↦ (FIn x + FOut x) / 2
    let Hm : Torus d → ℝ := fun x ↦ (FIn x - FOut x) / 2
    have hHpm : Measurable Hp := (hIn.measurable.add hOut.measurable).div_const 2
    have hHmm : Measurable Hm := (hIn.measurable.sub hOut.measurable).div_const 2
    have hHpb : ∃ C : ℝ, ∀ x, |Hp x| ≤ C := ⟨1, fun x ↦ by
      dsimp only [Hp]; have hi := abs_le.mp (hIn.abs_le_one x)
      have ho := abs_le.mp (hOut.abs_le_one x); exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hHmb : ∃ C : ℝ, ∀ x, |Hm x| ≤ C := ⟨1, fun x ↦ by
      dsimp only [Hm]; have hi := abs_le.mp (hIn.abs_le_one x)
      have ho := abs_le.mp (hOut.abs_le_one x); exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hcoeff_p : ∀ k, torusFourierCoeff Hp k =
        (torusFourierCoeff FIn k + torusFourierCoeff FOut k) / 2 := fun k ↦ by
      have hmul : Hp = fun x ↦ (1 / 2 : ℝ) * (FIn x + FOut x) := funext fun x ↦ by simp [Hp]; ring
      rw [hmul, torusFourierCoeff_smul, torusFourierCoeff_add hIn.integrable hOut.integrable]; ring
    have hcoeff_m : ∀ k, torusFourierCoeff Hm k =
        (torusFourierCoeff FIn k - torusFourierCoeff FOut k) / 2 := fun k ↦ by
      have hmul : Hm = fun x ↦ (1 / 2 : ℝ) * (FIn x - FOut x) := funext fun x ↦ by simp [Hm]; ring
      rw [hmul, torusFourierCoeff_smul, torusFourierCoeff_sub hIn.integrable hOut.integrable]; ring
    have hsp := hasSum_pow_torusFourierCoeff_eq_torusIterConv_zero (by omega : 2 ≤ m)
      hHpm hHpb fun x ↦ by simp [Hp, hIn.even x, hOut.even x]
    have hsm := hasSum_pow_torusFourierCoeff_eq_torusIterConv_zero (by omega : 2 ≤ m)
      hHmm hHmb fun x ↦ by simp [Hm, hIn.even x, hOut.even x]
    simpa only [hcoeff_p, hcoeff_m] using (hsp.add hsm).tsum_eq.symm
  have hlim_noninj : Tendsto (fun k : ℕ ↦
      (∑ α ∈ Finset.univ.filter (fun α : Fin m → Fin (2 * k) ↦ ¬ Function.Injective α),
        ∫ ω : SGBMSpace d k,
          ∏ j : Fin m, sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc hm1 j))
          ∂(sgbmMeasure d k)) / ((2 * k : ℕ) : ℝ) ^ m)
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (g := fun k : ℕ ↦ ((m ^ 2 : ℝ) / ((2 * k : ℕ) : ℝ))) ?_ ?_)
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk2_pos : 0 < 2 * k := by omega
      rw [Real.norm_eq_abs, abs_div,
        abs_of_pos (a := ((2 * k : ℕ) : ℝ) ^ m) (pow_pos (Nat.cast_pos.mpr hk2_pos) m)]
      have hsum_le : |∑ α ∈ Finset.univ.filter (fun α : Fin m → Fin (2 * k) ↦
          ¬ Function.Injective α),
          ∫ ω : SGBMSpace d k,
            ∏ j : Fin m, sgbmAdjMatrix FIn FOut ω (α j) (α (modSucc hm1 j))
            ∂(sgbmMeasure d k)| ≤
          ((m ^ 2 * (2 * k) ^ (m - 1) : ℕ) : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum fun α _ ↦ abs_integral_prod_walk_le_one hm1 FIn FOut α).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact Nat.cast_le.mpr (card_non_injective_walks_le m (2 * k))
      refine (div_le_div_of_nonneg_right hsum_le (pow_nonneg (Nat.cast_nonneg _) m)).trans ?_
      have hk0 : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk2_pos.ne'
      have hm_eq : (m - 1) + 1 = m := by omega
      have hpow : ((2 * k : ℕ) : ℝ) ^ m = ((2 * k : ℕ) : ℝ) ^ (m - 1) * ((2 * k : ℕ) : ℝ) := by
        conv_lhs => rw [← hm_eq, pow_succ]
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hpow]
      exact le_of_eq (by field_simp [hk0])
    · refine tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ?_)
      exact tendsto_atTop_atTop_of_monotone
        (fun _ _ h ↦ Nat.mul_le_mul_left 2 h) fun b ↦ ⟨b, by omega⟩
  simp_rw [hsplit]; rw [hlim_val] at hlim_inj
  simpa only [add_zero] using hlim_inj.add hlim_noninj

/-! ### Sequential McDiarmid Concentration for Trace Powers -/

private lemma hammingDist_sgbmAdjMatrix_update_U {d k : ℕ}
    (FIn FOut : Torus d → ℝ) (σ : BalancedLabeling k) (X : Fin (2 * k) → Torus d)
    (U : UpperPair (2 * k) → UnitRand) (e : UpperPair (2 * k)) (u : UnitRand) :
    hammingDist (sgbmAdjMatrix FIn FOut (σ, X, Function.update U e u))
      (sgbmAdjMatrix FIn FOut (σ, X, U)) ≤ 2 := by
  classical
  have hsub : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin (2 * k) × Fin (2 * k) ↦
      sgbmAdjMatrix FIn FOut (σ, X, Function.update U e u) p.1 p.2 ≠
        sgbmAdjMatrix FIn FOut (σ, X, U) p.1 p.2) ⊆ {e.1, (e.1.2, e.1.1)} := by
    intro p hp; rw [Finset.mem_filter] at hp; simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases lt_trichotomy p.1 p.2 with h1 | heq | h2
    · left; by_contra hne
      have he_ne : (⟨(p.1, p.2), h1⟩ : UpperPair (2 * k)) ≠ e :=
        fun h ↦ hne (congrArg Subtype.val h)
      apply hp.2
      simp only [sgbmAdjMatrix_apply_priv, h1, ↓reduceDIte, Function.update_of_ne he_ne]
    · exfalso; apply hp.2
      simp only [sgbmAdjMatrix_apply_priv, heq, lt_irrefl, ↓reduceDIte]
    · right; by_contra hne
      have he_ne : (⟨(p.2, p.1), h2⟩ : UpperPair (2 * k)) ≠ e := fun h ↦ hne
        (Prod.ext (congrArg Prod.snd (congrArg Subtype.val h))
          (congrArg Prod.fst (congrArg Subtype.val h)))
      have h1' : ¬ p.1 < p.2 := not_lt.mpr h2.le
      apply hp.2
      simp only [sgbmAdjMatrix_apply_priv, h1', h2, ↓reduceDIte, Function.update_of_ne he_ne]
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

private lemma hammingDist_sgbmAdjMatrix_update_X {d k : ℕ}
    (FIn FOut : Torus d → ℝ) (σ : BalancedLabeling k) (X : Fin (2 * k) → Torus d)
    (U : UpperPair (2 * k) → UnitRand) (i : Fin (2 * k)) (x : Torus d) :
    hammingDist (sgbmAdjMatrix FIn FOut (σ, Function.update X i x, U))
      (sgbmAdjMatrix FIn FOut (σ, X, U)) ≤ 2 * (2 * k) := by
  classical
  have hsub : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin (2 * k) × Fin (2 * k) ↦
      sgbmAdjMatrix FIn FOut (σ, Function.update X i x, U) p.1 p.2 ≠
        sgbmAdjMatrix FIn FOut (σ, X, U) p.1 p.2) ⊆
      (Finset.univ.image fun j : Fin (2 * k) ↦ (i, j)) ∪
        (Finset.univ.image fun j : Fin (2 * k) ↦ (j, i)) := by
    intro p hp; rw [Finset.mem_filter] at hp
    by_cases h1 : p.1 = i
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨p.2, Finset.mem_univ _, Prod.ext h1.symm rfl⟩)
    · by_cases h2 : p.2 = i
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl h2.symm⟩)
      · exfalso; apply hp.2
        simp only [sgbmAdjMatrix_apply_priv, Function.update_of_ne h1,
          Function.update_of_ne h2]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 : (Finset.univ.image fun j : Fin (2 * k) ↦ (i, j)).card ≤ 2 * k :=
    Finset.card_image_le.trans (by simp)
  have h2 : (Finset.univ.image fun j : Fin (2 * k) ↦ (j, i)).card ≤ 2 * k :=
    Finset.card_image_le.trans (by simp)
  omega

private lemma measurable_qmFunctional_sgbmAdjMatrix {d k m : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    Measurable (fun ω : SGBMSpace d k ↦ qmFunctional m (sgbmAdjMatrix FIn FOut ω)) := by
  have hent : ∀ (r : ℕ) (a b : Fin (2 * k)),
      Measurable (fun ω : SGBMSpace d k ↦ (sgbmAdjMatrix FIn FOut ω ^ r) a b) := by
    intro r; induction r with
    | zero => intro a b; simp only [pow_zero, Matrix.one_apply]; exact measurable_const
    | succ r ih =>
        intro a b; simp only [pow_succ, Matrix.mul_apply]
        exact Finset.measurable_sum Finset.univ fun l _ ↦
          (ih a l).mul (measurable_sgbmAdjMatrix_entry hIn.measurable hOut.measurable l b)
  simp only [qmFunctional_def, Matrix.trace, Matrix.diag]
  exact ((Finset.measurable_sum Finset.univ fun i _ ↦ hent m i i).div_const _)

private lemma abs_qmFunctional_sgbmAdjMatrix_le {d k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    (FIn FOut : Torus d → ℝ) (ω : SGBMSpace d k) :
    |qmFunctional m (sgbmAdjMatrix FIn FOut ω)| ≤ (m : ℝ) * ((2 * k : ℕ) : ℝ) := by
  have h0 : (Matrix.of fun _ _ : Fin (2 * k) ↦ (0 : ℝ)).IsAdjMatrix :=
    ⟨fun _ _ ↦ Or.inl rfl, by ext; simp, fun _ ↦ rfl⟩
  have hq0 : qmFunctional m (Matrix.of fun _ _ : Fin (2 * k) ↦ (0 : ℝ)) = 0 := by
    have hmat0 : (Matrix.of fun _ _ : Fin (2 * k) ↦ (0 : ℝ)) = 0 := by ext; simp
    rw [qmFunctional_def, hmat0, zero_pow (by omega : m ≠ 0), Matrix.trace_zero, zero_div]
  have hlip := abs_qmFunctional_sub_le hm (by omega : 0 < 2 * k)
    (sgbmAdjMatrix_isAdjMatrix FIn FOut ω) h0
  rw [hq0, sub_zero] at hlip
  have hham : (hammingDist (sgbmAdjMatrix FIn FOut ω)
      (Matrix.of fun _ _ : Fin (2 * k) ↦ (0 : ℝ)) : ℝ) ≤ ((2 * k : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [sq])
  have hk_ne : ((2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine hlip.trans ((mul_le_mul_of_nonneg_left hham (by positivity)).trans ?_)
  exact le_of_eq (by field_simp [hk_ne])

private lemma hasSubgaussianMGF_qmFunctional_slice {d k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) :
    let μX := Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))
    let μU := Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)
    let f : (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand) → ℝ :=
      fun p ↦ qmFunctional m (sgbmAdjMatrix FIn FOut (σ, p.1, p.2))
    ProbabilityTheory.HasSubgaussianMGF
      (fun p ↦ f p - ∫ q, f q ∂(μX.prod μU))
      ⟨3 * (k : ℝ) * (m : ℝ) ^ 2, by positivity⟩
      (μX.prod μU) := by
  intro μX μU f
  let Bnd : ℝ := (m : ℝ) * ((2 * k : ℕ) : ℝ)
  have hf_meas : Measurable f :=
    (measurable_qmFunctional_sgbmAdjMatrix hIn hOut).comp (measurable_const.prodMk measurable_id)
  have hf_bdd : ∀ p, |f p| ≤ Bnd := fun p ↦
    abs_qmFunctional_sgbmAdjMatrix_le hm hk FIn FOut (σ, p.1, p.2)
  have hf_int : Integrable f (μX.prod μU) :=
    Integrable.of_bound hf_meas.aestronglyMeasurable Bnd
      (Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hf_bdd p)
  let g : (Fin (2 * k) → Torus d) → ℝ := fun X ↦ ∫ U, f (X, U) ∂μU
  have hU_osc : ∀ (X : Fin (2 * k) → Torus d) (e : UpperPair (2 * k))
      (U U' : UpperPair (2 * k) → UnitRand),
      (∀ l, l ≠ e → U l = U' l) → |f (X, U) - f (X, U')| ≤ (m : ℝ) / (k : ℝ) :=
      fun X e U U' hUU' ↦ by
    have hU' : U' = Function.update U e (U' e) := funext fun l ↦ by
      by_cases hl : l = e
      · subst hl; simp
      · rw [Function.update_of_ne hl]; exact (hUU' l hl).symm
    rw [hU', abs_sub_comm]
    refine (abs_qmFunctional_sub_le hm (by omega : 0 < 2 * k)
      (sgbmAdjMatrix_isAdjMatrix FIn FOut _)
      (sgbmAdjMatrix_isAdjMatrix FIn FOut _)).trans ?_
    have hham : (hammingDist (sgbmAdjMatrix FIn FOut (σ, X, Function.update U e (U' e)))
        (sgbmAdjMatrix FIn FOut (σ, X, U)) : ℝ) ≤ 2 :=
      Nat.cast_le.mpr (hammingDist_sgbmAdjMatrix_update_U FIn FOut σ X U e (U' e))
    refine (mul_le_mul_of_nonneg_left hham (by positivity)).trans ?_
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; exact le_of_eq (by field_simp [hk_ne])
  let cU : ℝ≥0 := ∑ _ : UpperPair (2 * k), ((m : ℝ) / (k : ℝ)).toNNReal ^ 2 / 4
  have hcU_le : (cU : ℝ) ≤ (m : ℝ) ^ 2 := by
    dsimp [cU]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast; rw [Real.coe_toNNReal _ (by positivity)]
    have hcard : (Fintype.card (UpperPair (2 * k)) : ℝ) ≤ (2 * (k : ℝ)) ^ 2 := by
      exact_mod_cast (Fintype.card_subtype_le _).trans (by simp [sq])
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (Fintype.card (UpperPair (2 * k)) : ℝ) * (((m : ℝ) / (k : ℝ)) ^ 2 / 4)
        ≤ (2 * (k : ℝ)) ^ 2 * (((m : ℝ) / (k : ℝ)) ^ 2 / 4) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (m : ℝ) ^ 2 := by field_simp [hk_ne]; norm_num
  have hSubU : ∀ X : Fin (2 * k) → Torus d,
      ProbabilityTheory.HasSubgaussianMGF (fun U ↦ f (X, U) - g X) cU μU := fun X ↦
    TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences
      (fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)) (fun U ↦ f (X, U))
      (hf_meas.comp (measurable_const.prodMk measurable_id)) _ (hU_osc X)
  have hX_osc : ∀ (X : Fin (2 * k) → Torus d) (i : Fin (2 * k)) (x : Torus d),
      |g (Function.update X i x) - g X| ≤ 2 * (m : ℝ) := fun X i x ↦ by
    have hfX_int : ∀ Y : Fin (2 * k) → Torus d, Integrable (fun U ↦ f (Y, U)) μU := fun Y ↦
      Integrable.of_bound
        (hf_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable Bnd
        (Filter.Eventually.of_forall fun U ↦ by simpa [Real.norm_eq_abs] using hf_bdd _)
    dsimp [g]; rw [← integral_sub (hfX_int _) (hfX_int _)]
    refine abs_integral_le_integral_abs.trans ((integral_mono ((hfX_int _).sub (hfX_int _)).abs
      (integrable_const (2 * (m : ℝ))) fun U ↦ ?_).trans_eq (by simp [μU]))
    refine (abs_qmFunctional_sub_le hm (by omega : 0 < 2 * k)
      (sgbmAdjMatrix_isAdjMatrix FIn FOut _)
      (sgbmAdjMatrix_isAdjMatrix FIn FOut _)).trans ?_
    have hham : (hammingDist (sgbmAdjMatrix FIn FOut (σ, Function.update X i x, U))
        (sgbmAdjMatrix FIn FOut (σ, X, U)) : ℝ) ≤ (2 * (2 * k) : ℕ) :=
      Nat.cast_le.mpr (hammingDist_sgbmAdjMatrix_update_X FIn FOut σ X U i x)
    refine (mul_le_mul_of_nonneg_left hham (by positivity)).trans ?_
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; exact le_of_eq (by field_simp [hk_ne])
  let cX : ℝ≥0 := ((2 * k : ℕ) : ℝ≥0) * ((2 * (m : ℝ)).toNNReal / 2) ^ 2
  have hcX_eq : (cX : ℝ) = 2 * (k : ℝ) * (m : ℝ) ^ 2 := by dsimp [cX]; push_cast; simp
  have hSubX : ProbabilityTheory.HasSubgaussianMGF (fun X ↦ g X - ∫ X', g X' ∂μX) cX μX :=
    TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences_fin
      (fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))) g
      hf_meas.stronglyMeasurable.integral_prod_right.measurable
      (2 * (m : ℝ)) hX_osc
  rw [integral_prod f hf_int]; set mσ : ℝ := ∫ X', g X' ∂μX
  have hint_exp : ∀ t : ℝ, Integrable (fun p ↦ Real.exp (t * (f p - mσ))) (μX.prod μU) := fun t ↦
    Integrable.of_bound ((Real.measurable_exp.comp (measurable_const.mul
      (hf_meas.sub measurable_const))).aestronglyMeasurable) (Real.exp (|t| * (Bnd + |mσ|)))
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_); rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left (hf_bdd p) _))
          (abs_nonneg _))
  refine ⟨hint_exp, fun t ↦ ?_⟩
  rw [ProbabilityTheory.mgf, integral_prod _ (hint_exp t)]
  have hfactor : ∀ X, (∫ U, Real.exp (t * (f (X, U) - mσ)) ∂μU) =
      Real.exp (t * (g X - mσ)) * ∫ U, Real.exp (t * (f (X, U) - g X)) ∂μU := fun X ↦ by
    have hfun : (fun U ↦ Real.exp (t * (f (X, U) - mσ))) =
        fun U ↦ Real.exp (t * (g X - mσ)) * Real.exp (t * (f (X, U) - g X)) :=
      funext fun U ↦ by rw [← Real.exp_add]; congr 1; ring
    rw [hfun, integral_const_mul]
  simp_rw [hfactor]
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    ((hSubX.integrable_exp_mul t).mul_const _) (Filter.Eventually.of_forall fun X ↦
      mul_le_mul_of_nonneg_left ((hSubU X).mgf_le t) (Real.exp_pos _).le)).trans ?_
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right (hSubX.mgf_le t) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
  change (cX : ℝ) * t ^ 2 / 2 + (cU : ℝ) * t ^ 2 / 2 ≤ (3 * (k : ℝ) * (m : ℝ) ^ 2) * t ^ 2 / 2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have htot : (cX : ℝ) + (cU : ℝ) ≤ 3 * (k : ℝ) * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
  nlinarith [sq_nonneg t]

private def permUpperPair {n : ℕ} (τ : Equiv.Perm (Fin n)) : UpperPair n ≃ UpperPair n where
  toFun e := if h : τ e.1.1 < τ e.1.2 then ⟨(τ e.1.1, τ e.1.2), h⟩
    else ⟨(τ e.1.2, τ e.1.1), lt_of_le_of_ne (not_lt.mp h) (τ.injective.ne e.2.ne')⟩
  invFun e := if h : τ.symm e.1.1 < τ.symm e.1.2 then ⟨(τ.symm e.1.1, τ.symm e.1.2), h⟩
    else ⟨(τ.symm e.1.2, τ.symm e.1.1),
      lt_of_le_of_ne (not_lt.mp h) (τ.symm.injective.ne e.2.ne')⟩
  left_inv e := by
    dsimp only; split_ifs with h1 h2 h2
    · ext <;> simp
    · simp only [Equiv.symm_apply_apply] at h2; exact False.elim (h2 e.2)
    · simp only [Equiv.symm_apply_apply] at h2; exact False.elim (lt_asymm e.2 h2)
    · ext <;> simp
  right_inv e := by
    dsimp only; split_ifs with h1 h2 h2
    · ext <;> simp
    · simp only [Equiv.apply_symm_apply] at h2; exact False.elim (h2 e.2)
    · simp only [Equiv.apply_symm_apply] at h2; exact False.elim (lt_asymm e.2 h2)
    · ext <;> simp

private lemma trace_submatrix_pow {n : ℕ} (e : Fin n ≃ Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    Matrix.trace ((A.submatrix e e) ^ m) = Matrix.trace (A ^ m) := by
  have hpow : ∀ r : ℕ, (A.submatrix e e) ^ r = (A ^ r).submatrix e e := by
    intro r; induction r with
    | zero => ext i j; simp [Matrix.submatrix_apply, Matrix.one_apply, e.injective.eq_iff]
    | succ r ih =>
        rw [pow_succ, pow_succ, ih]; ext i j
        simp only [Matrix.mul_apply, Matrix.submatrix_apply]
        exact Equiv.sum_comp e (fun k ↦ (A ^ r) (e i) k * A k (e j))
  rw [hpow m, Matrix.trace, Matrix.trace]; simp only [Matrix.diag, Matrix.submatrix_apply]
  exact Equiv.sum_comp e (fun i ↦ (A ^ m) i i)

private lemma sgbmAdjMatrix_submatrix_perm {d k : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (σ₀ σ₁ : BalancedLabeling k) (τ : Equiv.Perm (Fin (2 * k)))
    (hτ_label : ∀ i : Fin (2 * k), σ₁.1 (τ i) = σ₀.1 i)
    (X : Fin (2 * k) → Torus d) (U : UpperPair (2 * k) → UnitRand) :
    sgbmAdjMatrix FIn FOut (σ₀, fun i ↦ X (τ i), fun e ↦ U (permUpperPair τ e)) =
      (sgbmAdjMatrix FIn FOut (σ₁, X, U)).submatrix τ τ := by
  have hker_symm : ∀ (x y : Torus d) (a b : Fin 2),
      sgbmKernel FIn FOut (x - y) a b = sgbmKernel FIn FOut (y - x) b a := fun x y a b ↦ by
    have hneg : x - y = -(y - x) := by abel
    by_cases hs : a = b
    · rw [hs, sgbmKernel_self, sgbmKernel_self, hneg, hIn.even]
    · rw [sgbmKernel_of_ne _ _ _ hs, sgbmKernel_of_ne _ _ _ (Ne.symm hs), hneg, hOut.even]
  ext i j; simp only [Matrix.submatrix_apply, sgbmAdjMatrix_apply_priv]
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hne : τ i ≠ τ j := τ.injective.ne hij.ne
    by_cases hτ : τ i < τ j
    · have hp : permUpperPair τ ⟨(i, j), hij⟩ = ⟨(τ i, τ j), hτ⟩ := by simp [permUpperPair, hτ]
      simp [hij, hτ, hp, hτ_label]
    · have hτ' : τ j < τ i := lt_of_le_of_ne (not_lt.mp hτ) hne.symm
      have hp : permUpperPair τ ⟨(i, j), hij⟩ = ⟨(τ j, τ i), hτ'⟩ := by simp [permUpperPair, hτ]
      simp [hij, hτ, hτ', hp, ← hτ_label, hker_symm]
  · simp
  · have hij' : ¬ i < j := not_lt.mpr hji.le
    have hne : τ j ≠ τ i := τ.injective.ne hji.ne
    by_cases hτ : τ j < τ i
    · have hp : permUpperPair τ ⟨(j, i), hji⟩ = ⟨(τ j, τ i), hτ⟩ := by simp [permUpperPair, hτ]
      simp [hij', hji, hτ, not_lt.mpr hτ.le, hp, hτ_label]
    · have hτ' : τ i < τ j := lt_of_le_of_ne (not_lt.mp hτ) hne.symm
      have hp : permUpperPair τ ⟨(j, i), hji⟩ = ⟨(τ i, τ j), hτ'⟩ := by simp [permUpperPair, hτ]
      simp [hij', hji, hτ', hp, ← hτ_label, hker_symm]

private lemma integral_qmFunctional_slice_eq {d k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    (σ : BalancedLabeling k) :
    (∫ p : (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand),
        qmFunctional m (sgbmAdjMatrix FIn FOut (σ, p.1, p.2))
        ∂((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
          (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)))) =
      ∫ ω : SGBMSpace d k, qmFunctional m (sgbmAdjMatrix FIn FOut ω) ∂(sgbmMeasure d k) := by
  classical
  let σ₀ : BalancedLabeling k := ⟨canonicalLabeling k, canonicalLabeling_isBalanced k⟩
  have hslice_eq : ∀ σ₁ : BalancedLabeling k,
      (∫ p : (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand),
        qmFunctional m (sgbmAdjMatrix FIn FOut (σ₁, p.1, p.2))
        ∂((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
          (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)))) =
      (∫ p : (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand),
        qmFunctional m (sgbmAdjMatrix FIn FOut (σ₀, p.1, p.2))
        ∂((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
          (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)))) := fun σ₁ ↦ by
    have hc0 : Fintype.card {i : Fin (2 * k) // σ₁.1 i = 0} =
        Fintype.card {i : Fin (2 * k) // σ₀.1 i = 0} := by
      simp only [Fintype.card_subtype, σ₁.2.1, σ₀.2.1]
    have hc1 : Fintype.card {i : Fin (2 * k) // ¬ σ₁.1 i = 0} =
        Fintype.card {i : Fin (2 * k) // ¬ σ₀.1 i = 0} := by
      have heq1 : ∀ ρ : BalancedLabeling k,
          (Finset.univ.filter fun i : Fin (2 * k) ↦ ¬ ρ.1 i = 0) =
            Finset.univ.filter fun i : Fin (2 * k) ↦ ρ.1 i = 1 := fun ρ ↦ by
        ext i; rcases Fin.exists_fin_two.mp ⟨ρ.1 i, rfl⟩ with h | h <;> simp [h]
      simp only [Fintype.card_subtype, heq1, σ₁.2.2, σ₀.2.2]
    let e₀ := Fintype.equivOfCardEq hc0; let e₁ := Fintype.equivOfCardEq hc1
    let τ : Equiv.Perm (Fin (2 * k)) :=
      (Equiv.sumCompl (fun i ↦ σ₀.1 i = 0)).symm.trans
        ((e₀.symm.sumCongr e₁.symm).trans (Equiv.sumCompl (fun i ↦ σ₁.1 i = 0)))
    have hτ_label : ∀ i : Fin (2 * k), σ₁.1 (τ i) = σ₀.1 i := fun i ↦ by
      by_cases hi : σ₀.1 i = 0
      · have hsum : (Equiv.sumCompl (fun j ↦ σ₀.1 j = 0)).symm i = Sum.inl ⟨i, hi⟩ :=
          (Equiv.sumCompl (fun j ↦ σ₀.1 j = 0)).symm_apply_eq.mpr rfl
        have hτi : τ i = (e₀.symm ⟨i, hi⟩).1 := by simp [τ, hsum, Equiv.sumCompl_apply_inl]
        rw [hτi, (e₀.symm ⟨i, hi⟩).2, hi]
      · have hsum : (Equiv.sumCompl (fun j ↦ σ₀.1 j = 0)).symm i = Sum.inr ⟨i, hi⟩ :=
          (Equiv.sumCompl (fun j ↦ σ₀.1 j = 0)).symm_apply_eq.mpr rfl
        have hτi : τ i = (e₁.symm ⟨i, hi⟩).1 := by simp [τ, hsum, Equiv.sumCompl_apply_inr]
        have hne1 : σ₁.1 (τ i) ≠ 0 := by rw [hτi]; exact (e₁.symm ⟨i, hi⟩).2
        rcases Fin.exists_fin_two.mp ⟨σ₁.1 (τ i), rfl⟩ with ha | ha <;>
          rcases Fin.exists_fin_two.mp ⟨σ₀.1 i, rfl⟩ with hb | hb <;> simp_all
    let φ : (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand) →
        (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand) :=
      fun p ↦ (fun i ↦ p.1 (τ i), fun e ↦ p.2 (permUpperPair τ e))
    have hmp : MeasurePreserving φ
        ((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
          (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)))
        ((Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))).prod
          (Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand))) :=
      (TauCeti.measurePreserving_pi_comp_embedding _ τ.toEmbedding).prod
        (TauCeti.measurePreserving_pi_comp_embedding _ (permUpperPair τ).toEmbedding)
    let eφ : ((Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand)) ≃ᵐ
        ((Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand)) :=
      { toFun := φ
        invFun := fun p ↦ (fun i ↦ p.1 (τ.symm i), fun e ↦ p.2 ((permUpperPair τ).symm e))
        left_inv := fun p ↦ by dsimp only [φ]; ext i <;> simp
        right_inv := fun p ↦ by dsimp only [φ]; ext i <;> simp
        measurable_toFun :=
          (Measurable.of_eval fun i ↦ (measurable_pi_apply (τ i)).comp measurable_fst).prodMk
            (Measurable.of_eval fun e ↦
              (measurable_pi_apply (permUpperPair τ e)).comp measurable_snd)
        measurable_invFun :=
          (Measurable.of_eval fun i ↦ (measurable_pi_apply (τ.symm i)).comp measurable_fst).prodMk
            (Measurable.of_eval fun e ↦
              (measurable_pi_apply ((permUpperPair τ).symm e)).comp measurable_snd) }
    rw [← hmp.integral_comp eφ.measurableEmbedding
      (fun p ↦ qmFunctional m (sgbmAdjMatrix FIn FOut (σ₀, p.1, p.2)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def, φ]
    rw [qmFunctional_def, qmFunctional_def,
      sgbmAdjMatrix_submatrix_perm hIn hOut σ₀ σ₁ τ hτ_label p.1 p.2, trace_submatrix_pow]
  have hint_all : Integrable (fun ω : SGBMSpace d k ↦ qmFunctional m (sgbmAdjMatrix FIn FOut ω))
      (sgbmMeasure d k) :=
    Integrable.of_bound (measurable_qmFunctional_sgbmAdjMatrix hIn hOut).aestronglyMeasurable
      ((m : ℝ) * ((2 * k : ℕ) : ℝ)) (Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_qmFunctional_sgbmAdjMatrix_le hm hk FIn FOut ω)
  rw [hslice_eq σ, sgbmMeasure_def_priv, integral_prod _ hint_all]
  simp_rw [hslice_eq]; rw [integral_const]; simp

private lemma trace_div_eq_qmFunctional_div {n m : ℕ} (hm : 1 ≤ m) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.trace (A ^ m) / (n : ℝ) ^ m = qmFunctional m A / (n : ℝ) := by
  have hm_eq : (m - 1) + 1 = m := by omega
  have hpow : (n : ℝ) ^ m = (n : ℝ) ^ (m - 1) * (n : ℝ) := by conv_lhs => rw [← hm_eq, pow_succ]
  rw [qmFunctional_def, hpow, div_div]

/-- Exponential concentration for the `m`-th empirical spectral moment `Tr(A^m) / (2k)^m`
around its expectation via sequential bounded differences (McDiarmid's inequality). -/
theorem sgbm_trace_pow_concentration {d k m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut)
    {s : ℝ} (hs : 0 < s) :
    (sgbmMeasure d k).real {ω : SGBMSpace d k |
      s ≤ |Matrix.trace (sgbmAdjMatrix FIn FOut ω ^ m) / ((2 * k : ℕ) : ℝ) ^ m -
        ∫ ω', Matrix.trace (sgbmAdjMatrix FIn FOut ω' ^ m) / ((2 * k : ℕ) : ℝ) ^ m
          ∂(sgbmMeasure d k)|} ≤
      2 * Real.exp (-((2 * k : ℕ) : ℝ) * s ^ 2 / (3 * (m : ℝ) ^ 2)) := by
  let μX := Measure.pi fun _ : Fin (2 * k) ↦ (volume : Measure (Torus d))
  let μU := Measure.pi fun _ : UpperPair (2 * k) ↦ (volume : Measure UnitRand)
  have hk_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_rel :
      (∫ ω', Matrix.trace (sgbmAdjMatrix FIn FOut ω' ^ m) / ((2 * k : ℕ) : ℝ) ^ m
        ∂(sgbmMeasure d k)) =
      (∫ ω', qmFunctional m (sgbmAdjMatrix FIn FOut ω') ∂(sgbmMeasure d k)) /
        ((2 * k : ℕ) : ℝ) := by simp_rw [trace_div_eq_qmFunctional_div hm]; exact integral_div _ _
  let E : Set (SGBMSpace d k) := {ω : SGBMSpace d k |
    ((2 * k : ℕ) : ℝ) * s ≤ |qmFunctional m (sgbmAdjMatrix FIn FOut ω) -
      ∫ ω', qmFunctional m (sgbmAdjMatrix FIn FOut ω') ∂(sgbmMeasure d k)|}
  have hset_eq : {ω : SGBMSpace d k |
      s ≤ |Matrix.trace (sgbmAdjMatrix FIn FOut ω ^ m) / ((2 * k : ℕ) : ℝ) ^ m -
        ∫ ω', Matrix.trace (sgbmAdjMatrix FIn FOut ω' ^ m) / ((2 * k : ℕ) : ℝ) ^ m
          ∂(sgbmMeasure d k)|} = E := by
    ext ω; dsimp only [Set.mem_ofPred_eq, E]
    rw [trace_div_eq_qmFunctional_div hm, hint_rel, ← sub_div, abs_div, abs_of_pos hk_pos,
      le_div_iff₀ hk_pos, mul_comm s]
  rw [hset_eq]
  have hE_meas : MeasurableSet E := measurableSet_le measurable_const
    ((measurable_qmFunctional_sgbmAdjMatrix hIn hOut).sub measurable_const).norm
  have hslice_bound : ∀ σ : BalancedLabeling k, (μX.prod μU) {p | (σ, p) ∈ E} ≤
      ENNReal.ofReal (2 * Real.exp (-((2 * k : ℕ) : ℝ) * s ^ 2 / (3 * (m : ℝ) ^ 2))) := fun σ ↦ by
    let f : (Fin (2 * k) → Torus d) × (UpperPair (2 * k) → UnitRand) → ℝ :=
      fun p ↦ qmFunctional m (sgbmAdjMatrix FIn FOut (σ, p.1, p.2))
    have hSub := hasSubgaussianMGF_qmFunctional_slice hm hk hIn hOut σ
    have hmean := integral_qmFunctional_slice_eq hm hk hIn hOut σ
    have hsub_union : {p | (σ, p) ∈ E} ⊆
        {p | ((2 * k : ℕ) : ℝ) * s ≤ f p - ∫ q, f q ∂(μX.prod μU)} ∪
          {p | ((2 * k : ℕ) : ℝ) * s ≤ -(f p - ∫ q, f q ∂(μX.prod μU))} := fun p hp ↦ by
      change ((2 * k : ℕ) : ℝ) * s ≤
        |f p - ∫ ω', qmFunctional m (sgbmAdjMatrix FIn FOut ω') ∂(sgbmMeasure d k)| at hp
      rw [← hmean] at hp; exact le_abs.mp hp
    have htail1 := hSub.measure_ge_le (by positivity : 0 ≤ ((2 * k : ℕ) : ℝ) * s)
    have htail2 := hSub.neg.measure_ge_le (by positivity : 0 ≤ ((2 * k : ℕ) : ℝ) * s)
    change _ ≤ Real.exp (-(((2 * k : ℕ) : ℝ) * s) ^ 2 /
      (2 * (3 * (k : ℝ) * (m : ℝ) ^ 2))) at htail1 htail2
    have hexp_eq : -(((2 * k : ℕ) : ℝ) * s) ^ 2 / (2 * (3 * (k : ℝ) * (m : ℝ) ^ 2)) =
        -((2 * k : ℕ) : ℝ) * s ^ 2 / (3 * (m : ℝ) ^ 2) := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hk_ne, hm_ne]
    rw [hexp_eq] at htail1 htail2
    have hreal_le : (μX.prod μU).real {p | (σ, p) ∈ E} ≤
        2 * Real.exp (-((2 * k : ℕ) : ℝ) * s ^ 2 / (3 * (m : ℝ) ^ 2)) := by
      calc (μX.prod μU).real {p | (σ, p) ∈ E}
          ≤ (μX.prod μU).real ({p | ((2 * k : ℕ) : ℝ) * s ≤ f p - ∫ q, f q ∂(μX.prod μU)} ∪
              {p | ((2 * k : ℕ) : ℝ) * s ≤ -(f p - ∫ q, f q ∂(μX.prod μU))}) :=
            measureReal_mono hsub_union
        _ ≤ (μX.prod μU).real {p | ((2 * k : ℕ) : ℝ) * s ≤ f p - ∫ q, f q ∂(μX.prod μU)} +
              (μX.prod μU).real {p | ((2 * k : ℕ) : ℝ) * s ≤ -(f p - ∫ q, f q ∂(μX.prod μU))} :=
            measureReal_union_le _ _
        _ ≤ Real.exp (-((2 * k : ℕ) : ℝ) * s ^ 2 / (3 * (m : ℝ) ^ 2)) +
              Real.exp (-((2 * k : ℕ) : ℝ) * s ^ 2 / (3 * (m : ℝ) ^ 2)) :=
            add_le_add htail1 htail2
        _ = 2 * Real.exp (-((2 * k : ℕ) : ℝ) * s ^ 2 / (3 * (m : ℝ) ^ 2)) := by ring
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μX.prod μU) _)]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hmeas_E : (sgbmMeasure d k) E ≤
      ENNReal.ofReal (2 * Real.exp (-((2 * k : ℕ) : ℝ) * s ^ 2 / (3 * (m : ℝ) ^ 2))) := by
    rw [sgbmMeasure_def_priv, Measure.prod_apply hE_meas]
    refine (lintegral_mono fun σ ↦ hslice_bound σ).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity :
    0 ≤ 2 * Real.exp (-((2 * k : ℕ) : ℝ) * s ^ 2 / (3 * (m : ℝ) ^ 2)))]
  exact ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hmeas_E

/-! ### Borel--Cantelli Almost-Sure Moment Convergence and Theorem 1 -/

/-- Infinite product probability measure of independent SGBM realizations across `k ∈ ℕ`. -/
def sgbmSeqMeasure (d : ℕ) : Measure (∀ k : ℕ, SGBMSpace d k) :=
  Measure.infinitePi (fun k ↦ sgbmMeasure d k)

private theorem sgbmSeqMeasure_def_priv (d : ℕ) :
    sgbmSeqMeasure d = Measure.infinitePi (fun k ↦ sgbmMeasure d k) := by
  rfl

/-- Unfolding equality for `sgbmSeqMeasure`. -/
theorem sgbmSeqMeasure_def (d : ℕ) :
    sgbmSeqMeasure d = Measure.infinitePi (fun k ↦ sgbmMeasure d k) :=
  sgbmSeqMeasure_def_priv d

instance instIsProbabilityMeasureSGBMSeq (d : ℕ) :
    IsProbabilityMeasure (sgbmSeqMeasure d) := by unfold sgbmSeqMeasure; infer_instance

/-- For every `m ≥ 4`, the `m`-th empirical spectral moment converges almost surely to the
`m`-th moment of the limiting spectral measure `μ`. -/
theorem ae_tendsto_empiricalSpectralMeasure_pow {d m : ℕ} (hm : 4 ≤ m)
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    ∀ᵐ Ω ∂(sgbmSeqMeasure d),
      Tendsto (fun k : ℕ ↦
        ∫ t : ℝ, t ^ m ∂(empiricalSpectralMeasure (sgbmAdjMatrix FIn FOut (Ω k))
          (sgbmAdjMatrix_isHermitian FIn FOut (Ω k))))
        atTop (𝓝 (∫ t : ℝ, t ^ m ∂(limitingSpectralMeasure FIn FOut))) := by
  have hm1 : 1 ≤ m := by omega
  have hbc : ∀ r : ℕ, ∀ᵐ Ω ∂(sgbmSeqMeasure d), ∀ᶠ k in atTop,
      |Matrix.trace (sgbmAdjMatrix FIn FOut (Ω k) ^ m) / ((2 * k : ℕ) : ℝ) ^ m -
        ∫ ω', Matrix.trace (sgbmAdjMatrix FIn FOut ω' ^ m) / ((2 * k : ℕ) : ℝ) ^ m
          ∂(sgbmMeasure d k)| < 1 / ((r : ℝ) + 1) := fun r ↦ by
    let ε : ℝ := 1 / ((r : ℝ) + 1); have hε : 0 < ε := by positivity
    let B : (k : ℕ) → Set (SGBMSpace d k) := fun k ↦ {ω : SGBMSpace d k |
      ε ≤ |Matrix.trace (sgbmAdjMatrix FIn FOut ω ^ m) / ((2 * k : ℕ) : ℝ) ^ m -
        ∫ ω', Matrix.trace (sgbmAdjMatrix FIn FOut ω' ^ m) / ((2 * k : ℕ) : ℝ) ^ m
          ∂(sgbmMeasure d k)|}
    let S : ℕ → Set (∀ k : ℕ, SGBMSpace d k) := fun k ↦ {Ω | Ω k ∈ B k}
    have hS_meas : ∀ k : ℕ, sgbmSeqMeasure d (S k) = sgbmMeasure d k (B k) := fun k ↦ by
      have hfn : (fun ω : SGBMSpace d k ↦
          Matrix.trace (sgbmAdjMatrix FIn FOut ω ^ m) / ((2 * k : ℕ) : ℝ) ^ m) =
          fun ω ↦ qmFunctional m (sgbmAdjMatrix FIn FOut ω) / ((2 * k : ℕ) : ℝ) :=
        funext fun ω ↦ trace_div_eq_qmFunctional_div hm1 _
      have hB_m : MeasurableSet (B k) := measurableSet_le measurable_const
        ((hfn ▸ (measurable_qmFunctional_sgbmAdjMatrix hIn hOut).div_const _).sub
          measurable_const).norm
      exact (measurePreserving_eval_infinitePi (fun n ↦ sgbmMeasure d n) k).measure_preimage
        hB_m.nullMeasurableSet
    let c : ℝ := 2 * ε ^ 2 / (3 * (m : ℝ) ^ 2); have hc : 0 < c := by positivity
    have hsum_fin : (∑' k : ℕ, sgbmSeqMeasure d (S k)) ≠ ∞ := by
      have hle_geom : ∀ k : ℕ,
          sgbmSeqMeasure d (S k) ≤ ENNReal.ofReal (2 * (Real.exp (-c)) ^ k) := fun k ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [pow_zero, mul_one, ENNReal.ofReal_ofNat]
          exact (measure_mono (Set.subset_univ _)).trans (by simp [measure_univ])
        · rw [hS_meas k]
          have hconc := sgbm_trace_pow_concentration hm1 hk hIn hOut hε
          have hexp : 2 * Real.exp (-((2 * k : ℕ) : ℝ) * ε ^ 2 / (3 * (m : ℝ) ^ 2)) =
              2 * (Real.exp (-c)) ^ k := by
            rw [← Real.exp_nat_mul]; congr 2; dsimp [c]; push_cast; ring
          have hconc' := ENNReal.ofReal_le_ofReal hconc
          rwa [hexp, Measure.real_def,
            ENNReal.ofReal_toReal (measure_ne_top (sgbmMeasure d k) _)] at hconc'
      have hsumm : Summable (fun k : ℕ ↦ 2 * (Real.exp (-c)) ^ k) :=
        (summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.mpr (by linarith))).mul_left 2
      have htsum_lt : (∑' k : ℕ, ENNReal.ofReal (2 * (Real.exp (-c)) ^ k)) < ∞ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsumm]
        exact ENNReal.ofReal_lt_top
      exact ((tsum_le_tsum hle_geom).trans_lt htsum_lt).ne
    filter_upwards [MeasureTheory.ae_eventually_notMem hsum_fin] with Ω hΩ
    filter_upwards [hΩ] with k hk; simpa [S, B, ε] using hk
  have hexp := tendsto_expected_trace_pow hm hIn hOut
  filter_upwards [ae_all_iff.mpr hbc] with Ω hΩ
  have hmom_eq : (fun k : ℕ ↦
      ∫ t : ℝ, t ^ m ∂(empiricalSpectralMeasure (sgbmAdjMatrix FIn FOut (Ω k))
        (sgbmAdjMatrix_isHermitian FIn FOut (Ω k)))) =ᶠ[atTop]
      fun k : ℕ ↦
        Matrix.trace (sgbmAdjMatrix FIn FOut (Ω k) ^ m) / ((2 * k : ℕ) : ℝ) ^ m := by
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    exact integral_empiricalSpectralMeasure_pow (by omega) _ _
  refine Tendsto.congr' hmom_eq.symm (Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_)
  obtain ⟨r, hr⟩ := exists_nat_gt (2 / δ)
  have hr_lt : 1 / ((r : ℝ) + 1) < δ / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    have h1 : 2 < (r : ℝ) * δ := (div_lt_iff₀ hδ).mp hr; linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hΩ r)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hexp (δ / 2) (half_pos hδ)
  refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩; rw [Real.dist_eq]
  have h1 := hN₁ k (le_of_max_le_left hk); have h2' := hN₂ k (le_of_max_le_right hk)
  rw [Real.dist_eq] at h2'
  have htri := abs_sub_le
    (Matrix.trace (sgbmAdjMatrix FIn FOut (Ω k) ^ m) / ((2 * k : ℕ) : ℝ) ^ m)
    (∫ ω', Matrix.trace (sgbmAdjMatrix FIn FOut ω' ^ m) / ((2 * k : ℕ) : ℝ) ^ m
      ∂(sgbmMeasure d k))
    (∫ t : ℝ, t ^ m ∂(limitingSpectralMeasure FIn FOut))
  linarith

/-- Theorem 1 (`thm:eigenspectrum_adjacency_matrix`): for a `d`-dimensional SGBM with valid
connectivity kernels `F_in, F_out`, the empirical spectral measure `μ_{2k}` of `(1 / (2k)) A`
converges almost surely on every Borel continuity set `B` bounded away from `0`
(`0 ∉ closure B`, `μ(∂B) = 0`) to the limiting spectral measure `μ` (using Parseval's identity at
moments `m ≥ 4`, without needing pointwise Fourier series convergence at `0`). -/
theorem thm_eigenspectrum_adjacency_matrix {d : ℕ}
    {FIn FOut : Torus d → ℝ} (hIn : IsValidConnectivity FIn) (hOut : IsValidConnectivity FOut) :
    ∀ᵐ Ω ∂(sgbmSeqMeasure d),
      ∀ {B : Set ℝ}, MeasurableSet B → (0 : ℝ) ∉ closure B →
        limitingSpectralMeasure FIn FOut (frontier B) = 0 →
        Tendsto (fun k : ℕ ↦
          (empiricalSpectralMeasure (sgbmAdjMatrix FIn FOut (Ω k))
            (sgbmAdjMatrix_isHermitian FIn FOut (Ω k)) B).toReal)
          atTop (𝓝 ((limitingSpectralMeasure FIn FOut B).toReal)) := by
  have hall_m : ∀ᵐ Ω ∂(sgbmSeqMeasure d), ∀ m : ℕ, 4 ≤ m →
      Tendsto (fun k : ℕ ↦
        ∫ t : ℝ, t ^ m ∂(empiricalSpectralMeasure (sgbmAdjMatrix FIn FOut (Ω k))
          (sgbmAdjMatrix_isHermitian FIn FOut (Ω k))))
        atTop (𝓝 (∫ t : ℝ, t ^ m ∂(limitingSpectralMeasure FIn FOut))) :=
    ae_all_iff.mpr fun m ↦ by
      by_cases hm : 4 ≤ m
      · filter_upwards [ae_tendsto_empiricalSpectralMeasure_pow hm hIn hOut] with Ω hΩ _
        exact hΩ
      · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hm h)
  filter_upwards [hall_m] with Ω hΩ
  intro B hB h0 hfr
  have hsupp_k : ∀ k : ℕ,
      (empiricalSpectralMeasure (sgbmAdjMatrix FIn FOut (Ω k))
        (sgbmAdjMatrix_isHermitian FIn FOut (Ω k))) (Icc (-1 : ℝ) 1)ᶜ = 0 := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [empiricalSpectralMeasure_def]
    · exact empiricalSpectralMeasure_compl_Icc_eq_zero (by omega)
        (sgbmAdjMatrix_isAdjMatrix FIn FOut (Ω k)) _
  exact (tendsto_measure_of_tendsto_moments_ge_four hsupp_k
    (limitingSpectralMeasure_compl_Icc_eq_zero hIn hOut)
    (fun k ↦ empiricalSpectralMeasure_lintegral_pow_four_lt_top _ _)
    (limitingSpectralMeasure_lintegral_pow_four_lt_top hIn hOut)
    hΩ hB h0 hfr).2

end Papers.arxiv_2009_11353
