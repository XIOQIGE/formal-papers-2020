module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoa T. Bui, Ryan Loxton, Asghar Moeini, "A
   Note on the Finite Convergence of Alternating Projections", arXiv:2008.06314 (v1),
   https://arxiv.org/abs/2008.06314. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_06314.Preliminaries
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Proximal Fuzzy Sum Rule in Hilbert Spaces

Proof of Lemma 1 (`APM_Hv9.tex:204-212`; Mordukhovich 2006, Theorem 2.33) in real Hilbert spaces
via quadratic variational perturbations:

- `Papers.arxiv_2008_06314.proximalSubdiff_fuzzy_sum_rule`: fuzzy sum rule for `f₁ + f₂` where
  `f₁ : X → EReal` is lower semicontinuous and finite at `xBar` and `f₂ : X → ℝ` is locally
  Lipschitz near `xBar`.

## Main declarations

- `Papers.arxiv_2008_06314.proximalSubdiff_fuzzy_sum_rule`.

## Source correspondence

Anchored to `APM_Hv9.tex` (`arXiv:2008.06314v1`):
- Section 2, Lemma 1: `proximalSubdiff_fuzzy_sum_rule`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2008_06314

section FuzzySumRule

private noncomputable def fuzzyObj {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (f₁ : X → EReal) (f₂ : X → ℝ) (xStar xBar : X)
    (σ k : ℝ) (p : WithLp 2 (X × X)) : EReal :=
  f₁ (WithLp.ofLp p).1 +
    ((f₂ (WithLp.ofLp p).2 - inner ℝ xStar ((WithLp.ofLp p).1 - xBar) +
      (σ + 1) * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 +
      ‖(WithLp.ofLp p).2 - xBar‖ ^ 2 +
      k * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ ^ 2 : ℝ) : EReal)

private lemma exists_ereal_sInf_approx_min {Y : Type*} {Ψ : Y → EReal}
    {m : ℝ} (hm : ∀ y : Y, (m : EReal) ≤ Ψ y)
    {v : Y} (hv : Ψ v ≠ ⊤) {η : ℝ} (hη : 0 < η) :
    ∃ v' : Y, Ψ v' ≤ Ψ v ∧ ∀ y : Y, Ψ v' ≤ Ψ y + (η : EReal) := by
  set I : EReal := sInf (range Ψ)
  have hm_le_I : (m : EReal) ≤ I := le_sInf fun _ ⟨y, hy⟩ ↦ hy ▸ hm y
  have hI_le_v : I ≤ Ψ v := sInf_le ⟨v, rfl⟩
  have hI_ne_bot : I ≠ ⊥ := ne_of_gt ((EReal.bot_lt_coe m).trans_le hm_le_I)
  have hI_ne_top : I ≠ ⊤ := ne_of_lt (hI_le_v.trans_lt (lt_top_iff_ne_top.2 hv))
  cases hI : I with
  | bot => exact absurd hI hI_ne_bot
  | top => exact absurd hI hI_ne_top
  | coe r =>
    by_cases hI_eq : I = Ψ v
    · refine ⟨v, le_rfl, fun y ↦ ?_⟩
      rw [← hI_eq]
      exact (sInf_le (Set.mem_range_self y)).trans
        (le_add_of_nonneg_right (EReal.coe_nonneg.2 hη.le))
    · have hI_lt : I < Ψ v := lt_of_le_of_ne hI_le_v hI_eq
      cases hΨv : Ψ v with
      | bot => exact absurd hΨv (ne_of_gt ((EReal.bot_lt_coe m).trans_le (hm v)))
      | top =>
        have hlt : I < ((r + η : ℝ) : EReal) := by
          rw [hI, EReal.coe_lt_coe_iff]; linarith
        obtain ⟨_, ⟨v', rfl⟩, hv'_lt⟩ := sInf_lt_iff.1 hlt
        refine ⟨v', le_top, fun y ↦ hv'_lt.le.trans ?_⟩
        have hI_add : I + (η : EReal) = ((r + η : ℝ) : EReal) := by rw [hI, EReal.coe_add]
        rw [← hI_add]
        exact add_le_add (sInf_le ⟨y, rfl⟩) le_rfl
      | coe rv =>
        rw [hI, hΨv, EReal.coe_lt_coe_iff] at hI_lt
        set η' : ℝ := min η (rv - r)
        have hη'_pos : 0 < η' := lt_min hη (by linarith)
        have hlt : I < ((r + η' : ℝ) : EReal) := by
          rw [hI, EReal.coe_lt_coe_iff]; linarith
        obtain ⟨_, ⟨v', rfl⟩, hv'_lt⟩ := sInf_lt_iff.1 hlt
        refine ⟨v', hv'_lt.le.trans
          (EReal.coe_le_coe_iff.2 (by linarith [min_le_right η (rv - r)])),
          fun y ↦ hv'_lt.le.trans ?_⟩
        have hle_eta : ((r + η' : ℝ) : EReal) ≤ I + (η : EReal) := by
          rw [hI, ← EReal.coe_add, EReal.coe_le_coe_iff]
          linarith [min_le_left η (rv - r)]
        exact hle_eta.trans (add_le_add (sInf_le ⟨y, rfl⟩) le_rfl)

private lemma ereal_lsc_add_cont_le {Y : Type*} [TopologicalSpace Y]
    {Φ : Y → EReal} (hΦ_lsc : LowerSemicontinuous Φ)
    {m : ℝ} (hm : ∀ y : Y, (m : EReal) ≤ Φ y)
    {S : Y → ℝ} (hS_nn : ∀ y, 0 ≤ S y) (hS_cont : Continuous S)
    {v : ℕ → Y} {yBar : Y} (hyBar : Tendsto v atTop (𝓝 yBar))
    {k : ℕ} {C : EReal} (hC : ∀ j ≥ k, Φ (v j) + (S (v j) : EReal) ≤ C) :
    Φ yBar + (S yBar : EReal) ≤ C := by
  cases hC_val : C with
  | top => exact le_top
  | bot =>
    have hle : Φ (v k) ≤ Φ (v k) + (S (v k) : EReal) := by
      simpa using add_le_add le_rfl (EReal.coe_nonneg.2 (hS_nn (v k)))
    have hbot := (hm (v k)).trans (hle.trans (hC k le_rfl))
    rw [hC_val] at hbot
    exact absurd hbot (not_le_of_gt (EReal.bot_lt_coe m))
  | coe r =>
    have hy_le : ∀ η > 0, Φ yBar ≤ ((r - S yBar + η : ℝ) : EReal) := by
      intro η hη
      refine (hΦ_lsc.isClosed_preimage _).mem_of_tendsto hyBar ?_
      filter_upwards [(hS_cont.continuousAt.tendsto.comp hyBar).eventually
        (lt_mem_nhds (by linarith : S yBar - η < S yBar)), eventually_ge_atTop k] with j hj1 hj2
      change Φ (v j) ≤ ((r - S yBar + η : ℝ) : EReal)
      have h2 := (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hj1.le)).trans (hC j hj2)
      rw [hC_val] at h2
      cases hΦj : Φ (v j) with
      | bot => exact bot_le
      | top =>
        rw [hΦj, EReal.top_add_coe] at h2
        exact absurd h2 (not_le_of_gt (EReal.coe_lt_top r))
      | coe x =>
        rw [hΦj, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
        exact EReal.coe_le_coe_iff.2 (by linarith)
    cases hΦb : Φ yBar with
    | bot => rw [EReal.bot_add]; exact bot_le
    | top =>
      have h1 := hy_le 1 zero_lt_one
      rw [hΦb] at h1
      exact absurd h1 (not_le_of_gt (EReal.coe_lt_top _))
    | coe x =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have h1 := hy_le η hη
      rw [hΦb, EReal.coe_le_coe_iff] at h1
      linarith

private lemma ereal_add_tendsto_le {a b : EReal} (hb : b ≠ ⊥) {s t : ℕ → ℝ} {s₀ t₀ : ℝ}
    (hs : Tendsto s atTop (𝓝 s₀)) (ht : Tendsto t atTop (𝓝 t₀))
    (hle : ∀ k, a + (s k : EReal) ≤ b + (t k : EReal)) :
    a + (s₀ : EReal) ≤ b + (t₀ : EReal) := by
  cases b with
  | top => rw [EReal.top_add_coe]; exact le_top
  | bot => exact (hb rfl).elim
  | coe rb =>
    cases a with
    | bot => rw [EReal.bot_add]; exact bot_le
    | top =>
      have h0 := hle 0
      rw [EReal.top_add_coe, ← EReal.coe_add] at h0
      exact absurd h0 (not_le_of_gt (EReal.coe_lt_top _))
    | coe ra =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact le_of_tendsto_of_tendsto (hs.const_add ra) (ht.const_add rb) <|
        Eventually.of_forall fun k ↦ by
          simpa [← EReal.coe_add, EReal.coe_le_coe_iff] using hle k

private lemma exists_hilbert_quadratic_min
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {Φ : Y → EReal} (hΦ_lsc : LowerSemicontinuous Φ)
    {m : ℝ} (hm : ∀ y : Y, (m : EReal) ≤ Φ y)
    {y₀ : Y} {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (hy₀_top : Φ y₀ ≠ ⊤) (hΦ_min : ∀ y : Y, Φ y₀ ≤ Φ y + (ε : EReal)) :
    ∃ (yBar w : Y),
      ‖yBar - y₀‖ ≤ lam ∧ ‖w‖ ≤ (32 * ε) / (3 * lam) ∧
      Φ yBar ≤ Φ y₀ ∧
      ∀ y : Y, Φ yBar ≤ Φ y +
        ((inner ℝ w (y - yBar) + (8 * ε / lam ^ 2) * ‖y - yBar‖ ^ 2 : ℝ) : EReal) := by
  let δ : ℕ → ℝ := fun k ↦ (4 * ε / lam ^ 2) * (1 / 2 : ℝ) ^ k
  let β : ℕ → ℝ := fun k ↦ ε * (1 / 8 : ℝ) ^ k
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp [δ]; positivity
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ by dsimp [β]; positivity
  let Inv (k : ℕ) (v : Y) (S : Y → ℝ) : Prop :=
    (∀ y, 0 ≤ S y) ∧ Continuous S ∧ Φ v + (S v : EReal) ≤ Φ y₀ ∧
      ∀ y, Φ v + (S v : EReal) ≤ Φ y + (S y : EReal) + (β k : EReal)
  have hstep : ∀ (k : ℕ) (v : Y) (S : Y → ℝ), Inv k v S →
      ∃ v' : Y, let S' : Y → ℝ := fun y ↦ S y + δ k * ‖y - v‖ ^ 2
        Φ v' + (S' v' : EReal) ≤ Φ v + (S v : EReal) ∧ Inv (k + 1) v' S' := by
    intro k v S hInv
    let S' : Y → ℝ := fun y ↦ S y + δ k * ‖y - v‖ ^ 2
    have hS'_nn : ∀ y, 0 ≤ S' y := fun y ↦ add_nonneg (hInv.1 y) (by positivity)
    have hS'_cont : Continuous S' :=
      hInv.2.1.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    have hS'_v : S' v = S v := by simp [S']
    have hbdd : ∀ y, (m : EReal) ≤ Φ y + (S' y : EReal) := fun y ↦
      (hm y).trans (by simpa using add_le_add le_rfl (EReal.coe_nonneg.2 (hS'_nn y)))
    have htop : Φ v + (S' v : EReal) ≠ ⊤ := by
      rw [hS'_v]
      exact ne_of_lt (hInv.2.2.1.trans_lt (lt_top_iff_ne_top.2 hy₀_top))
    obtain ⟨v', hv'_le, hv'_min⟩ := exists_ereal_sInf_approx_min hbdd htop (hβ_pos (k + 1))
    rw [hS'_v] at hv'_le
    exact ⟨v', hv'_le, hS'_nn, hS'_cont, hv'_le.trans hInv.2.2.1, hv'_min⟩
  let st : (k : ℕ) → { p : Y × (Y → ℝ) // Inv k p.1 p.2 } := Nat.rec
    ⟨(y₀, fun _ ↦ 0), fun _ ↦ le_rfl, continuous_const, by simp,
      fun y ↦ by simpa [β] using hΦ_min y⟩
    fun k prev ↦
      let h := hstep k prev.1.1 prev.1.2 prev.2
      ⟨(h.choose, fun y ↦ prev.1.2 y + δ k * ‖y - prev.1.1‖ ^ 2), h.choose_spec.2⟩
  let v : ℕ → Y := fun k ↦ (st k).1.1
  let S : ℕ → Y → ℝ := fun k ↦ (st k).1.2
  have hS_eq : ∀ k y, S k y = ∑ i ∈ Finset.range k, δ i * ‖y - v i‖ ^ 2 := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih => rw [Finset.sum_range_succ, ← ih]
  have hv_decr : ∀ k, Φ (v (k + 1)) + (S (k + 1) (v (k + 1)) : EReal) ≤
      Φ (v k) + (S k (v k) : EReal) :=
    fun k ↦ (hstep k (st k).1.1 (st k).1.2 (st k).2).choose_spec.1
  have hv_anti : ∀ {k j}, k ≤ j → Φ (v j) + (S j (v j) : EReal) ≤
      Φ (v k) + (S k (v k) : EReal) := by
    intro k j hkj
    induction hkj with
    | refl => exact le_rfl
    | step _ ih => exact (hv_decr _).trans ih
  have hv_step : ∀ k, ‖v (k + 1) - v k‖ ≤ (lam / 2) * (1 / 2 : ℝ) ^ k := by
    intro k
    have hrew : Φ (v (k + 1)) + (S (k + 1) (v (k + 1)) : EReal) =
        Φ (v (k + 1)) + (S k (v (k + 1)) : EReal) +
          ((δ k * ‖v (k + 1) - v k‖ ^ 2 : ℝ) : EReal) := by
      change Φ (v (k + 1)) + ((S k (v (k + 1)) + δ k * ‖v (k + 1) - v k‖ ^ 2 : ℝ) : EReal) = _
      rw [EReal.coe_add, add_assoc]
    have h1 := (hv_decr k).trans ((st k).2.2.2.2 (v (k + 1)))
    rw [hrew] at h1
    have hmul : δ k * ‖v (k + 1) - v k‖ ^ 2 ≤ β k := by
      cases hΦv : Φ (v (k + 1)) with
      | bot =>
        have hbot := hm (v (k + 1))
        rw [hΦv] at hbot
        exact absurd hbot (not_le_of_gt (EReal.bot_lt_coe m))
      | top =>
        have htop : Φ (v (k + 1)) + (S k (v (k + 1)) : EReal) ≤ Φ y₀ :=
          (le_add_of_nonneg_right (a := Φ (v (k + 1)) + (S k (v (k + 1)) : EReal))
            (EReal.coe_nonneg.2 (by positivity))).trans_eq hrew.symm |>.trans (st (k + 1)).2.2.2.1
        rw [hΦv, EReal.top_add_coe, top_le_iff] at htop
        exact absurd htop hy₀_top
      | coe r =>
        rw [hΦv, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        linarith
    have hrat : β k / δ k = ((lam / 2) * (1 / 2 : ℝ) ^ k) ^ 2 := by
      dsimp [β, δ]
      have hpow : (1 / 8 : ℝ) ^ k = (1 / 2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k) ^ 2 := by
        rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]
        norm_num
      field_simp [hε.ne', hlam.ne']
      rw [hpow]
      ring
    have hsq : ‖v (k + 1) - v k‖ ^ 2 ≤ ((lam / 2) * (1 / 2 : ℝ) ^ k) ^ 2 := by
      rw [← hrat, le_div_iff₀' (hδ_pos k)]
      exact hmul
    nlinarith [norm_nonneg (v (k + 1) - v k), show 0 ≤ (lam / 2) * (1 / 2 : ℝ) ^ k by positivity]
  obtain ⟨yBar, hyBar⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric (1 / 2) (lam / 2) (by norm_num) (f := v) fun k ↦ by
      rw [dist_comm, dist_eq_norm]
      exact hv_step k
  have hN_tail : ∀ k, ‖yBar - v k‖ ≤ lam * (1 / 2 : ℝ) ^ k := by
    intro k
    have hfin : ∀ j, ‖v (k + j) - v k‖ ≤ lam * (1 / 2 : ℝ) ^ k * (1 - (1 / 2 : ℝ) ^ j) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have htri : ‖v (k + j + 1) - v k‖ ≤ ‖v (k + j + 1) - v (k + j)‖ + ‖v (k + j) - v k‖ := by
          have := norm_add_le (v (k + j + 1) - v (k + j)) (v (k + j) - v k)
          rwa [sub_add_sub_cancel] at this
        have hstep' := hv_step (k + j)
        rw [pow_add] at hstep'
        rw [← add_assoc, pow_succ]
        linarith
    have hshift : Tendsto (fun j ↦ v (k + j)) atTop (𝓝 yBar) := by
      simpa [Function.comp_def, add_comm] using hyBar.comp (tendsto_add_atTop_nat k)
    exact le_of_tendsto
      ((continuous_id.sub continuous_const).norm.continuousAt.tendsto.comp hshift)
      (Eventually.of_forall fun j ↦ (hfin j).trans (by
        nlinarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ j by positivity,
          show (0 : ℝ) ≤ lam * (1 / 2 : ℝ) ^ k by positivity]))
  have hψ_sum : ∀ y : Y, Summable fun k ↦ δ k * ‖y - v k‖ ^ 2 := by
    intro y
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_geometric_two.mul_left (4 * ε / lam ^ 2)).mul_right ((‖y - yBar‖ + lam) ^ 2))
    have hbd : ‖y - v k‖ ≤ ‖y - yBar‖ + lam := by
      have h1 : ‖y - v k‖ ≤ ‖y - yBar‖ + ‖yBar - v k‖ := by
        have := norm_add_le (y - yBar) (yBar - v k)
        rwa [sub_add_sub_cancel] at this
      have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [hN_tail k]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (hδ_pos k).le
  let ψ : Y → ℝ := fun y ↦ ∑' k, δ k * ‖y - v k‖ ^ 2
  have hS_le_ψ : ∀ k y, S k y ≤ ψ y := fun k y ↦ by
    rw [hS_eq]
    exact (hψ_sum y).sum_le_tsum (Finset.range k) fun _ _ ↦ by positivity
  have hS_tend : ∀ y, Tendsto (fun k ↦ S k y) atTop (𝓝 (ψ y)) := fun y ↦ by
    simp_rw [hS_eq]
    exact (hψ_sum y).hasSum.tendsto_sum_nat
  have hbar_le : ∀ k, Φ yBar + (S k yBar : EReal) ≤ Φ (v k) + (S k (v k) : EReal) := by
    intro k
    refine ereal_lsc_add_cont_le (k := k) hΦ_lsc hm (st k).2.1 (st k).2.2.1 hyBar fun j hj ↦ ?_
    have hSkj : S k (v j) ≤ S j (v j) := by
      rw [hS_eq, hS_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun _ _ _ ↦ by positivity
    exact (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hSkj)).trans (hv_anti hj)
  have hΦ_ne_bot : ∀ y, Φ y ≠ ⊥ := fun y ↦ ne_of_gt ((EReal.bot_lt_coe m).trans_le (hm y))
  have hbar_min : ∀ y : Y, Φ yBar + (ψ yBar : EReal) ≤ Φ y + (ψ y : EReal) := by
    intro y
    have hβ0 : Tendsto β atTop (𝓝 0) := by
      simpa [β] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8)
        (by norm_num)).const_mul ε
    have h := ereal_add_tendsto_le (hΦ_ne_bot y) (hS_tend yBar)
      (by simpa using hβ0.const_add (ψ y)) fun k ↦ by
        rw [EReal.coe_add, ← add_assoc]
        exact (hbar_le k).trans (((st k).2.2.2.2 y).trans
          (add_le_add (add_le_add le_rfl (EReal.coe_le_coe_iff.2 (hS_le_ψ k y))) le_rfl))
    simpa using h
  have hbar_y₀ : Φ yBar + (ψ yBar : EReal) ≤ Φ y₀ := by
    simpa using ereal_add_tendsto_le (hΦ_ne_bot y₀) (hS_tend yBar)
      (tendsto_const_nhds (x := (0 : ℝ))) fun k ↦ by simpa using (hbar_le k).trans (st k).2.2.2.1
  have hΦ_bar_le : Φ yBar ≤ Φ y₀ :=
    (le_add_of_nonneg_right (EReal.coe_nonneg.2 (tsum_nonneg fun _ ↦ by positivity))).trans hbar_y₀
  have hw_term_bound : ∀ k, ‖δ k • (yBar - v k)‖ ≤ (4 * ε / lam) * (1 / 4 : ℝ) ^ k := by
    intro k
    rw [norm_smul, Real.norm_of_nonneg (hδ_pos k).le]
    dsimp [δ]
    have hpow : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = (1 / 4 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    calc (4 * ε / lam ^ 2) * (1 / 2 : ℝ) ^ k * ‖yBar - v k‖
        ≤ (4 * ε / lam ^ 2) * (1 / 2 : ℝ) ^ k * (lam * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left (hN_tail k) (by positivity)
      _ = (4 * ε / lam) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by
          field_simp [hlam.ne']
      _ = (4 * ε / lam) * (1 / 4 : ℝ) ^ k := by rw [hpow]
  have hw_geo : Summable fun k : ℕ ↦ (4 * ε / lam) * (1 / 4 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left _
  have hw_norm_sum : Summable fun k ↦ ‖δ k • (yBar - v k)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hw_term_bound hw_geo
  have hw_sum : Summable fun k ↦ δ k • (yBar - v k) :=
    Summable.of_norm hw_norm_sum
  let w : Y := (2 : ℝ) • ∑' k, δ k • (yBar - v k)
  have hw_norm : ‖w‖ ≤ (32 * ε) / (3 * lam) := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have htsum : (∑' k : ℕ, (4 * ε / lam) * (1 / 4 : ℝ) ^ k) = (16 * ε) / (3 * lam) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      field_simp [hlam.ne']
      ring
    have hle := (norm_tsum_le_tsum_norm hw_norm_sum).trans
      (hw_norm_sum.tsum_le_tsum hw_term_bound hw_geo)
    rw [htsum] at hle
    calc 2 * ‖∑' k, δ k • (yBar - v k)‖ ≤ 2 * ((16 * ε) / (3 * lam)) :=
          mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = (32 * ε) / (3 * lam) := by ring
  have hδ_tsum : ∑' k, δ k = 8 * ε / lam ^ 2 := by
    dsimp [δ]
    rw [tsum_mul_left, tsum_geometric_two]
    ring
  have hψ_expand : ∀ y : Y,
      ψ y = ψ yBar + inner ℝ w (y - yBar) + (8 * ε / lam ^ 2) * ‖y - yBar‖ ^ 2 := by
    intro y
    have hterm : ∀ k, δ k * ‖y - v k‖ ^ 2 =
        δ k * ‖yBar - v k‖ ^ 2 +
          inner ℝ ((2 : ℝ) • (δ k • (yBar - v k))) (y - yBar) +
          δ k * ‖y - yBar‖ ^ 2 := by
      intro k
      have hrew : y - v k = (yBar - v k) + (y - yBar) := by abel
      rw [hrew, norm_add_sq_real, real_inner_smul_left, real_inner_smul_left]
      ring
    let L_y : Y →L[ℝ] ℝ := innerSL ℝ (y - yBar)
    have hL_apply : ∀ z : Y, L_y z = inner ℝ (y - yBar) z := fun _ ↦ rfl
    have hsum1 : Summable fun k ↦ inner ℝ ((2 : ℝ) • (δ k • (yBar - v k))) (y - yBar) := by
      have hs := (L_y.hasSum (hw_sum.const_smul (2 : ℝ)).hasSum).summable
      refine hs.congr fun k ↦ ?_
      rw [hL_apply, real_inner_comm]
    have hsum2 : Summable fun k ↦ δ k * ‖y - yBar‖ ^ 2 :=
      ((summable_geometric_two.mul_left (4 * ε / lam ^ 2)).mul_right _)
    have htsum_inner :
        (∑' k, inner ℝ ((2 : ℝ) • (δ k • (yBar - v k))) (y - yBar)) = inner ℝ w (y - yBar) := by
      have hm := L_y.map_tsum (hw_sum.const_smul (2 : ℝ))
      have hcongr : (∑' k, L_y ((2 : ℝ) • (δ k • (yBar - v k)))) =
          ∑' k, inner ℝ ((2 : ℝ) • (δ k • (yBar - v k))) (y - yBar) :=
        tsum_congr fun k ↦ by rw [hL_apply, real_inner_comm]
      rw [← hcongr, ← hm, hL_apply, real_inner_comm]
      dsimp [w]
      rw [hw_sum.tsum_const_smul (2 : ℝ)]
    have htsum_quad : (∑' k, δ k * ‖y - yBar‖ ^ 2) = (8 * ε / lam ^ 2) * ‖y - yBar‖ ^ 2 := by
      rw [tsum_mul_right, hδ_tsum]
    dsimp [ψ]
    simp_rw [hterm]
    rw [((hψ_sum yBar).add hsum1).tsum_add hsum2, (hψ_sum yBar).tsum_add hsum1,
      htsum_inner, htsum_quad]
  refine ⟨yBar, w, by simpa [v, st] using hN_tail 0, hw_norm, hΦ_bar_le, fun y ↦ ?_⟩
  have hm := hbar_min y
  rw [hψ_expand y] at hm
  cases hΦy : Φ y with
  | top => rw [EReal.top_add_coe]; exact le_top
  | bot =>
    have hbot := hm
    rw [hΦy, EReal.bot_add] at hbot
    have hgt : (⊥ : EReal) < Φ yBar + (ψ yBar : EReal) := by
      have h1 : ((m + ψ yBar : ℝ) : EReal) ≤ Φ yBar + (ψ yBar : EReal) := by
        rw [EReal.coe_add]
        exact add_le_add ((by assumption : ∀ z, ((m : ℝ) : EReal) ≤ Φ z) yBar) le_rfl
      exact (EReal.bot_lt_coe _).trans_le h1
    exact absurd hbot (not_le_of_gt hgt)
  | coe ry =>
    cases hΦb : Φ yBar with
    | bot => exact bot_le
    | top =>
      rw [hΦb, EReal.top_add_coe] at hbar_y₀
      exact absurd (hbar_y₀.trans_lt (lt_top_iff_ne_top.2 hy₀_top)) (not_lt_of_ge le_top)
    | coe rb =>
      rw [hΦy, hΦb] at hm
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

/-- **Proximal fuzzy sum rule** (Lemma 1, `APM_Hv9.tex:204-212`; Mordukhovich 2006,
Theorem 2.33): in a real Hilbert space `X`, if `f₁ : X → EReal` is lower semicontinuous and finite
at `xBar`, `f₂ : X → ℝ` is Lipschitz continuous in a neighborhood of `xBar`, and
`xStar ∈ ∂_P(f₁ + f₂)(xBar)`, then for every `ε > 0` there exist `x₁, x₂ ∈ Metric.ball xBar ε` and
`v₁ ∈ ∂_P f₁(x₁)`, `v₂ ∈ ∂_P f₂(x₂)` with `|(f₁ x₁).toReal - (f₁ xBar).toReal| < ε`,
`|f₂ x₂ - f₂ xBar| < ε`, and `‖xStar - (v₁ + v₂)‖ < ε`. -/
theorem proximalSubdiff_fuzzy_sum_rule
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {xBar : X}
    {f₁ : X → EReal} (hf₁_lsc : LowerSemicontinuous f₁)
    (hf₁_bot : f₁ xBar ≠ ⊥) (hf₁_top : f₁ xBar ≠ ⊤)
    {f₂ : X → ℝ} {L r₀ : ℝ} (hL : 0 ≤ L) (hr₀ : 0 < r₀)
    (hf₂_lip : ∀ u ∈ Metric.closedBall xBar r₀, ∀ v ∈ Metric.closedBall xBar r₀,
      |f₂ u - f₂ v| ≤ L * ‖u - v‖)
    {xStar : X}
    (hxStar : xStar ∈ proximalSubdiff (fun z ↦ f₁ z + (f₂ z : EReal)) xBar)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (x₁ x₂ v₁ v₂ : X),
      x₁ ∈ Metric.ball xBar ε ∧ x₂ ∈ Metric.ball xBar ε ∧
      |(f₁ x₁).toReal - (f₁ xBar).toReal| < ε ∧ |f₂ x₂ - f₂ xBar| < ε ∧
      v₁ ∈ proximalSubdiff f₁ x₁ ∧
      v₂ ∈ proximalSubdiff (fun z ↦ (f₂ z : EReal)) x₂ ∧
      ‖xStar - (v₁ + v₂)‖ < ε := by
  obtain ⟨_, _, σ, δ₀, hσ, hδ₀, hprox⟩ := hxStar
  set r₁ : ℝ := (f₁ xBar).toReal
  have hr₁ : (r₁ : EReal) = f₁ xBar := EReal.coe_toReal hf₁_top hf₁_bot
  have h1_lt : ((r₁ - 1 : ℝ) : EReal) < f₁ xBar := by
    rw [← hr₁, EReal.coe_lt_coe_iff]; linarith
  obtain ⟨δ₁, hδ₁, hball₁⟩ :=
    Metric.mem_nhds_iff.1 ((hf₁_lsc.isOpen_preimage (r₁ - 1)).mem_nhds h1_lt)
  set r : ℝ := min (min r₀ (δ₀ / 2)) (min (δ₁ / 2) 1)
  have hr_pos : 0 < r :=
    lt_min (lt_min hr₀ (half_pos hδ₀)) (lt_min (half_pos hδ₁) zero_lt_one)
  have hr_le_r₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr_lt_δ₀ : r < δ₀ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ₀)
  have hr_lt_δ₁ : r < δ₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁)
  have hp1 : Continuous (fun p : WithLp 2 (X × X) ↦ (WithLp.ofLp p).1) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
      simpa [dist_eq_norm] using WithLp.norm_fst_le (x := p - q)).continuous
  have hp2 : Continuous (fun p : WithLp 2 (X × X) ↦ (WithLp.ofLp p).2) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
      simpa [dist_eq_norm] using WithLp.norm_snd_le (x := p - q)).continuous
  let B : Set (WithLp 2 (X × X)) :=
    {p | (WithLp.ofLp p).1 ∈ Metric.closedBall xBar r ∧
      (WithLp.ofLp p).2 ∈ Metric.closedBall xBar r}
  have hB_closed : IsClosed B :=
    (Metric.isClosed_closedBall.preimage hp1).inter (Metric.isClosed_closedBall.preimage hp2)
  have hf₁_bdd : ∀ u ∈ Metric.closedBall xBar r, ((r₁ - 1 : ℝ) : EReal) ≤ f₁ u := by
    intro u hu
    rw [Metric.mem_closedBall] at hu
    have hmem : u ∈ f₁ ⁻¹' Set.Ioi (r₁ - 1) :=
      hball₁ (Metric.mem_ball.2 (hu.trans_lt hr_lt_δ₁))
    exact hmem.le
  let f₂_ext : X → ℝ := fun x ↦
    sInf ((fun u ↦ f₂ u + L * ‖x - u‖) '' Metric.closedBall xBar r)
  have hf₂_ext_bdd : ∀ x : X,
      BddBelow ((fun u ↦ f₂ u + L * ‖x - u‖) '' Metric.closedBall xBar r) := by
    intro x
    refine ⟨f₂ xBar - L * r, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hu_r : ‖u - xBar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hlip := hf₂_lip u (Metric.closedBall_subset_closedBall hr_le_r₀ hu) xBar
      (Metric.mem_closedBall_self hr₀.le)
    have h1 : L * ‖u - xBar‖ ≤ L * r := mul_le_mul_of_nonneg_left hu_r hL
    have h2 : 0 ≤ L * ‖x - u‖ := by positivity
    linarith [neg_abs_le (f₂ u - f₂ xBar)]
  have hf₂_ext_eq : ∀ x ∈ Metric.closedBall xBar r, f₂_ext x = f₂ x := by
    intro x hx
    refine le_antisymm ?_ ?_
    · have hle := csInf_le (hf₂_ext_bdd x) ⟨x, hx, rfl⟩
      simpa using hle
    · refine le_csInf ⟨f₂ xBar + L * ‖x - xBar‖, xBar,
        Metric.mem_closedBall_self hr_pos.le, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      have hlip := hf₂_lip x (Metric.closedBall_subset_closedBall hr_le_r₀ hx) u
        (Metric.closedBall_subset_closedBall hr_le_r₀ hu)
      linarith [le_abs_self (f₂ x - f₂ u)]
  have hf₂_ext_cont : Continuous f₂_ext := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ ?_).continuous
    rw [Real.coe_toNNReal L hL, Real.dist_eq, abs_le]
    have hxy : ∀ a b : X, f₂_ext a - f₂_ext b ≤ L * ‖a - b‖ := by
      intro a b
      have hle : f₂_ext a ≤ f₂_ext b + L * ‖a - b‖ := by
        rw [← sub_le_iff_le_add]
        refine le_csInf ⟨f₂ xBar + L * ‖b - xBar‖, xBar,
          Metric.mem_closedBall_self hr_pos.le, rfl⟩ ?_
        rintro _ ⟨u, hu, rfl⟩
        have h1 : f₂_ext a ≤ f₂ u + L * ‖a - u‖ := csInf_le (hf₂_ext_bdd a) ⟨u, hu, rfl⟩
        have h2 : ‖a - u‖ ≤ ‖a - b‖ + ‖b - u‖ := by
          have := norm_add_le (a - b) (b - u)
          rwa [sub_add_sub_cancel] at this
        have h3 : L * ‖a - u‖ ≤ L * (‖a - b‖ + ‖b - u‖) := mul_le_mul_of_nonneg_left h2 hL
        linarith
      linarith
    rw [dist_eq_norm]
    exact ⟨by have := hxy y x; rw [norm_sub_rev] at this; linarith, hxy x y⟩
  let M : ℝ := |f₂ xBar| + L * r + ‖xStar‖ * r + (σ + 1) * r ^ 2 + r ^ 2
  set C_lip : ℝ := ‖xStar‖ + 2 * (σ + 1) + L + 2 + 1
  have hC_pos : 0 < C_lip := by dsimp [C_lip]; positivity
  set lam : ℝ := min (r / 4) (min (ε / 4) (ε / (4 * C_lip)))
  have hlam_pos : 0 < lam :=
    lt_min (by positivity) (lt_min (by positivity) (div_pos hε (by positivity)))
  have hlam_le_r : lam ≤ r / 4 := min_le_left _ _
  have hlam_le_C : lam ≤ ε / (4 * C_lip) := (min_le_right _ _).trans (min_le_right _ _)
  have hex_k : ∃ k : ℕ, 0 < (k : ℝ) ∧
      (L + ‖xStar‖ + 2 * (σ + 1) * r + 2 * r) ^ 2 / (4 * (k : ℝ)) ≤
        min (ε / 4) ((3 * lam * ε) / 256) := by
    set A : ℝ := (L + ‖xStar‖ + 2 * (σ + 1) * r + 2 * r) ^ 2 + 1
    set B_bound : ℝ := min (ε / 4) ((3 * lam * ε) / 256)
    have hB_pos : 0 < B_bound := lt_min (by positivity) (by positivity)
    obtain ⟨k, hk⟩ := exists_nat_gt (A / (4 * B_bound))
    have hk_pos : 0 < (k : ℝ) := lt_trans (div_pos (by dsimp [A]; positivity) (by positivity)) hk
    refine ⟨k, hk_pos, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have h1 : A / (4 * B_bound) * (4 * B_bound) < (k : ℝ) * (4 * B_bound) :=
      mul_lt_mul_of_pos_right hk (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at h1
    have hA : (L + ‖xStar‖ + 2 * (σ + 1) * r + 2 * r) ^ 2 ≤ A := by dsimp [A]; linarith
    linarith
  obtain ⟨k, hk_pos, hk_bound⟩ := hex_k
  set ε₀ : ℝ := min (ε / 4) ((3 * lam * ε) / 256)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  let Φ : WithLp 2 (X × X) → EReal := fun p ↦
    by classical exact if p ∈ B then fuzzyObj f₁ f₂ xStar xBar σ k p else ⊤
  have hΦ_lsc : LowerSemicontinuous Φ := by
    classical
    refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c ↦ ?_
    let g_ext : WithLp 2 (X × X) → ℝ := fun p ↦
      f₂_ext (WithLp.ofLp p).2 - inner ℝ xStar ((WithLp.ofLp p).1 - xBar) +
        (σ + 1) * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 +
        ‖(WithLp.ofLp p).2 - xBar‖ ^ 2 +
        (k : ℝ) * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ ^ 2
    have hg_cont : Continuous g_ext := by
      have hf₂_comp : Continuous (fun p : WithLp 2 (X × X) ↦ f₂_ext (WithLp.ofLp p).2) :=
        hf₂_ext_cont.comp hp2
      fun_prop
    have hf₁_comp : LowerSemicontinuous (fun p : WithLp 2 (X × X) ↦ f₁ (WithLp.ofLp p).1) :=
      hf₁_lsc.comp hp1
    let Ψ_ext : WithLp 2 (X × X) → EReal := fun p ↦
      f₁ (WithLp.ofLp p).1 + (g_ext p : EReal)
    have hΨ_lsc : LowerSemicontinuous Ψ_ext := by
      intro p d hd
      change f₁ (WithLp.ofLp p).1 + (g_ext p : EReal) > d at hd
      change ∀ᶠ q in 𝓝 p, f₁ (WithLp.ofLp q).1 + (g_ext q : EReal) > d
      cases hf₁p : f₁ (WithLp.ofLp p).1 with
      | bot =>
        rw [hf₁p, EReal.bot_add] at hd
        exact absurd hd (not_lt_of_ge bot_le)
      | top =>
        have hopen_g : {q | g_ext q > g_ext p - 1} ∈ 𝓝 p :=
          (isOpen_lt continuous_const hg_cont).mem_nhds (sub_lt_self (g_ext p) zero_lt_one)
        have hopen_f :
            {q | f₁ (WithLp.ofLp q).1 > ((d.toReal + |g_ext p| + 2 : ℝ) : EReal)} ∈ 𝓝 p :=
          (hf₁_comp.isOpen_preimage _).mem_nhds
            (by rw [Set.mem_preimage, Set.mem_Ioi, hf₁p]; exact EReal.coe_lt_top _)
        filter_upwards [hopen_g, hopen_f] with q hgq hfq
        cases hd_val : d with
        | bot =>
          exact (EReal.bot_lt_coe (d.toReal + |g_ext p| + 2 + (g_ext p - 1))).trans
            (by rw [EReal.coe_add]; exact EReal.add_lt_add hfq (EReal.coe_lt_coe_iff.2 hgq))
        | top =>
          rw [hf₁p, EReal.top_add_coe, hd_val] at hd
          exact absurd hd (lt_irrefl _)
        | coe rd =>
          have hrd : rd = d.toReal := by rw [hd_val]; rfl
          have h1 : ((rd + 1 : ℝ) : EReal) < f₁ (WithLp.ofLp q).1 + (g_ext q : EReal) := by
            have h2 : ((rd + 1 : ℝ) : EReal) ≤
                ((d.toReal + |g_ext p| + 2 : ℝ) : EReal) + ((g_ext p - 1 : ℝ) : EReal) := by
              rw [← EReal.coe_add, EReal.coe_le_coe_iff]
              linarith [neg_abs_le (g_ext p)]
            exact h2.trans_lt (EReal.add_lt_add hfq (EReal.coe_lt_coe_iff.2 hgq))
          exact (EReal.coe_lt_coe_iff.2 (by linarith)).trans h1
      | coe r₁p =>
        rw [hf₁p, ← EReal.coe_add] at hd
        cases hd_val : d with
        | bot =>
          have hopen_g : {q | g_ext q > g_ext p - 1} ∈ 𝓝 p :=
            (isOpen_lt continuous_const hg_cont).mem_nhds (sub_lt_self (g_ext p) zero_lt_one)
          have hopen_f :
              {q | f₁ (WithLp.ofLp q).1 > ((r₁p - 1 : ℝ) : EReal)} ∈ 𝓝 p :=
            (hf₁_comp.isOpen_preimage _).mem_nhds
              (by rw [Set.mem_preimage, Set.mem_Ioi, hf₁p, EReal.coe_lt_coe_iff]; linarith)
          filter_upwards [hopen_g, hopen_f] with q hgq hfq
          have hadd :
              ((r₁p - 1 + (g_ext p - 1) : ℝ) : EReal) <
                f₁ (WithLp.ofLp q).1 + (g_ext q : EReal) := by
            rw [EReal.coe_add]
            exact EReal.add_lt_add hfq (EReal.coe_lt_coe_iff.2 hgq)
          exact (EReal.bot_lt_coe _).trans hadd
        | top =>
          rw [hd_val] at hd
          exact absurd hd (not_lt_of_ge le_top)
        | coe rd =>
          rw [hd_val, gt_iff_lt, EReal.coe_lt_coe_iff] at hd
          set η : ℝ := (r₁p + g_ext p - rd) / 2
          have hη : 0 < η := by dsimp [η]; linarith
          have hopen_g : {q | g_ext q > g_ext p - η} ∈ 𝓝 p :=
            (isOpen_lt continuous_const hg_cont).mem_nhds (sub_lt_self (g_ext p) hη)
          have hopen_f :
              {q | f₁ (WithLp.ofLp q).1 > ((r₁p - η : ℝ) : EReal)} ∈ 𝓝 p :=
            (hf₁_comp.isOpen_preimage _).mem_nhds
              (by rw [Set.mem_preimage, Set.mem_Ioi, hf₁p, EReal.coe_lt_coe_iff]; linarith)
          filter_upwards [hopen_g, hopen_f] with q hgq hfq
          have h1 : ((rd : ℝ) : EReal) ≤ ((r₁p - η : ℝ) : EReal) + ((g_ext p - η : ℝ) : EReal) := by
            rw [← EReal.coe_add, EReal.coe_le_coe_iff]
            have hring : r₁p - η + (g_ext p - η) = rd := by
              dsimp [η]; ring
            linarith [hring]
          exact h1.trans_lt (EReal.add_lt_add hfq (EReal.coe_lt_coe_iff.2 hgq))
    cases hc_val : c with
    | top =>
      have huniv : Φ ⁻¹' Set.Iic (⊤ : EReal) = Set.univ := by
        ext p
        simp
      rw [huniv]
      exact isClosed_univ
    | bot =>
      have heq : Φ ⁻¹' Set.Iic (⊥ : EReal) = B ∩ (Ψ_ext ⁻¹' Set.Iic (⊥ : EReal)) := by
        ext p
        simp only [Φ, Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
        by_cases hp : p ∈ B
        · have hψ : Ψ_ext p = fuzzyObj f₁ f₂ xStar xBar σ k p := by
            dsimp [Ψ_ext, g_ext, fuzzyObj]
            rw [hf₂_ext_eq p.snd hp.2]
          simp [hp, hψ]
        · simp [hp]
      rw [heq]
      exact hB_closed.inter (hΨ_lsc.isClosed_preimage ⊥)
    | coe rc =>
      have heq : Φ ⁻¹' Set.Iic (rc : EReal) = B ∩ (Ψ_ext ⁻¹' Set.Iic (rc : EReal)) := by
        ext p
        simp only [Φ, Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff]
        by_cases hp : p ∈ B
        · have hψ : Ψ_ext p = fuzzyObj f₁ f₂ xStar xBar σ k p := by
            dsimp [Ψ_ext, g_ext, fuzzyObj]
            rw [hf₂_ext_eq p.snd hp.2]
          simp [hp, hψ]
        · simp [hp]
      rw [heq]
      exact hB_closed.inter (hΨ_lsc.isClosed_preimage (rc : EReal))
  have hΦ_bdd : ∀ p : WithLp 2 (X × X), ((r₁ - 1 - M : ℝ) : EReal) ≤ Φ p := by
    classical
    intro p
    dsimp [Φ]
    split_ifs with hp
    · dsimp [fuzzyObj]
      have hu := hf₁_bdd (WithLp.ofLp p).1 hp.1
      have hv_ball : ‖(WithLp.ofLp p).2 - xBar‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
      have hu_ball : ‖(WithLp.ofLp p).1 - xBar‖ ≤ r := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hp.1
      have hf₂_diff : |f₂ (WithLp.ofLp p).2 - f₂ xBar| ≤ L * r :=
        (hf₂_lip _ (Metric.closedBall_subset_closedBall hr_le_r₀ hp.2) _
          (Metric.mem_closedBall_self hr₀.le)).trans
          (mul_le_mul_of_nonneg_left hv_ball hL)
      have hf₂_lb : -|f₂ xBar| - L * r ≤ f₂ (WithLp.ofLp p).2 := by
        linarith [neg_abs_le (f₂ xBar), neg_abs_le (f₂ (WithLp.ofLp p).2 - f₂ xBar)]
      have hinner_ub : inner ℝ xStar ((WithLp.ofLp p).1 - xBar) ≤ ‖xStar‖ * r :=
        (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hu_ball (norm_nonneg _))
      have hk_nn : 0 ≤ (k : ℝ) * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ ^ 2 := by positivity
      have hσ_nn : 0 ≤ (σ + 1) * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 := by positivity
      have hv_nn : 0 ≤ ‖(WithLp.ofLp p).2 - xBar‖ ^ 2 := sq_nonneg _
      have hreal : -M ≤
          f₂ (WithLp.ofLp p).2 - inner ℝ xStar ((WithLp.ofLp p).1 - xBar) +
            (σ + 1) * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 +
            ‖(WithLp.ofLp p).2 - xBar‖ ^ 2 +
            (k : ℝ) * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ ^ 2 := by
        calc -M =
              (-|f₂ xBar| - L * r) + (-(‖xStar‖ * r)) + (-((σ + 1) * r ^ 2)) + (-(r ^ 2)) + 0 := by
              dsimp [M]; ring
          _ ≤ (f₂ (WithLp.ofLp p).2) + (-inner ℝ xStar ((WithLp.ofLp p).1 - xBar)) +
              ((σ + 1) * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2) +
              (‖(WithLp.ofLp p).2 - xBar‖ ^ 2) +
              ((k : ℝ) * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ ^ 2) :=
            add_le_add (add_le_add (add_le_add (add_le_add hf₂_lb (neg_le_neg hinner_ub))
              ((neg_nonpos_of_nonneg (by positivity)).trans hσ_nn))
              ((neg_nonpos_of_nonneg (sq_nonneg r)).trans hv_nn)) hk_nn
          _ = _ := by ring
      calc ((r₁ - 1 - M : ℝ) : EReal) = ((r₁ - 1 : ℝ) : EReal) + ((-M : ℝ) : EReal) := by
            rw [← EReal.coe_add]; ring_nf
        _ ≤ _ := add_le_add hu (EReal.coe_le_coe_iff.2 hreal)
    · exact le_top
  let y₀ : WithLp 2 (X × X) := WithLp.toLp 2 (xBar, xBar)
  have hy₀_mem : y₀ ∈ B :=
    ⟨Metric.mem_closedBall_self hr_pos.le, Metric.mem_closedBall_self hr_pos.le⟩
  have hy₀_eq : Φ y₀ = f₁ xBar + (f₂ xBar : EReal) := by
    classical
    simp [Φ, hy₀_mem, fuzzyObj, y₀]
  have hy₀_top : Φ y₀ ≠ ⊤ := by
    rw [hy₀_eq]
    exact EReal.add_ne_top hf₁_top (EReal.coe_ne_top _)
  have hΦ_min : ∀ p : WithLp 2 (X × X), Φ y₀ ≤ Φ p + (ε₀ : EReal) := by
    classical
    intro p
    dsimp [Φ]
    split_ifs with hp
    · have hy₀_val : fuzzyObj f₁ f₂ xStar xBar σ k y₀ = f₁ xBar + (f₂ xBar : EReal) := by
        simp [fuzzyObj, y₀]
      rw [hy₀_val]
      have hu_ball : (WithLp.ofLp p).1 ∈ Metric.ball xBar δ₀ := by
        have h1 : ‖(WithLp.ofLp p).1 - xBar‖ ≤ r := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hp.1
        rw [Metric.mem_ball, dist_eq_norm]
        exact h1.trans_lt hr_lt_δ₀
      have hpu := hprox (WithLp.ofLp p).1 hu_ball
      dsimp only at hpu
      have hf₂_uv : f₂ (WithLp.ofLp p).2 - f₂ (WithLp.ofLp p).1 ≥
          -L * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ := by
        have hlip : -(L * ‖(WithLp.ofLp p).2 - (WithLp.ofLp p).1‖) ≤
            -|f₂ (WithLp.ofLp p).2 - f₂ (WithLp.ofLp p).1| :=
          neg_le_neg (hf₂_lip (WithLp.ofLp p).2
            (Metric.closedBall_subset_closedBall hr_le_r₀ hp.2)
            (WithLp.ofLp p).1 (Metric.closedBall_subset_closedBall hr_le_r₀ hp.1))
        have h1 := hlip.trans (neg_abs_le (f₂ (WithLp.ofLp p).2 - f₂ (WithLp.ofLp p).1))
        rw [norm_sub_rev] at h1
        calc f₂ (WithLp.ofLp p).2 - f₂ (WithLp.ofLp p).1
            ≥ -(L * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖) := h1
          _ = -L * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ := by ring
      have hquad : -(L * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖) +
          ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 +
          (k : ℝ) * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ ^ 2 + ε₀ ≥ 0 := by
        have h1 : (L + ‖xStar‖ + 2 * (σ + 1) * r + 2 * r) ^ 2 / (4 * (k : ℝ)) ≤ ε₀ := hk_bound
        have hL_le : L ≤ L + ‖xStar‖ + 2 * (σ + 1) * r + 2 * r := by
          have hnn1 : 0 ≤ ‖xStar‖ := norm_nonneg xStar
          have hnn2 : 0 ≤ 2 * (σ + 1) * r := by positivity
          have hnn3 : 0 ≤ 2 * r := by positivity
          linarith
        have hL_sq : L ^ 2 ≤ (L + ‖xStar‖ + 2 * (σ + 1) * r + 2 * r) ^ 2 :=
          pow_le_pow_left₀ hL hL_le 2
        have hL_div : L ^ 2 / (4 * (k : ℝ)) ≤ ε₀ :=
          (div_le_div_of_nonneg_right hL_sq (by positivity)).trans h1
        have hsq : 0 ≤ ((Real.sqrt (k : ℝ)) * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ -
            L / (2 * Real.sqrt (k : ℝ))) ^ 2 := sq_nonneg _
        have hsqrt : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
        have hsqrt_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.2 hk_pos).ne'
        have hexp : ((Real.sqrt (k : ℝ)) * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ -
            L / (2 * Real.sqrt (k : ℝ))) ^ 2 =
            (k : ℝ) * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ ^ 2 -
              L * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ + L ^ 2 / (4 * (k : ℝ)) := by
          field_simp [hsqrt_ne]
          rw [hsqrt]
          ring
        have hsq1 : 0 ≤ ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 := sq_nonneg _
        linarith
      calc f₁ xBar + (f₂ xBar : EReal)
          = (f₁ xBar + (f₂ xBar : EReal) +
              ((inner ℝ xStar ((WithLp.ofLp p).1 - xBar) -
                σ * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 : ℝ) : EReal)) +
              ((-inner ℝ xStar ((WithLp.ofLp p).1 - xBar) +
                σ * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 : ℝ) : EReal) := by
            rw [add_assoc (f₁ xBar + (f₂ xBar : EReal)), ← EReal.coe_add]
            have hzero : (inner ℝ xStar ((WithLp.ofLp p).1 - xBar) -
                  σ * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2) +
                (-inner ℝ xStar ((WithLp.ofLp p).1 - xBar) +
                  σ * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2) = 0 := by ring
            rw [hzero, EReal.coe_zero, add_zero]
        _ ≤ (f₁ (WithLp.ofLp p).1 + (f₂ (WithLp.ofLp p).1 : EReal)) +
              ((-inner ℝ xStar ((WithLp.ofLp p).1 - xBar) +
                σ * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 : ℝ) : EReal) :=
            add_le_add hpu le_rfl
        _ ≤ (f₁ (WithLp.ofLp p).1 + (f₂ (WithLp.ofLp p).1 : EReal)) +
              ((-inner ℝ xStar ((WithLp.ofLp p).1 - xBar) +
                σ * ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 : ℝ) : EReal) +
              (((f₂ (WithLp.ofLp p).2 - f₂ (WithLp.ofLp p).1 +
                ‖(WithLp.ofLp p).1 - xBar‖ ^ 2 +
                ‖(WithLp.ofLp p).2 - xBar‖ ^ 2 +
                (k : ℝ) * ‖(WithLp.ofLp p).1 - (WithLp.ofLp p).2‖ ^ 2 + ε₀ : ℝ) : EReal)) := by
            refine le_add_of_nonneg_right (EReal.coe_nonneg.2 ?_)
            linarith [sq_nonneg ‖(WithLp.ofLp p).2 - xBar‖]
        _ = fuzzyObj f₁ f₂ xStar xBar σ k p + (ε₀ : EReal) := by
            change f₁ (WithLp.ofLp p).1 + _ + _ + _ = f₁ (WithLp.ofLp p).1 + _ + _
            rw [add_assoc (f₁ (WithLp.ofLp p).1), add_assoc (f₁ (WithLp.ofLp p).1),
              add_assoc (f₁ (WithLp.ofLp p).1),
              ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
            congr 2
            ring
    · simp
  obtain ⟨pBar, w, hpBar_dist, hw_norm, hpBar_le, hpBar_min⟩ :=
    exists_hilbert_quadratic_min hΦ_lsc hΦ_bdd hε₀_pos hlam_pos hy₀_top hΦ_min
  have hpBar_mem : pBar ∈ B := by
    by_contra hnot
    classical
    have htop : Φ pBar = ⊤ := by simp [Φ, hnot]
    rw [htop, top_le_iff] at hpBar_le
    exact hy₀_top hpBar_le
  set x₁ : X := (WithLp.ofLp pBar).1
  set x₂ : X := (WithLp.ofLp pBar).2
  set w₁ : X := (WithLp.ofLp w).1
  set w₂ : X := (WithLp.ofLp w).2
  have hx₁_dist : ‖x₁ - xBar‖ ≤ lam :=
    (WithLp.norm_fst_le (x := pBar - y₀)).trans hpBar_dist
  have hx₂_dist : ‖x₂ - xBar‖ ≤ lam :=
    (WithLp.norm_snd_le (x := pBar - y₀)).trans hpBar_dist
  have hw₁_lt : ‖w₁‖ ≤ ε / 8 := by
    refine ((WithLp.norm_fst_le (x := w)).trans hw_norm).trans ?_
    have hε₀_le : ε₀ ≤ (3 * lam * ε) / 256 := min_le_right _ _
    calc 32 * ε₀ / (3 * lam) ≤ 32 * ((3 * lam * ε) / 256) / (3 * lam) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hε₀_le (by norm_num)) (by positivity)
      _ = ε / 8 := by field_simp [hlam_pos.ne']; ring
  have hw₂_lt : ‖w₂‖ ≤ ε / 8 := by
    refine ((WithLp.norm_snd_le (x := w)).trans hw_norm).trans ?_
    have hε₀_le : ε₀ ≤ (3 * lam * ε) / 256 := min_le_right _ _
    calc 32 * ε₀ / (3 * lam) ≤ 32 * ((3 * lam * ε) / 256) / (3 * lam) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hε₀_le (by norm_num)) (by positivity)
      _ = ε / 8 := by field_simp [hlam_pos.ne']; ring
  have hlam_eps : lam ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hx₁_ball : x₁ ∈ Metric.ball xBar ε :=
    Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith)
  have hx₂_ball : x₂ ∈ Metric.ball xBar ε :=
    Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith)
  have hf₂_x₂_le : |f₂ x₂ - f₂ xBar| ≤ ε / 4 := by
    have hlip := hf₂_lip x₂ (Metric.closedBall_subset_closedBall hr_le_r₀ hpBar_mem.2) xBar
      (Metric.mem_closedBall_self hr₀.le)
    have h1 : L * ‖x₂ - xBar‖ ≤ L * lam := mul_le_mul_of_nonneg_left hx₂_dist hL
    have h2 : L ≤ C_lip := by dsimp [C_lip]; linarith [norm_nonneg xStar, hσ]
    have h3 : L * lam ≤ C_lip * lam := mul_le_mul_of_nonneg_right h2 hlam_pos.le
    have h4 : C_lip * lam ≤ ε / 4 := by
      calc C_lip * lam ≤ C_lip * (ε / (4 * C_lip)) :=
            mul_le_mul_of_nonneg_left hlam_le_C hC_pos.le
        _ = ε / 4 := by field_simp [hC_pos.ne']
    linarith
  have hf₂_x₂ : |f₂ x₂ - f₂ xBar| < ε := by linarith
  have hpBar_val : Φ pBar = fuzzyObj f₁ f₂ xStar xBar σ k pBar := by
    classical simp [Φ, hpBar_mem]
  have hf₁_x₁_ne_top : f₁ x₁ ≠ ⊤ := by
    intro htop
    have : Φ pBar = ⊤ := by
      rw [hpBar_val]
      change f₁ x₁ + _ = ⊤
      rw [htop, EReal.top_add_coe]
    rw [this, top_le_iff] at hpBar_le
    exact hy₀_top hpBar_le
  have hf₁_x₁_ne_bot : f₁ x₁ ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe (r₁ - 1)).trans_le (hf₁_bdd x₁ hpBar_mem.1))
  have hf₁_x₁ : |(f₁ x₁).toReal - (f₁ xBar).toReal| < ε := by
    have hle := hpBar_le
    rw [hpBar_val, hy₀_eq] at hle
    change f₁ x₁ + _ ≤ f₁ xBar + (f₂ xBar : EReal) at hle
    rw [← EReal.coe_toReal hf₁_x₁_ne_top hf₁_x₁_ne_bot,
      ← EReal.coe_toReal hf₁_top hf₁_bot,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    have hinner : -inner ℝ xStar (x₁ - xBar) ≥ -(‖xStar‖ * lam) := by
      have := (real_inner_le_norm xStar (x₁ - xBar)).trans
        (mul_le_mul_of_nonneg_left hx₁_dist (norm_nonneg _))
      linarith
    have hupper : (f₁ x₁).toReal - (f₁ xBar).toReal ≤
        |f₂ x₂ - f₂ xBar| + ‖xStar‖ * lam := by
      have := neg_abs_le (f₂ x₂ - f₂ xBar)
      linarith [show 0 ≤ (σ + 1) * ‖x₁ - xBar‖ ^ 2 by positivity,
        show 0 ≤ ‖x₂ - xBar‖ ^ 2 by positivity,
        show 0 ≤ (k : ℝ) * ‖x₁ - x₂‖ ^ 2 by positivity]
    have hx₁_in_δ₀ : x₁ ∈ Metric.ball xBar δ₀ :=
      Metric.mem_ball.2 (by rw [dist_eq_norm]; linarith)
    have hprox_x₁ := hprox x₁ hx₁_in_δ₀
    dsimp only at hprox_x₁
    rw [← EReal.coe_toReal hf₁_top hf₁_bot, ← EReal.coe_toReal hf₁_x₁_ne_top hf₁_x₁_ne_bot,
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hprox_x₁
    have hlip₁ : |f₂ x₁ - f₂ xBar| ≤ L * lam :=
      (hf₂_lip x₁ (Metric.closedBall_subset_closedBall hr_le_r₀ hpBar_mem.1) xBar
        (Metric.mem_closedBall_self hr₀.le)).trans
        (mul_le_mul_of_nonneg_left hx₁_dist hL)
    have hlower : (f₁ xBar).toReal - (f₁ x₁).toReal ≤
        L * lam + ‖xStar‖ * lam + σ * lam ^ 2 := by
      have h1 : f₂ x₁ - f₂ xBar ≤ L * lam := (le_abs_self _).trans hlip₁
      have h2 : -inner ℝ xStar (x₁ - xBar) ≤ ‖xStar‖ * lam := by
        have := (real_inner_le_norm (-xStar) (x₁ - xBar)).trans
          (mul_le_mul_of_nonneg_left hx₁_dist (norm_nonneg _))
        simpa using this
      have h3 : σ * ‖x₁ - xBar‖ ^ 2 ≤ σ * lam ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx₁_dist 2) hσ
      linarith
    have hClam : C_lip * lam ≤ ε / 4 := by
      calc C_lip * lam ≤ C_lip * (ε / (4 * C_lip)) :=
            mul_le_mul_of_nonneg_left hlam_le_C hC_pos.le
        _ = ε / 4 := by field_simp [hC_pos.ne']
    have hσlam : σ * lam ^ 2 ≤ C_lip * lam := by
      have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have hlam1 : lam ≤ 1 := hlam_le_r.trans (by linarith)
      have hσ_le : σ ≤ C_lip := by dsimp [C_lip]; linarith [norm_nonneg xStar, hL]
      calc σ * lam ^ 2 = (σ * lam) * lam := by ring
        _ ≤ (C_lip * lam) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hσ_le hlam_pos.le) hlam1 hlam_pos.le
              (by positivity)
        _ = C_lip * lam := mul_one _
    have hLlam : L * lam ≤ C_lip * lam :=
      mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith [norm_nonneg xStar, hσ]) hlam_pos.le
    have hxlam : ‖xStar‖ * lam ≤ C_lip * lam :=
      mul_le_mul_of_nonneg_right (by dsimp [C_lip]; linarith [hL, hσ]) hlam_pos.le
    rw [abs_lt]
    constructor <;> linarith
  set C_q : ℝ := 8 * ε₀ / lam ^ 2
  have hC_q_nn : 0 ≤ C_q := by positivity
  set v₁ : X := xStar - w₁ - (2 * (σ + 1)) • (x₁ - xBar) - (2 * (k : ℝ)) • (x₁ - x₂)
  set v₂ : X := -w₂ - (2 : ℝ) • (x₂ - xBar) + (2 * (k : ℝ)) • (x₁ - x₂)
  have hv₁_mem : v₁ ∈ proximalSubdiff f₁ x₁ := by
    rw [mem_proximalSubdiff_iff]
    refine ⟨hf₁_x₁_ne_bot, hf₁_x₁_ne_top, σ + 1 + (k : ℝ) + C_q, r / 2,
      by positivity, half_pos hr_pos, fun u hu ↦ ?_⟩
    have hu_in_B : WithLp.toLp 2 (u, x₂) ∈ B := by
      refine ⟨Metric.mem_closedBall.2 ?_, hpBar_mem.2⟩
      dsimp only [WithLp.ofLp_toLp]
      rw [Metric.mem_ball, dist_eq_norm] at hu
      rw [dist_eq_norm]
      have := norm_add_le (u - x₁) (x₁ - xBar)
      rw [sub_add_sub_cancel] at this
      linarith
    have hm := hpBar_min (WithLp.toLp 2 (u, x₂))
    have hval_u : Φ (WithLp.toLp 2 (u, x₂)) =
        fuzzyObj f₁ f₂ xStar xBar σ k (WithLp.toLp 2 (u, x₂)) := by
      classical simp [Φ, hu_in_B]
    have hinner_p : inner ℝ w (WithLp.toLp 2 (u, x₂) - pBar) = inner ℝ w₁ (u - x₁) := by
      change inner ℝ w₁ (u - x₁) + inner ℝ w₂ (x₂ - x₂) = inner ℝ w₁ (u - x₁)
      simp
    have hnorm_p : ‖WithLp.toLp 2 (u, x₂) - pBar‖ ^ 2 = ‖u - x₁‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖u - x₁‖ ^ 2 + ‖x₂ - x₂‖ ^ 2 = ‖u - x₁‖ ^ 2
      simp
    rw [hpBar_val, hval_u, hinner_p, hnorm_p] at hm
    change f₁ x₁ + _ ≤ f₁ u + _ + _ at hm
    rw [add_assoc (f₁ u), ← EReal.coe_add] at hm
    have h_uxBar : ‖u - xBar‖ ^ 2 =
        ‖x₁ - xBar‖ ^ 2 + 2 * inner ℝ (x₁ - xBar) (u - x₁) + ‖u - x₁‖ ^ 2 := by
      have : u - xBar = (x₁ - xBar) + (u - x₁) := by abel
      rw [this, norm_add_sq_real]
    have h_ux₂ : ‖u - x₂‖ ^ 2 =
        ‖x₁ - x₂‖ ^ 2 + 2 * inner ℝ (x₁ - x₂) (u - x₁) + ‖u - x₁‖ ^ 2 := by
      have : u - x₂ = (x₁ - x₂) + (u - x₁) := by abel
      rw [this, norm_add_sq_real]
    have h_inner_xStar : inner ℝ xStar (u - xBar) =
        inner ℝ xStar (x₁ - xBar) + inner ℝ xStar (u - x₁) := by
      have : u - xBar = (x₁ - xBar) + (u - x₁) := by abel
      rw [this, inner_add_right]
    have h_v₁_inner : inner ℝ v₁ (u - x₁) =
        inner ℝ xStar (u - x₁) - inner ℝ w₁ (u - x₁) -
          2 * (σ + 1) * inner ℝ (x₁ - xBar) (u - x₁) -
          2 * (k : ℝ) * inner ℝ (x₁ - x₂) (u - x₁) := by
      dsimp [v₁]
      rw [inner_sub_left, inner_sub_left, inner_sub_left,
        real_inner_smul_left, real_inner_smul_left]
    have hr_x₁ : ((f₁ x₁).toReal : EReal) = f₁ x₁ := EReal.coe_toReal hf₁_x₁_ne_top hf₁_x₁_ne_bot
    cases hfu : f₁ u with
    | top => exact le_top
    | bot =>
      rw [← hr_x₁, hfu, ← EReal.coe_add, EReal.bot_add] at hm
      exact absurd hm (not_le_of_gt (EReal.bot_lt_coe _))
    | coe ru =>
      rw [← hr_x₁, hfu, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
      rw [← hr_x₁, ← EReal.coe_add, EReal.coe_le_coe_iff]
      rw [h_uxBar, h_ux₂, h_inner_xStar] at hm
      rw [h_v₁_inner]
      linarith
  have hv₂_mem : v₂ ∈ proximalSubdiff (fun z ↦ (f₂ z : EReal)) x₂ := by
    rw [mem_proximalSubdiff_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, 1 + (k : ℝ) + C_q, r / 2,
      by positivity, half_pos hr_pos, fun v hv ↦ ?_⟩
    have hv_in_B : WithLp.toLp 2 (x₁, v) ∈ B := by
      refine ⟨hpBar_mem.1, Metric.mem_closedBall.2 ?_⟩
      dsimp only [WithLp.ofLp_toLp]
      rw [Metric.mem_ball, dist_eq_norm] at hv
      rw [dist_eq_norm]
      have := norm_add_le (v - x₂) (x₂ - xBar)
      rw [sub_add_sub_cancel] at this
      linarith
    have hm := hpBar_min (WithLp.toLp 2 (x₁, v))
    have hval_v : Φ (WithLp.toLp 2 (x₁, v)) =
        fuzzyObj f₁ f₂ xStar xBar σ k (WithLp.toLp 2 (x₁, v)) := by
      classical simp [Φ, hv_in_B]
    have hinner_p : inner ℝ w (WithLp.toLp 2 (x₁, v) - pBar) = inner ℝ w₂ (v - x₂) := by
      change inner ℝ w₁ (x₁ - x₁) + inner ℝ w₂ (v - x₂) = inner ℝ w₂ (v - x₂)
      simp
    have hnorm_p : ‖WithLp.toLp 2 (x₁, v) - pBar‖ ^ 2 = ‖v - x₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖x₁ - x₁‖ ^ 2 + ‖v - x₂‖ ^ 2 = ‖v - x₂‖ ^ 2
      simp
    rw [hpBar_val, hval_v, hinner_p, hnorm_p] at hm
    change f₁ x₁ + _ ≤ f₁ x₁ + _ + _ at hm
    have hr_x₁ : ((f₁ x₁).toReal : EReal) = f₁ x₁ := EReal.coe_toReal hf₁_x₁_ne_top hf₁_x₁_ne_bot
    rw [← hr_x₁, add_assoc (((f₁ x₁).toReal : ℝ) : EReal), ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hm
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have h_vxBar : ‖v - xBar‖ ^ 2 =
        ‖x₂ - xBar‖ ^ 2 + 2 * inner ℝ (x₂ - xBar) (v - x₂) + ‖v - x₂‖ ^ 2 := by
      have : v - xBar = (x₂ - xBar) + (v - x₂) := by abel
      rw [this, norm_add_sq_real]
    have h_x₁v : ‖x₁ - v‖ ^ 2 =
        ‖x₁ - x₂‖ ^ 2 - 2 * inner ℝ (x₁ - x₂) (v - x₂) + ‖v - x₂‖ ^ 2 := by
      have : x₁ - v = (x₁ - x₂) - (v - x₂) := by abel
      rw [this, norm_sub_sq_real]
    have h_v₂_inner : inner ℝ v₂ (v - x₂) =
        -inner ℝ w₂ (v - x₂) - 2 * inner ℝ (x₂ - xBar) (v - x₂) +
          2 * (k : ℝ) * inner ℝ (x₁ - x₂) (v - x₂) := by
      dsimp [v₂]
      rw [inner_add_left, inner_sub_left, inner_neg_left,
        real_inner_smul_left, real_inner_smul_left]
    rw [h_vxBar, h_x₁v] at hm
    rw [h_v₂_inner]
    linarith
  have hdiff_eq : xStar - (v₁ + v₂) =
      w₁ + w₂ + (2 * (σ + 1)) • (x₁ - xBar) + (2 : ℝ) • (x₂ - xBar) := by
    dsimp [v₁, v₂]
    abel
  have hdiff_norm : ‖xStar - (v₁ + v₂)‖ < ε := by
    rw [hdiff_eq]
    have h1 := norm_add_le (w₁ + w₂ + (2 * (σ + 1)) • (x₁ - xBar)) ((2 : ℝ) • (x₂ - xBar))
    have h2 := norm_add_le (w₁ + w₂) ((2 * (σ + 1)) • (x₁ - xBar))
    have h3 := norm_add_le w₁ w₂
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at h1
    have hClam : C_lip * lam ≤ ε / 4 := by
      calc C_lip * lam ≤ C_lip * (ε / (4 * C_lip)) :=
            mul_le_mul_of_nonneg_left hlam_le_C hC_pos.le
        _ = ε / 4 := by field_simp [hC_pos.ne']
    have hσ_term : 2 * (σ + 1) * ‖x₁ - xBar‖ ≤ C_lip * lam := by
      have : 2 * (σ + 1) * ‖x₁ - xBar‖ ≤ 2 * (σ + 1) * lam :=
        mul_le_mul_of_nonneg_left hx₁_dist (by positivity)
      have h2C : 2 * (σ + 1) ≤ C_lip := by
        dsimp [C_lip]
        linarith [norm_nonneg xStar, hL, hσ]
      exact this.trans (mul_le_mul_of_nonneg_right h2C hlam_pos.le)
    have hx₂_term : 2 * ‖x₂ - xBar‖ ≤ C_lip * lam := by
      have : 2 * ‖x₂ - xBar‖ ≤ 2 * lam := mul_le_mul_of_nonneg_left hx₂_dist (by norm_num)
      have h2C : 2 ≤ C_lip := by
        dsimp [C_lip]
        linarith [norm_nonneg xStar, hL, hσ]
      exact this.trans (mul_le_mul_of_nonneg_right h2C hlam_pos.le)
    linarith
  exact ⟨x₁, x₂, v₁, v₂, hx₁_ball, hx₂_ball, hf₁_x₁, hf₂_x₂, hv₁_mem, hv₂_mem, hdiff_norm⟩

end FuzzySumRule

end Papers.arxiv_2008_06314
