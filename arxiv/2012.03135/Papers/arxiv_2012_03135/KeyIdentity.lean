module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masatoshi Noumi, Ayako Sano, "An infinite
   family of higher-order difference operators that commute with Ruijsenaars operators of type
   A", arXiv:2012.03135, https://arxiv.org/abs/2012.03135, DOI:
   https://doi.org/10.1007/s11005-021-01435-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03135.Defs

/-!
# Functional Key Identity for Hirota Functions and Frobenius Determinant Remark

This module formalizes Lemma 2.3 (, equation (2.14)
), its subset-indexed reformulation used in equations (2.11)--(2.13), and
Remark 2.4 (equations (2.17)--(2.22)) of Noumi and Sano (`arXiv:2012.03135`).

## Main declarations

* `Papers.arxiv_2012_03135.hirota_key_identity`: Lemma 2.3,
  establishing the meromorphic identity
  $$\sum_{I \subseteq \{1, \ldots, n\}} (-1)^{|I|} \frac{[|w| - |z| + |I|a]}{[|w| - |z|]}
    \left(\prod_{i \in I, j \notin I} \frac{[z_j - z_i + a]}{[z_j - z_i]}\right)
    \left(\prod_{i \in I, k} \frac{[w_k - z_i]}{[w_k - z_i + a]}\right) = 0$$
  for any entire Hirota function `f` (`Complex.IsHirotaEntire f`) and $n \ge 1$.
* `Papers.arxiv_2012_03135.hirota_key_identity_cleared`: cleared-denominator form of Lemma 2.3
  multiplying through by $[|w| - |z|]$, which removes the hypothesis $f(|w| - |z|) \ne 0$ by
  analytic continuation.
* `Papers.arxiv_2012_03135.hirota_key_identity_subset_cleared`: subset-indexed form over any
  nonempty $L \subseteq \mathrm{Fin}\,n$, used directly in the Section 2 proof of the Wronski
  recurrence (equations (2.11)--(2.13)).
* `Papers.arxiv_2012_03135.hirota_frobeniusMatrix_det_eq`,
  `Papers.arxiv_2012_03135.hirota_frobenius_shift_generating_eq`,
  `Papers.arxiv_2012_03135.hirota_frobenius_shift_eval_neg_one`,
  `Papers.arxiv_2012_03135.hirota_frobenius_entry_tendsto`,
  `Papers.arxiv_2012_03135.hirota_frobenius_lhs_tendsto_zero`,
  `Papers.arxiv_2012_03135.hirota_frobenius_limit_identity_from_frobenius`, and
  `Papers.arxiv_2012_03135.hirota_frobenius_limit_identity`: Remark 2.4's alternative derivation
  of Lemma 2.3 from Kajihara--Noumi's Frobenius determinant shift-generating formula and the
  $\lambda \to 0$ limit.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2012.03135`):
* Lines 521--575 (Section 2, equations (2.11)--(2.13)): subset reduction of the key identity.
* Lines 577--677: Lemma 2.3.
* Lines 681--778 (Remark 2.4, equations (2.17)--(2.22)): Frobenius determinant shift-generating
  identity, $u = -1$ specialization, entrywise $\lambda \to 0$ logarithmic-derivative limit, and
  deduction of Lemma 2.3 via $z_i \mapsto -z_i$, $\delta \mapsto a$.

## Formalization Notes

* Line 645 (equation (2.15), proof of Lemma 2.3): dummy index typo `[w_l - z_i + a]` in the
  denominator of $\prod_{i \in J, k \in \{1, \ldots, n-1\}} \frac{[w_k - z_i]}{[w_k - z_i + a]}$
  (should be `[w_k - z_i + a]`, matching Lemma 2.3 line 588).
* Lines 696, 725, 747, 772 (Remark 2.4, equations (2.17), (2.19), (2.20), (2.22)): product index
  written `i \in I; j \in \{1, \ldots, n\}` while the summand uses `w_k` (should be
  `k \in \{1, \ldots, n\}`). Formalized with `∏ k : Fin n`.
-/

public section

namespace Papers.arxiv_2012_03135

open Filter Topology Finset RuijsenaarsMacdonald
open scoped BigOperators

/-! ### 1. Lemma 2.3: Key functional identity for `Complex.IsHirotaEntire` -/

/-- **Lemma 2.3 (, equation (2.14) )** of
Noumi--Sano (`arXiv:2012.03135`): for any entire Hirota function `f`, any $n \ge 1$, tuples
$z, w : \mathrm{Fin}\,n \to \mathbb{C}$, and parameter $a \in \mathbb{C}$ away from the pole
divisors $[|w| - |z|] = 0$, $[z_j - z_i] = 0$ ($i \ne j$), and $[w_k - z_i + a] = 0$,
$$\sum_{I \subseteq \{1, \ldots, n\}} (-1)^{|I|} \frac{[|w| - |z| + |I|a]}{[|w| - |z|]}
  \left(\prod_{i \in I, j \notin I} \frac{[z_j - z_i + a]}{[z_j - z_i]}\right)
  \left(\prod_{i \in I, k} \frac{[w_k - z_i]}{[w_k - z_i + a]}\right) = 0.$$ -/
theorem hirota_key_identity {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (hn : 1 ≤ n) {z w : Fin n → ℂ} {a : ℂ}
    (hwz : f (∑ k, w k - ∑ i, z i) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z j - z i) ≠ 0)
    (hwza : ∀ i k : Fin n, f (w k - z i + a) ≠ 0) :
    ∑ I : Finset (Fin n),
      (-1 : ℂ) ^ I.card *
        (f (∑ k, w k - ∑ i, z i + (I.card : ℂ) * a) / f (∑ k, w k - ∑ i, z i)) *
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z j - z i + a) / f (z j - z i)) *
        (∏ i ∈ I, ∏ k : Fin n, f (w k - z i) / f (w k - z i + a)) = 0 := by
  let _ : EllipticDynamicalRMatrix.IsOddRiemannTheta f := hf.isOddRiemannTheta
  exact oddRiemannTheta_key_identity hn hf.differentiable hf.deriv_zero_ne_zero hwz hz hwza

/-- Cleared-denominator form of Lemma 2.3 multiplying equation (2.14) by $[|w| - |z|]$, valid
for **all** $w, z, a$ satisfying $[z_j - z_i] \ne 0$ ($i \ne j$) and $[w_k - z_i + a] \ne 0$
without needing $[|w| - |z|] \ne 0$ (as required when $[|I|\kappa + (|\lambda| - |I|)\delta]$
appears directly in the numerator of equation (2.11)). -/
theorem hirota_key_identity_cleared {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (hn : 1 ≤ n) {z w : Fin n → ℂ} {a : ℂ}
    (hz : ∀ i j : Fin n, i ≠ j → f (z j - z i) ≠ 0)
    (hwza : ∀ i k : Fin n, f (w k - z i + a) ≠ 0) :
    ∑ I : Finset (Fin n),
      (-1 : ℂ) ^ I.card *
        f (∑ k, w k - ∑ i, z i + (I.card : ℂ) * a) *
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z j - z i + a) / f (z j - z i)) *
        (∏ i ∈ I, ∏ k : Fin n, f (w k - z i) / f (w k - z i + a)) = 0 := by
  by_cases hwz : f (∑ k, w k - ∑ i, z i) ≠ 0
  · have hkey := hirota_key_identity hf hn hwz hz hwza
    have hmul := congrArg (fun v ↦ f (∑ k, w k - ∑ i, z i) * v) hkey
    simp only [mul_zero, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    field_simp [hwz]
  · push Not at hwz
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let S : ℂ := ∑ k, w k - ∑ i, z i
    let g : ℂ → ℂ := fun t ↦ f (S + (n : ℂ) * t)
    have hg0 : g 0 = 0 := by simpa [g, S] using hwz
    have hg_an : AnalyticAt ℂ g 0 :=
      (hf.differentiable.analyticAt _).comp
        (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
    have hg_ev_ne : ∀ᶠ t in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, g t ≠ 0 := by
      rcases hg_an.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
      · exfalso
        have hconn : IsPreconnected (Set.univ : Set ℂ) := isPreconnected_univ
        have han_on : AnalyticOnNhd ℂ g Set.univ := fun t _ ↦
          (hf.differentiable.analyticAt _).comp
            (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
        have hall := han_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn
          (Set.mem_univ 0) hzero
        obtain ⟨z₀, hz₀⟩ := hf.exists_ne_zero
        have ht₀ := hall (Set.mem_univ ((z₀ - S) / (n : ℂ)))
        dsimp only [g] at ht₀
        rw [mul_div_cancel₀ _ hn_ne, add_sub_cancel] at ht₀
        exact hz₀ ht₀
      · exact hne
    have hopen_wza : IsOpen {t : ℂ | ∀ i k : Fin n, f ((w k + t) - z i + a) ≠ 0} := by
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i ↦ ?_
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun k ↦ isOpen_ne_fun ?_ continuous_const
      exact hf.differentiable.continuous.comp
        (((continuous_const.add continuous_id).sub continuous_const).add continuous_const)
    have hev_wza : ∀ᶠ t in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ,
        ∀ i k : Fin n, f ((w k + t) - z i + a) ≠ 0 :=
      nhdsWithin_le_nhds (hopen_wza.mem_nhds fun i k ↦ by simpa using hwza i k)
    let F : ℂ → ℂ := fun t ↦
      ∑ I : Finset (Fin n),
        (-1 : ℂ) ^ I.card *
          f (∑ k, (w k + t) - ∑ i, z i + (I.card : ℂ) * a) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z j - z i + a) / f (z j - z i)) *
          (∏ i ∈ I, ∏ k : Fin n, f ((w k + t) - z i) / f ((w k + t) - z i + a))
    have hF_zero : F 0 =
        ∑ I : Finset (Fin n),
          (-1 : ℂ) ^ I.card *
            f (∑ k, w k - ∑ i, z i + (I.card : ℂ) * a) *
            (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z j - z i + a) / f (z j - z i)) *
            (∏ i ∈ I, ∏ k : Fin n, f (w k - z i) / f (w k - z i + a)) := by
      simp [F]
    rw [← hF_zero]
    have hF_cont : ContinuousAt F 0 := by
      refine tendsto_finsetSum _ fun I _ ↦
        (((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds).mul ?_)
      · exact hf.differentiable.continuous.continuousAt.comp
          ((((continuous_finsetSum Finset.univ fun k _ ↦
              continuous_const.add continuous_id).sub continuous_const).add
            continuous_const).continuousAt)
      · refine tendsto_finsetProd _ fun i _ ↦
          tendsto_finsetProd _ fun k _ ↦ ContinuousAt.div ?_ ?_ ?_
        · exact hf.differentiable.continuous.continuousAt.comp
            (((continuous_const.add continuous_id).sub continuous_const).continuousAt)
        · exact hf.differentiable.continuous.continuousAt.comp
            ((((continuous_const.add continuous_id).sub continuous_const).add
              continuous_const).continuousAt)
        · simpa using hwza i k
    have hev_F : ∀ᶠ t in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, F t = 0 := by
      filter_upwards [hg_ev_ne, hev_wza] with t htg ht_wza
      have hsum_t : ∑ k : Fin n, (w k + t) - ∑ i : Fin n, z i = S + (n : ℂ) * t := by
        dsimp only [S]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      have hwz_t : f (∑ k, (w k + t) - ∑ i, z i) ≠ 0 := by rwa [hsum_t]
      have hkey := hirota_key_identity hf hn (z := z) (w := fun k ↦ w k + t) (a := a)
        hwz_t hz ht_wza
      have hmul := congrArg (fun v ↦ f (∑ k, (w k + t) - ∑ i, z i) * v) hkey
      simp only [mul_zero, Finset.mul_sum] at hmul
      rw [← hmul]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      field_simp [hwz_t]
    exact tendsto_nhds_unique (hF_cont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hev_F.mono fun _ h ↦ h.symm))

/-- Subset-indexed cleared-denominator form of Lemma 2.3 over any nonempty subset
$L \subseteq \mathrm{Fin}\,n$, used directly in equations (2.11)--(2.13) of Section 2. -/
theorem hirota_key_identity_subset_cleared {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} {L : Finset (Fin n)} (hL : L.Nonempty) {z w : Fin n → ℂ} {a : ℂ}
    (hz : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → f (z j - z i) ≠ 0)
    (hwza : ∀ i ∈ L, ∀ k ∈ L, f (w k - z i + a) ≠ 0) :
    ∑ I ∈ L.powerset,
      (-1 : ℂ) ^ I.card *
        f ((∑ k ∈ L, w k - ∑ i ∈ L, z i) + (I.card : ℂ) * a) *
        (∏ i ∈ I, ∏ j ∈ L \ I, f (z j - z i + a) / f (z j - z i)) *
        (∏ i ∈ I, ∏ k ∈ L, f (w k - z i) / f (w k - z i + a)) = 0 := by
  classical
  let e : L ≃ Fin L.card := L.equivFin
  let emb : Fin L.card ↪ Fin n :=
    ⟨fun i ↦ (e.symm i).1, fun i₁ i₂ h ↦ e.symm.injective (Subtype.ext h)⟩
  have hemb_e : ∀ x (hxL : x ∈ L), emb (e ⟨x, hxL⟩) = x := fun x hxL ↦ by
    change (e.symm (e ⟨x, hxL⟩)).1 = x
    rw [Equiv.symm_apply_apply]
  have he_emb : ∀ i : Fin L.card, e ⟨emb i, (e.symm i).2⟩ = i := fun i ↦ by
    change e ⟨(e.symm i).1, (e.symm i).2⟩ = i
    rw [Subtype.coe_eta, Equiv.apply_symm_apply]
  have hcard_pos : 1 ≤ L.card := Finset.card_pos.mpr hL
  let z' : Fin L.card → ℂ := fun i ↦ z (emb i)
  let w' : Fin L.card → ℂ := fun k ↦ w (emb k)
  have hsum_z : ∑ i : Fin L.card, z' i = ∑ x ∈ L, z x := by
    symm
    exact Finset.sum_bij (fun x hx ↦ e ⟨x, hx⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ congrArg Subtype.val (e.injective h))
      (fun i _ ↦ ⟨emb i, (e.symm i).2, he_emb i⟩)
      (fun x hx ↦ by dsimp only [z']; rw [hemb_e x hx])
  have hsum_w : ∑ k : Fin L.card, w' k = ∑ x ∈ L, w x := by
    symm
    exact Finset.sum_bij (fun x hx ↦ e ⟨x, hx⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ congrArg Subtype.val (e.injective h))
      (fun k _ ↦ ⟨emb k, (e.symm k).2, he_emb k⟩)
      (fun x hx ↦ by dsimp only [w']; rw [hemb_e x hx])
  have hkey := hirota_key_identity_cleared hf hcard_pos (z := z') (w := w') (a := a)
    (fun i j hij ↦ hz (emb i) (e.symm i).2 (emb j) (e.symm j).2 fun h ↦ hij (emb.injective h))
    (fun i k ↦ hwza (emb i) (e.symm i).2 (emb k) (e.symm k).2)
  rw [← hkey]
  symm
  refine Finset.sum_bij (fun S _ ↦ S.map emb)
    (fun S _ ↦ Finset.mem_powerset.mpr fun x hx ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
      exact (e.symm i).2)
    (fun _ _ _ _ h ↦ Finset.map_injective emb h)
    (fun I hI ↦ by
      have hsub := Finset.mem_powerset.mp hI
      let S : Finset (Fin L.card) := Finset.univ.filter fun i ↦ emb i ∈ I
      have hmap : S.map emb = I := by
        ext x
        simp only [S, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi,
          fun hx ↦ ⟨e ⟨x, hsub hx⟩, by rwa [hemb_e], hemb_e x (hsub hx)⟩⟩
      exact ⟨S, Finset.mem_univ _, hmap⟩)
    (fun S _ ↦ ?_)
  rw [Finset.card_map, hsum_w, hsum_z]
  have hmem_map : ∀ i : Fin L.card, emb i ∈ S.map emb ↔ i ∈ S := fun i ↦ Finset.mem_map' emb
  have hp1 :
      (∏ i ∈ S, ∏ j ∈ Finset.univ \ S, f (z' j - z' i + a) / f (z' j - z' i)) =
        ∏ i ∈ S.map emb, ∏ j ∈ L \ S.map emb, f (z j - z i + a) / f (z j - z i) := by
    refine Finset.prod_bij (fun i _ ↦ emb i) (fun i hi ↦ (hmem_map i).mpr hi)
      (fun _ _ _ _ h ↦ emb.injective h)
      (fun x hx ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx; exact ⟨i, hi, rfl⟩)
      (fun i _ ↦ ?_)
    exact Finset.prod_bij (fun j _ ↦ emb j)
      (fun j hj ↦ Finset.mem_sdiff.mpr
        ⟨(e.symm j).2, fun hS ↦ (Finset.mem_sdiff.mp hj).2 ((hmem_map j).mp hS)⟩)
      (fun _ _ _ _ h ↦ emb.injective h)
      (fun y hy ↦ by
        rcases Finset.mem_sdiff.mp hy with ⟨hyL, hynot⟩
        refine ⟨e ⟨y, hyL⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hS ↦ hynot ?_⟩,
          hemb_e y hyL⟩
        exact Finset.mem_map.mpr ⟨e ⟨y, hyL⟩, hS, hemb_e y hyL⟩)
      (fun _ _ ↦ rfl)
  have hp2 :
      (∏ i ∈ S, ∏ k : Fin L.card, f (w' k - z' i) / f (w' k - z' i + a)) =
        ∏ i ∈ S.map emb, ∏ k ∈ L, f (w k - z i) / f (w k - z i + a) := by
    refine Finset.prod_bij (fun i _ ↦ emb i) (fun i hi ↦ (hmem_map i).mpr hi)
      (fun _ _ _ _ h ↦ emb.injective h)
      (fun x hx ↦ by obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx; exact ⟨i, hi, rfl⟩)
      (fun i _ ↦ ?_)
    exact Finset.prod_bij (fun k _ ↦ emb k) (fun k _ ↦ (e.symm k).2)
      (fun _ _ _ _ h ↦ emb.injective h)
      (fun y hyL ↦ ⟨e ⟨y, hyL⟩, Finset.mem_univ _, hemb_e y hyL⟩)
      (fun _ _ ↦ rfl)
  rw [hp1, hp2]

/-! ### 2. Remark 2.4: Frobenius determinant derivation and $\lambda \to 0$ limit -/

/-- **Frobenius determinant formula** (Remark 2.4, equation (2.18)) for any entire Hirota function
`f`:
$$\det\left(\frac{[\lambda + z_i + w_j]}{[\lambda][z_i + w_j]}\right)_{i,j=1}^n
  = \frac{[\lambda + |z| + |w|]\,\Delta(z)\,\Delta(w)}{[\lambda]\prod_{i,j=1}^n [z_i + w_j]}.$$ -/
theorem hirota_frobeniusMatrix_det_eq {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} {lam : ℂ} {z w : Fin n → ℂ}
    (hlam : f lam ≠ 0) (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0) :
    (frobeniusMatrix f lam z w).det =
      f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w /
        (f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) := by
  let _ : EllipticDynamicalRMatrix.IsOddRiemannTheta f := hf.isOddRiemannTheta
  exact frobeniusMatrix_det_eq_complex hf.differentiable hf.exists_ne_zero hlam hzw

/-- **Kajihara--Noumi Frobenius shift-generating identity** (Remark 2.4, equation (2.19), citing
Kajihara--Noumi 2003, eq. (1.14)):
$$\frac{[\lambda]\prod_{i,j}[z_i + w_j]}{[\lambda + |z| + |w|]\,\Delta(z)\,\Delta(w)}
  \det\left(\frac{[\lambda + z_i + w_j]}{[\lambda][z_i + w_j]}
    + u \frac{[\lambda + z_i + w_j + \delta]}{[\lambda][z_i + w_j + \delta]}\right)_{i,j=1}^n$$
equals
$$\sum_{I \subseteq \{1,\ldots,n\}} u^{|I|}
  \frac{[\lambda + |z| + |w| + |I|\delta]}{[\lambda + |z| + |w|]}
  \left(\prod_{i \in I, j \notin I} \frac{[z_i - z_j + \delta]}{[z_i - z_j]}\right)
  \left(\prod_{i \in I, k} \frac{[z_i + w_k]}{[z_i + w_k + \delta]}\right).$$ -/
theorem hirota_frobenius_shift_generating_eq {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} {lam : ℂ} {z w : Fin n → ℂ} (δ u : ℂ)
    (hlam : f lam ≠ 0) (hsum : f (lam + ∑ i, z i + ∑ j, w j) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hw : ∀ i j : Fin n, i ≠ j → f (w i - w j) ≠ 0)
    (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0)
    (hzwδ : ∀ i j : Fin n, f (z i + w j + δ) ≠ 0) :
    ((f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
        (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)) *
      (frobeniusMatrix f lam z w + u • frobeniusMatrix f lam (fun i ↦ z i + δ) w).det =
      ∑ I : Finset (Fin n),
        u ^ I.card *
          (f (lam + ∑ i, z i + ∑ j, w j + (I.card : ℂ) * δ) / f (lam + ∑ i, z i + ∑ j, w j)) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
          (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) := by
  let _ : EllipticDynamicalRMatrix.IsOddRiemannTheta f := hf.isOddRiemannTheta
  exact frobenius_shift_generating_eq hf.differentiable hf.exists_ne_zero δ u
    hlam hsum hz hw hzw hzwδ

/-- **Specialization $u = -1$** (Remark 2.4, equation (2.20)): evaluating the Frobenius
shift-generating identity at $u = -1$. -/
theorem hirota_frobenius_shift_eval_neg_one {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} {lam : ℂ} {z w : Fin n → ℂ} (δ : ℂ)
    (hlam : f lam ≠ 0) (hsum : f (lam + ∑ i, z i + ∑ j, w j) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hw : ∀ i j : Fin n, i ≠ j → f (w i - w j) ≠ 0)
    (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0)
    (hzwδ : ∀ i j : Fin n, f (z i + w j + δ) ≠ 0) :
    ((f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
        (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)) *
      (Matrix.of fun i j : Fin n ↦
        (1 / f lam) *
          (f (lam + z i + w j) / f (z i + w j) -
            f (lam + z i + w j + δ) / f (z i + w j + δ))).det =
      ∑ I : Finset (Fin n),
        (-1 : ℂ) ^ I.card *
          (f (lam + ∑ i, z i + ∑ j, w j + (I.card : ℂ) * δ) / f (lam + ∑ i, z i + ∑ j, w j)) *
          (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
          (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) := by
  rw [← hirota_frobenius_shift_generating_eq hf δ (-1) hlam hsum hz hw hzw hzwδ]
  congr 2
  ext i j
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, frobeniusMatrix_apply,
    smul_eq_mul]
  rw [show lam + (z i + δ) + w j = lam + z i + w j + δ by ring,
    show z i + δ + w j = z i + w j + δ by ring]
  ring

/-- **Entrywise logarithmic-derivative limit as $\lambda \to 0$** (Remark 2.4, equation (2.21)):
$$\lim_{\lambda \to 0} \frac{1}{[\lambda]}
  \left(\frac{[\lambda + u]}{[u]} - \frac{[\lambda + u + \delta]}{[u + \delta]}\right)
  = \frac{1}{f'(0)} \left(\frac{f'(u)}{f(u)} - \frac{f'(u + \delta)}{f(u + \delta)}\right)$$
(normalized with $f'(0) = 1$ in the source's Weierstrass $\sigma$ convention, and holding with the
explicit factor $(f'(0))^{-1}$ for arbitrary `Complex.IsHirotaEntire f`). -/
theorem hirota_frobenius_entry_tendsto {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {u δ : ℂ} (hu : f u ≠ 0) (huδ : f (u + δ) ≠ 0) :
    Tendsto
      (fun lam : ℂ ↦
        (1 / f lam) * (f (lam + u) / f u - f (lam + u + δ) / f (u + δ)))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds ((1 / deriv f 0) * (deriv f u / f u - deriv f (u + δ) / f (u + δ)))) := by
  have hslope : ∀ c : ℂ, Tendsto (fun lam : ℂ ↦ (f (c + lam) - f c) / lam)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (deriv f c)) := fun c ↦ by
    have hd := (hf.differentiable c).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    exact hd.congr fun t ↦ by rw [smul_eq_mul, inv_mul_eq_div]
  have htend_f0 : Tendsto (fun lam : ℂ ↦ f lam / lam)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (deriv f 0)) := by
    simpa [hf.map_zero, zero_add] using hslope 0
  have hev_lam_ne0 : ∀ᶠ lam in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, lam ≠ 0 :=
    eventually_nhdsWithin_of_forall fun _ h ↦ h
  have hev_flam : ∀ᶠ lam in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, f lam ≠ 0 :=
    (htend_f0.eventually (isOpen_compl_singleton.mem_nhds hf.deriv_zero_ne_zero)).mono fun _ h ↦
      left_ne_zero_of_mul (by rwa [← div_eq_mul_inv])
  have htend_entry : Tendsto (fun lam : ℂ ↦ (f lam / lam)⁻¹ *
      (((f (u + lam) - f u) / lam) / f u -
        ((f (u + δ + lam) - f (u + δ)) / lam) / f (u + δ)))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
      (nhds ((deriv f 0)⁻¹ * (deriv f u / f u - deriv f (u + δ) / f (u + δ)))) :=
    (htend_f0.inv₀ hf.deriv_zero_ne_zero).mul
      (((hslope u).div_const (f u)).sub ((hslope (u + δ)).div_const (f (u + δ))))
  rw [one_div]
  refine htend_entry.congr' ?_
  filter_upwards [hev_lam_ne0, hev_flam] with lam hlam0 hflam
  rw [show u + lam = lam + u by ring, show u + δ + lam = lam + u + δ by ring]
  field_simp [hlam0, hflam, hu, huδ]; ring

/-- **Vanishing of the Frobenius determinant LHS as $\lambda \to 0$** (Remark 2.4, equation (2.20)):
under the nonvanishing hypotheses of Remark 2.4, the left-hand side of equation (2.20) converges
to $0$ along `nhdsWithin 0 {0}ᶜ`. -/
theorem hirota_frobenius_lhs_tendsto_zero {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} {z w : Fin n → ℂ} (δ : ℂ)
    (hsum : f (∑ i, z i + ∑ j, w j) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hw : ∀ i j : Fin n, i ≠ j → f (w i - w j) ≠ 0)
    (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0)
    (hzwδ : ∀ i j : Fin n, f (z i + w j + δ) ≠ 0) :
    Tendsto
      (fun lam : ℂ ↦
        ((f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
            (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)) *
          (Matrix.of fun i j : Fin n ↦
            (1 / f lam) *
              (f (lam + z i + w j) / f (z i + w j) -
                f (lam + z i + w j + δ) / f (z i + w j + δ))).det)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by
  have hz_ne : diffProd f z ≠ 0 := by
    rw [diffProd_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hz i j (Finset.mem_Ioi.mp hj).ne
  have hw_ne : diffProd f w ≠ 0 := by
    rw [diffProd_def]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hw i j (Finset.mem_Ioi.mp hj).ne
  have hden_ne : f (∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsum hz_ne) hw_ne
  have hpref :
      Tendsto
        (fun lam : ℂ ↦
          (f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
            (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w))
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by
    have hnum :
        Tendsto (fun lam : ℂ ↦ f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j))
          (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by
      have hf0 : Tendsto f (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds 0) := by
        have hc : ContinuousAt f 0 := hf.differentiable.continuous.continuousAt
        simpa [hf.map_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hf0.mul tendsto_const_nhds
    have hden :
        Tendsto (fun lam : ℂ ↦ f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)
          (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
          (nhds (f (∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)) := by
      have hc : ContinuousAt (fun lam : ℂ ↦ f (lam + ∑ i, z i + ∑ j, w j)) 0 :=
        hf.differentiable.continuous.continuousAt.comp
          ((continuous_id.add continuous_const).add continuous_const).continuousAt
      have ht : Tendsto (fun lam : ℂ ↦ f (lam + ∑ i, z i + ∑ j, w j))
          (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (f (∑ i, z i + ∑ j, w j))) := by
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      exact (ht.mul tendsto_const_nhds).mul tendsto_const_nhds
    have hdiv := hnum.div hden hden_ne
    rw [zero_div] at hdiv
    exact hdiv.congr (fun _ ↦ rfl)
  let L : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j : Fin n ↦
      (1 / deriv f 0) * (deriv f (z i + w j) / f (z i + w j) -
        deriv f (z i + w j + δ) / f (z i + w j + δ))
  have hentry : ∀ i j : Fin n,
      Tendsto
        (fun lam : ℂ ↦
          (1 / f lam) *
            (f (lam + z i + w j) / f (z i + w j) -
              f (lam + z i + w j + δ) / f (z i + w j + δ)))
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (L i j)) := fun i j ↦ by
    have h := hirota_frobenius_entry_tendsto hf (hzw i j) (hzwδ i j)
    refine h.congr fun lam ↦ ?_
    simp only [add_assoc]
  have hdet :
      Tendsto
        (fun lam : ℂ ↦
          (Matrix.of fun i j : Fin n ↦
            (1 / f lam) *
              (f (lam + z i + w j) / f (z i + w j) -
                f (lam + z i + w j + δ) / f (z i + w j + δ))).det)
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds L.det) := by
    simp_rw [Matrix.det_apply']
    refine tendsto_finsetSum _ fun σ _ ↦ tendsto_const_nhds.mul (tendsto_finsetProd _ fun i _ ↦ ?_)
    exact hentry (σ i) i
  have hmul := hpref.mul hdet
  rw [zero_mul] at hmul
  exact hmul.congr (fun _ ↦ rfl)

/-- **Remark 2.4 limit identity via Frobenius determinant** (equations (2.20)--(2.22)):
deduces the $\lambda \to 0$ limit identity directly from `hirota_frobenius_shift_eval_neg_one`
and `hirota_frobenius_lhs_tendsto_zero` under the nonvanishing hypotheses of Remark 2.4. -/
theorem hirota_frobenius_limit_identity_from_frobenius {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} {z w : Fin n → ℂ} (δ : ℂ)
    (hsum : f (∑ i, z i + ∑ j, w j) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hw : ∀ i j : Fin n, i ≠ j → f (w i - w j) ≠ 0)
    (hzw : ∀ i j : Fin n, f (z i + w j) ≠ 0)
    (hzwδ : ∀ i j : Fin n, f (z i + w j + δ) ≠ 0) :
    ∑ I : Finset (Fin n),
      (-1 : ℂ) ^ I.card *
        (f (∑ i, z i + ∑ k, w k + (I.card : ℂ) * δ) / f (∑ i, z i + ∑ k, w k)) *
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
        (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) = 0 := by
  have hslope0 : Tendsto (fun lam : ℂ ↦ f lam / lam)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (deriv f 0)) := by
    have hd := (hf.differentiable 0).hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope_zero] at hd
    simpa [hf.map_zero, zero_add, smul_eq_mul, inv_mul_eq_div] using hd
  have hev_flam : ∀ᶠ lam in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, f lam ≠ 0 :=
    (hslope0.eventually (isOpen_compl_singleton.mem_nhds hf.deriv_zero_ne_zero)).mono fun _ h ↦
      left_ne_zero_of_mul (by rwa [← div_eq_mul_inv])
  have hc_sum : ContinuousAt (fun lam : ℂ ↦ f (lam + ∑ i, z i + ∑ j, w j)) 0 :=
    hf.differentiable.continuous.continuousAt.comp
      ((continuous_id.add continuous_const).add continuous_const).continuousAt
  have ht_sum : Tendsto (fun lam : ℂ ↦ f (lam + ∑ i, z i + ∑ j, w j))
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) (nhds (f (∑ i, z i + ∑ j, w j))) := by
    simpa using hc_sum.tendsto.mono_left nhdsWithin_le_nhds
  have hev_sum : ∀ᶠ lam in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, f (lam + ∑ i, z i + ∑ j, w j) ≠ 0 :=
    ht_sum.eventually (isOpen_compl_singleton.mem_nhds hsum)
  have hev_eq :
      (fun lam : ℂ ↦
        ((f lam * ∏ i : Fin n, ∏ j : Fin n, f (z i + w j)) /
            (f (lam + ∑ i, z i + ∑ j, w j) * diffProd f z * diffProd f w)) *
          (Matrix.of fun i j : Fin n ↦
            (1 / f lam) *
              (f (lam + z i + w j) / f (z i + w j) -
                f (lam + z i + w j + δ) / f (z i + w j + δ))).det) =ᶠ[nhdsWithin 0 {0}ᶜ]
      (fun lam : ℂ ↦
        ∑ I : Finset (Fin n),
          (-1 : ℂ) ^ I.card *
            (f (lam + ∑ i, z i + ∑ j, w j + (I.card : ℂ) * δ) /
              f (lam + ∑ i, z i + ∑ j, w j)) *
            (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
            (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ))) := by
    filter_upwards [hev_flam, hev_sum] with lam hflam hsum_lam
    exact hirota_frobenius_shift_eval_neg_one hf δ hflam hsum_lam hz hw hzw hzwδ
  have hrhs_tendsto :
      Tendsto
        (fun lam : ℂ ↦
          ∑ I : Finset (Fin n),
            (-1 : ℂ) ^ I.card *
              (f (lam + ∑ i, z i + ∑ j, w j + (I.card : ℂ) * δ) /
                f (lam + ∑ i, z i + ∑ j, w j)) *
              (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
              (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)))
        (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
        (nhds (∑ I : Finset (Fin n),
          (-1 : ℂ) ^ I.card *
            (f (∑ i, z i + ∑ k, w k + (I.card : ℂ) * δ) / f (∑ i, z i + ∑ k, w k)) *
            (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
            (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)))) := by
    refine tendsto_finsetSum _ fun I _ ↦ ((tendsto_const_nhds.mul ?_).mul tendsto_const_nhds).mul
      tendsto_const_nhds
    have hc_num :
        ContinuousAt (fun lam : ℂ ↦ f (lam + ∑ i, z i + ∑ j, w j + (I.card : ℂ) * δ)) 0 :=
      hf.differentiable.continuous.continuousAt.comp
        (((continuous_id.add continuous_const).add continuous_const).add
          continuous_const).continuousAt
    have ht_num :
        Tendsto (fun lam : ℂ ↦ f (lam + ∑ i, z i + ∑ j, w j + (I.card : ℂ) * δ))
          (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ)
          (nhds (f (∑ i, z i + ∑ k, w k + (I.card : ℂ) * δ))) := by
      simpa using hc_num.tendsto.mono_left nhdsWithin_le_nhds
    exact (ht_num.div ht_sum hsum).congr (fun _ ↦ rfl)
  have hlhs_tendsto := hirota_frobenius_lhs_tendsto_zero hf δ hsum hz hw hzw hzwδ
  exact tendsto_nhds_unique (hrhs_tendsto.congr' hev_eq.symm) hlhs_tendsto

/-- **Remark 2.4 limit identity** (equation (2.22)): for $n \ge 1$,
$$\sum_{I \subseteq \{1,\ldots,n\}} (-1)^{|I|}
  \frac{[|z| + |w| + |I|\delta]}{[|z| + |w|]}
  \left(\prod_{i \in I, j \notin I} \frac{[z_i - z_j + \delta]}{[z_i - z_j]}\right)
  \left(\prod_{i \in I, k} \frac{[z_i + w_k]}{[z_i + w_k + \delta]}\right) = 0,$$
which yields Lemma 2.3 upon replacing $z_i$ by $-z_i$ and $\delta$ by $a$ (lines 776--777). -/
theorem hirota_frobenius_limit_identity {f : ℂ → ℂ} (hf : Complex.IsHirotaEntire f)
    {n : ℕ} (hn : 1 ≤ n) {z w : Fin n → ℂ} {δ : ℂ}
    (hsum : f (∑ i, z i + ∑ k, w k) ≠ 0)
    (hz : ∀ i j : Fin n, i ≠ j → f (z i - z j) ≠ 0)
    (hzwδ : ∀ i k : Fin n, f (z i + w k + δ) ≠ 0) :
    ∑ I : Finset (Fin n),
      (-1 : ℂ) ^ I.card *
        (f (∑ i, z i + ∑ k, w k + (I.card : ℂ) * δ) / f (∑ i, z i + ∑ k, w k)) *
        (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) *
        (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) = 0 := by
  have hsum_eq : ∑ k : Fin n, w k - ∑ i : Fin n, -z i = ∑ i : Fin n, z i + ∑ k : Fin n, w k := by
    rw [Finset.sum_neg_distrib, sub_neg_eq_add, add_comm]
  have hkey := hirota_key_identity hf hn (z := fun i ↦ -z i) (w := w) (a := δ)
    (by rwa [hsum_eq])
    (fun i j hij ↦ by
      rw [show -z j - -z i = z i - z j by ring]
      exact hz i j hij)
    (fun i k ↦ by
      rw [show w k - -z i + δ = z i + w k + δ by ring]
      exact hzwδ i k)
  rw [← hkey]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  have h1 : f (∑ i, z i + ∑ k, w k + (I.card : ℂ) * δ) / f (∑ i, z i + ∑ k, w k) =
      f (∑ k, w k - ∑ i, -z i + (I.card : ℂ) * δ) / f (∑ k, w k - ∑ i, -z i) := by
    rw [hsum_eq]
  have h2 : (∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (z i - z j + δ) / f (z i - z j)) =
      ∏ i ∈ I, ∏ j ∈ Finset.univ \ I, f (-z j - -z i + δ) / f (-z j - -z i) :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      rw [show -z j - -z i = z i - z j by ring]
  have h3 : (∏ i ∈ I, ∏ k : Fin n, f (z i + w k) / f (z i + w k + δ)) =
      ∏ i ∈ I, ∏ k : Fin n, f (w k - -z i) / f (w k - -z i + δ) :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun k _ ↦ by
      rw [show w k - -z i = z i + w k by ring]
  rw [h1, h2, h3]

end Papers.arxiv_2012_03135
