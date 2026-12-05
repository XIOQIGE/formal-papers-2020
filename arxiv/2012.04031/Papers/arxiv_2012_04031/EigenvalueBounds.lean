module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigoriy Blekherman, Santanu S. Dey, Kevin
   Shu, Shengding Sun, "Hyperbolic Relaxation of $k$-Locally Positive Semidefinite Matrices",
   arXiv:2012.04031, https://arxiv.org/abs/2012.04031, DOI: https://doi.org/10.1137/20m1387407.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_04031.HyperbolicCone
public import Mathlib.Analysis.Matrix.Normed

import TauCeti.Analysis.Convex.Majorization
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Gauge

/-!
# Minimum Eigenvalue and Frobenius Distance Bounds for `arxiv-2012.04031`

Formalizes Section 2.1 and Section 5 of *Hyperbolic Relaxation of $k$-Locally Positive Semidefinite
Matrices* (`arXiv:2012.04031`): the sharp minimum-eigenvalue lower bound over $H(e_k^n)$,
$H(c_k^n)$, and $\mathcal{S}^{n,k}$ for every admissible objective $F \in \mathcal{F}$ (Theorem
`thm:min_eigen`, Remark, and Trace Corollary), and the Frobenius distance bound from
$\mathcal{S}^{n,k}$ and $H(c_k^n)$ to the PSD cone $\mathcal{S}^n$ (Corollary `cor:improve`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `isHermitian_normalizedGenMat`, `minEigenvalue_normalizedGenMat_eq`: spectral properties of
  $\tilde{G}(n,k) = G(n,k) / F(G(n,k))$.
- `min_le_of_mem_hyperbolicConeEsymm`, `thm_min_eigen_hyperbolicConeMat`: hyperbolic-cone lower
  bounds on $H(e_k^n)$ and $H(c_k^n)$ (Section 2.1 Remark).
- `thm_min_eigen`, `thm_min_eigen_tight`, `cor_min_eigen_trace`: sharp minimum-eigenvalue bound
  on $\mathcal{S}^{n,k}$ and its trace specialization (Section 2.1 Theorem `thm:min_eigen`).
- `isAdmissibleObjective_frobenius`, `frobenius_norm_sq_genMat`,
  `card_neg_eigenvaluesInc_le_of_isKLocallyPosSemidef`: Frobenius admissibility, $\|G(n,k)\|_F^2$,
  and the Cauchy interlacing bound of at most $n - k$ negative eigenvalues.
- `cor_improve_pointwise`, `cor_improve_sInf`, `cor_improve`, `cor_improve_hyperbolicConeMat`:
  Frobenius distance bounds to $\mathcal{S}^n$ (Section 2.1 Corollary `cor:improve`, Section 5.2).

## Formalization Notes

None for these results.
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Finset

/-! ### 1. Symmetry and Minimum Eigenvalue of $\tilde{G}(n,k)$ -/

/-- The normalized extremal matrix $\tilde{G}(n,k)$ is symmetric (`IsHermitian` over `ℝ`). -/
theorem isHermitian_normalizedGenMat {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ → ℝ) (k : ℕ) :
    (normalizedGenMat F k).IsHermitian := by
  rw [normalizedGenMat_def]
  exact (isHermitian_genMat n k).smul (IsSelfAdjoint.all (F (genMat n k))⁻¹)

/-- Explicit formula for the minimum eigenvalue of $\tilde{G}(n,k)$ ($n \ge 1$, $k \ge 2$). -/
theorem minEigenvalue_normalizedGenMat_eq {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F) :
    minEigenvalue hn (isHermitian_normalizedGenMat F k) =
      (((k : ℝ) - n) / ((k : ℝ) - 1)) / F (genMat n k) := by
  have hcongr : minEigenvalue hn (isHermitian_normalizedGenMat F k) =
      minEigenvalue hn ((isHermitian_genMat n k).smul (IsSelfAdjoint.all (F (genMat n k))⁻¹)) := by
    rw [minEigenvalue_def, minEigenvalue_def]
    exact congrFun (Matrix.IsHermitian.eigenvaluesInc_congr (normalizedGenMat_def F k) _ _) _
  exact hcongr.trans (hF.minEigenvalue_normalizedGenMat hn hk)

/-! ### 2. Symmetrization and Gauge Monotonicity Helpers -/

private theorem unitarilyInvariantSeminorm_diagonal_le_of_abs_le {n : ℕ}
    (N : TauCeti.UnitarilyInvariantSeminorm ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {u w : Fin n → ℝ} (h : ∀ i, |u i| ≤ |w i|) :
    N (Matrix.toEuclideanLin (Matrix.diagonal u)) ≤
      N (Matrix.toEuclideanLin (Matrix.diagonal w)) := by
  let m := min (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
  let e : Fin m ≃ Fin n := finCongr (by simp [m])
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let v : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ b (e i)
  have hv : Orthonormal ℝ v := b.orthonormal.comp e e.injective
  have hdiag : ∀ x : Fin n → ℝ,
      LinearMap.diagonalSum ℝ v v (x ∘ e) = Matrix.toEuclideanLin (Matrix.diagonal x) := by
    intro x; apply b.toBasis.ext; intro k
    rw [OrthonormalBasis.coe_toBasis, LinearMap.diagonalSum_apply]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hinner (i : Fin m) : inner ℝ (v i) (b k) = if e i = k then 1 else 0 :=
      orthonormal_iff_ite.mp b.orthonormal (e i) k
    rw [Finset.sum_eq_single (e.symm k)
      (fun i _ hi ↦ by
        have hne : e i ≠ k := fun heq ↦ hi (e.injective (by simpa using heq))
        simp [hinner, hne]) (by simp)]
    rw [show (x ∘ e) (e.symm k) • inner ℝ (v (e.symm k)) (b k) • v (e.symm k) = x k • b k by
      simp [v]]
    ext j
    change (x k • b k).ofLp j = (Matrix.toLpLin 2 2 (Matrix.diagonal x) (b k)).ofLp j
    rw [Matrix.toLpLin_apply]
    change x k * (b k).ofLp j = (Matrix.diagonal x *ᵥ (b k).ofLp) j
    rw [Matrix.mulVec_diagonal]
    by_cases hjk : j = k
    · subst hjk; rfl
    · have h0 : (b k).ofLp j = 0 := by
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hjk]
      simp [h0]
  have hu := N.gauge_apply hv hv (u ∘ e); have hw := N.gauge_apply hv hv (w ∘ e)
  rw [← LinearMap.diagonalSum_def, hdiag u] at hu; rw [← LinearMap.diagonalSum_def, hdiag w] at hw
  rw [← hu, ← hw]; exact N.isSymmetricGauge_gauge.apply_le_of_abs_le fun i ↦ h (e i)

private theorem IsAdmissibleObjective.apply_diagonal_le {n : ℕ}
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F)
    {u w : Fin n → ℝ} (hle : ∀ i, u i ≤ w i) (habs : ∀ i, |u i| ≤ |w i|) :
    F (Matrix.diagonal u) ≤ F (Matrix.diagonal w) := by
  rw [isAdmissibleObjective_def] at hF
  rcases hF with rfl | ⟨N, _, hN⟩
  · simp only [Matrix.trace_diagonal]; exact Finset.sum_le_sum fun i _ ↦ hle i
  · rw [hN, hN]; exact unitarilyInvariantSeminorm_diagonal_le_of_abs_le N habs

private theorem IsAdmissibleObjective.apply_diagonal_avg_perm_le {n m : ℕ} (hm : 0 < m)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F)
    (w : Fin n → ℝ) (σ : Fin m → Equiv.Perm (Fin n)) :
    F (Matrix.diagonal (((m : ℝ)⁻¹) • ∑ r : Fin m, w ∘ σ r)) ≤ F (Matrix.diagonal w) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [show Matrix.diagonal (((m : ℝ)⁻¹) • ∑ r : Fin m, w ∘ σ r) =
      ∑ r : Fin m, ((m : ℝ)⁻¹) • Matrix.diagonal (w ∘ σ r) by
    ext i j; by_cases hij : i = j
    · subst hij; simp [Matrix.sum_apply, Finset.mul_sum]
    · simp [Matrix.sum_apply, hij]]
  have hF0 := hF; rw [isAdmissibleObjective_def] at hF
  rcases hF with rfl | ⟨N, _, hN⟩
  · rw [Matrix.trace_sum]
    simp only [Matrix.trace_smul, smul_eq_mul, fun r ↦ hF0.apply_diagonal_comp_perm w (σ r),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]; exact le_rfl
  · rw [hN, hN, map_sum]
    have hsum_le : ∀ s : Finset (Fin m),
        N (∑ r ∈ s, Matrix.toEuclideanLin (((m : ℝ)⁻¹) • Matrix.diagonal (w ∘ σ r))) ≤
          ∑ r ∈ s, N (Matrix.toEuclideanLin (((m : ℝ)⁻¹) • Matrix.diagonal (w ∘ σ r))) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has]
        exact (map_add_le_add N _ _).trans (add_le_add le_rfl ih)
    calc N (∑ r : Fin m, Matrix.toEuclideanLin (((m : ℝ)⁻¹) • Matrix.diagonal (w ∘ σ r)))
        ≤ ∑ r : Fin m, N (Matrix.toEuclideanLin (((m : ℝ)⁻¹) • Matrix.diagonal (w ∘ σ r))) :=
          hsum_le Finset.univ
      _ = ∑ _ : Fin m, ((m : ℝ)⁻¹) * N (Matrix.toEuclideanLin (Matrix.diagonal w)) :=
          Finset.sum_congr rfl fun r _ ↦ by
            have hperm := hF0.apply_diagonal_comp_perm w (σ r); rw [hN, hN] at hperm
            rw [map_smul, map_smul_eq_mul,
              Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), hperm]
      _ = N (Matrix.toEuclideanLin (Matrix.diagonal w)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hm0]

private def fixZeroShift {d : ℕ} (r : Fin (d + 1)) : Equiv.Perm (Fin (d + 2)) where
  toFun := Fin.cases 0 (fun a ↦ Fin.succ (a + r))
  invFun := Fin.cases 0 (fun a ↦ Fin.succ (a - r))
  left_inv i := by refine Fin.cases ?_ (fun a ↦ ?_) i <;> simp
  right_inv i := by refine Fin.cases ?_ (fun a ↦ ?_) i <;> simp

private theorem eval_esymm_twoVal {m l : ℕ} (hl : 1 ≤ l) (a b : ℝ) :
    MvPolynomial.eval (Fin.cases a (fun _ : Fin m ↦ b) : Fin (m + 1) → ℝ)
        (MvPolynomial.esymm (Fin (m + 1)) ℝ l) =
      (m.choose l : ℝ) * b ^ l + (m.choose (l - 1) : ℝ) * (a * b ^ (l - 1)) := by
  let y : Fin (m + 1) → ℝ := Fin.cases a (fun _ ↦ b)
  let T : Finset (Fin (m + 1)) := Finset.univ.erase 0
  have hTcard : T.card = m := by simp [T]
  have hy_ne : ∀ i ∈ T, y i = b := fun i hi ↦ by
    have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
    cases i using Fin.cases with | zero => exact (hi0 rfl).elim | succ _ => rfl
  have hnot0 {t : Finset (Fin (m + 1))} (ht : t ⊆ T) : (0 : Fin (m + 1)) ∉ t :=
    fun h0 ↦ (Finset.mem_erase.mp (ht h0)).1 rfl
  rw [eval_esymm_eq_sum,
    ← Finset.sum_filter_add_sum_filter_not ((Finset.univ : Finset (Fin (m + 1))).powersetCard l)
      (fun s ↦ 0 ∉ s)]
  have hS0 : ((Finset.univ : Finset (Fin (m + 1))).powersetCard l).filter (fun s ↦ 0 ∉ s) =
      T.powersetCard l := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, T]
    exact ⟨fun ⟨hc, h0⟩ ↦ ⟨fun i hi ↦ Finset.mem_erase.mpr ⟨fun h ↦ h0 (h ▸ hi), Finset.mem_univ i⟩,
      hc⟩, fun ⟨hs, hc⟩ ↦ ⟨hc, hnot0 hs⟩⟩
  have hS1 : ((Finset.univ : Finset (Fin (m + 1))).powersetCard l).filter (fun s ↦ ¬ 0 ∉ s) =
      (T.powersetCard (l - 1)).image (insert 0) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      not_not, Finset.mem_image, T]
    refine ⟨fun ⟨hc, h0⟩ ↦ ⟨s.erase 0, ⟨fun i hi ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hi).1, Finset.mem_univ i⟩, by rw [Finset.card_erase_of_mem h0, hc]⟩,
      Finset.insert_erase h0⟩, ?_⟩
    rintro ⟨t, ⟨hsub, hc⟩, rfl⟩
    exact ⟨by rw [Finset.card_insert_of_notMem (hnot0 hsub), hc]; omega, Finset.mem_insert_self 0 t⟩
  rw [hS0, hS1, Finset.sum_congr rfl fun s hs ↦ by
      rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      rw [Finset.prod_congr rfl fun i hi ↦ hy_ne i (hsub hi), Finset.prod_const, hcard],
    Finset.sum_const, Finset.card_powersetCard, hTcard, nsmul_eq_mul, Finset.sum_image]
  · have hterm : ∀ t ∈ T.powersetCard (l - 1), ∏ i ∈ insert 0 t, y i = a * b ^ (l - 1) := by
      intro t ht; rcases Finset.mem_powersetCard.mp ht with ⟨hsub, hcard⟩
      rw [Finset.prod_insert (hnot0 hsub), Finset.prod_congr rfl fun i hi ↦ hy_ne i (hsub hi),
        Finset.prod_const, hcard]; rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, hTcard,
      nsmul_eq_mul]
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 := hnot0 (Finset.mem_powersetCard.mp ht₁).1
    have h2 := hnot0 (Finset.mem_powersetCard.mp ht₂).1
    simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
      congrArg (fun s ↦ Finset.erase s 0) heq

private def extEigVec (n k : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.1 = 0 then (k : ℝ) - n else (k : ℝ)

private theorem extEigVec_nonneg_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F) :
    0 ≤ F (Matrix.diagonal (extEigVec n k)) := by
  rw [isAdmissibleObjective_def] at hF
  rcases hF with rfl | ⟨N, _, hN⟩
  · rw [Matrix.trace_diagonal]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [Fin.sum_univ_succ]
      simp only [extEigVec, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast; nlinarith
  · rw [hN]; exact apply_nonneg N _

private theorem neg_mul_apply_diagonal_extEigVec_le {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F)
    {v : Fin n → ℝ} (hv : v ∈ hyperbolicConeEsymm n k)
    (hFv : F (Matrix.diagonal v) ≤ 1) (i : Fin n) :
    (-v i) * F (Matrix.diagonal (extEigVec n k)) ≤ (n : ℝ) - k := by
  have hFext_nn := extEigVec_nonneg_apply hk1 hkn hF
  have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
  by_cases hall : ∀ j : Fin n, 0 ≤ v j
  · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hall i)) hFext_nn).trans hnk_nn
  · push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    have hn_ne : n ≠ 0 := by rintro rfl; exact j₀.elim0
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn_eq : n = 1 := by omega
      subst hn_eq
      have hk_eq : k = 1 := by omega
      subst hk_eq
      have h1 := (mem_hyperbolicConeEsymm_iff.mp hv) 1 le_rfl
      rw [eval_esymm_eq_sum, Finset.powersetCard_one, Finset.sum_map] at h1
      simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Fin.sum_univ_one] at h1
      linarith [Subsingleton.elim j₀ 0 ▸ hj₀]
    obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
    obtain ⟨i₀, _, hi₀_min⟩ :=
      Finset.exists_min_image (Finset.univ : Finset (Fin (d + 2))) v Finset.univ_nonempty
    let a : ℝ := v i₀
    have ha_neg : a < 0 := lt_of_le_of_lt (hi₀_min j₀ (Finset.mem_univ j₀)) hj₀
    let τ : Equiv.Perm (Fin (d + 2)) := Equiv.swap 0 i₀
    let w : Fin (d + 2) → ℝ := v ∘ τ
    have hw_cone := (mem_hyperbolicConeEsymm_comp_perm_iff τ).mpr hv
    have hw0 : w 0 = a := by simp [w, τ, a]
    have hFw := hF.apply_diagonal_comp_perm v τ
    let y : Fin (d + 2) → ℝ := ((d + 1 : ℝ)⁻¹) • ∑ r : Fin (d + 1), w ∘ fixZeroShift r
    let b : ℝ := ((d + 1 : ℝ)⁻¹) * ∑ r : Fin (d + 1), w (Fin.succ r)
    have hd1_ne : ((d : ℝ) + 1) ≠ 0 := by positivity
    have hy_eq : y = Fin.cases a (fun _ : Fin (d + 1) ↦ b) := by
      ext j; refine Fin.cases ?_ (fun q ↦ ?_) j
      · simp only [y, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, fixZeroShift,
          Equiv.coe_fn_mk, Fin.cases_zero, hw0, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
        push_cast; field_simp [hd1_ne]
      · simp only [y, Pi.smul_apply, Finset.sum_apply, Function.comp_apply, fixZeroShift,
          Equiv.coe_fn_mk, Fin.cases_succ, smul_eq_mul, b]
        congr 1; exact Equiv.sum_comp (Equiv.addLeft q) fun r ↦ w (Fin.succ r)
    have hy_cone : y ∈ hyperbolicConeEsymm (d + 2) k := by
      have hsum : ∑ _ : Fin (d + 1), ((d + 1 : ℝ)⁻¹) = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; field_simp [hd1_ne]
      simpa [y, Finset.smul_sum] using (convex_hyperbolicConeEsymm hkn).sum_mem (t := Finset.univ)
        (w := fun _ : Fin (d + 1) ↦ ((d + 1 : ℝ)⁻¹)) (z := fun r ↦ w ∘ fixZeroShift r)
        (fun _ _ ↦ inv_nonneg.mpr (by positivity)) hsum
        (fun r _ ↦ (mem_hyperbolicConeEsymm_comp_perm_iff (fixZeroShift r)).mpr hw_cone)
    have hFy : F (Matrix.diagonal y) ≤ 1 := by
      have hle1 : F (Matrix.diagonal y) ≤ F (Matrix.diagonal w) := by
        simpa [y] using hF.apply_diagonal_avg_perm_le (Nat.succ_pos d) w fixZeroShift
      linarith
    have hb_pos : 0 < b := by
      have h1 := (mem_hyperbolicConeEsymm_iff.mp hy_cone) 1 hk1
      rw [hy_eq, eval_esymm_twoVal le_rfl a b] at h1; simp at h1
      have : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos d); nlinarith
    have hek : 0 ≤ ((d + 1).choose k : ℝ) * b + ((d + 1).choose (k - 1) : ℝ) * a := by
      have hk_ev := (mem_hyperbolicConeEsymm_iff.mp hy_cone) k le_rfl
      rw [hy_eq, eval_esymm_twoVal hk1 a b,
        show b ^ k = b * b ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk1],
        show ((d + 1).choose k : ℝ) * (b * b ^ (k - 1)) +
            ((d + 1).choose (k - 1) : ℝ) * (a * b ^ (k - 1)) =
            b ^ (k - 1) * (((d + 1).choose k : ℝ) * b +
              ((d + 1).choose (k - 1) : ℝ) * a) by ring] at hk_ev
      exact nonneg_of_mul_nonneg_right hk_ev (pow_pos hb_pos (k - 1))
    have hlin_ab : 0 ≤ (((d + 2 : ℕ) : ℝ) - k) * b + (k : ℝ) * a := by
      have hcho_nat : (d + 1).choose k * k = (d + 1).choose (k - 1) * (d + 2 - k) := by
        have hsucc := Nat.choose_succ_right_eq (d + 1) (k - 1)
        rwa [Nat.sub_add_cancel hk1, show d + 1 - (k - 1) = d + 2 - k by omega] at hsucc
      have hcho_real : ((d + 1).choose k : ℝ) * (k : ℝ) =
          ((d + 1).choose (k - 1) : ℝ) * (((d + 2 : ℕ) : ℝ) - k) := by
        have h1 : (((d + 1).choose k * k : ℕ) : ℝ) =
            (((d + 1).choose (k - 1) * (d + 2 - k) : ℕ) : ℝ) := by exact_mod_cast hcho_nat
        rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hkn] at h1
      have hmul : 0 ≤ ((d + 1).choose (k - 1) : ℝ) *
          ((((d + 2 : ℕ) : ℝ) - k) * b + (k : ℝ) * a) := by
        have h0 := mul_nonneg (Nat.cast_nonneg k) hek
        linear_combination h0 + b * hcho_real
      exact nonneg_of_mul_nonneg_right hmul (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
    have hnk_pos : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) - k := by
      rcases eq_or_lt_of_le hkn with hk_eq | hlt
      · exfalso; rw [hk_eq] at hlin_ab
        have : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
        simp only [sub_self, zero_mul, zero_add] at hlin_ab; nlinarith
      · exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
    let c : ℝ := (-a) / (((d + 2 : ℕ) : ℝ) - k)
    have hc_pos : 0 < c := div_pos (neg_pos.mpr ha_neg) hnk_pos
    let u : Fin (d + 2) → ℝ := c • extEigVec (d + 2) k
    have hu0 : u 0 = a := by
      simp only [u, Pi.smul_apply, smul_eq_mul, extEigVec, Fin.val_zero, ↓reduceIte, c]
      rw [show (k : ℝ) - ((d + 2 : ℕ) : ℝ) = -(((d + 2 : ℕ) : ℝ) - k) by ring]
      field_simp [hnk_pos.ne']
    have hu_le : ∀ j : Fin (d + 2), u j ≤ y j := fun j ↦ by
      rw [hy_eq]; refine Fin.cases (by simpa [Fin.cases_zero] using hu0.le) (fun q ↦ ?_) j
      simp only [u, Pi.smul_apply, smul_eq_mul, extEigVec, Fin.val_succ, Nat.succ_ne_zero,
        ↓reduceIte, Fin.cases_succ, c]
      rw [div_mul_eq_mul_div, div_le_iff₀ hnk_pos]; linarith
    have hu_abs : ∀ j : Fin (d + 2), |u j| ≤ |y j| := fun j ↦ by
      rw [hy_eq]; refine Fin.cases (by rw [hu0]; simp) (fun q ↦ ?_) j
      have huq_pos : 0 < u (Fin.succ q) := by
        simp only [u, Pi.smul_apply, smul_eq_mul, extEigVec, Fin.val_succ, Nat.succ_ne_zero,
          ↓reduceIte]; exact mul_pos hc_pos (Nat.cast_pos.mpr hk1)
      have hle := hu_le (Fin.succ q); rw [hy_eq] at hle; simp only [Fin.cases_succ] at hle ⊢
      rw [abs_of_pos huq_pos, abs_of_pos hb_pos]; exact hle
    have hFu : F (Matrix.diagonal u) ≤ 1 := (hF.apply_diagonal_le hu_le hu_abs).trans hFy
    rw [show Matrix.diagonal u = c • Matrix.diagonal (extEigVec (d + 2) k) by
        ext r s; by_cases hrs : r = s <;> simp [u, hrs],
      hF.smul_of_nonneg hc_pos.le] at hFu
    have hbound_a : (-a) * F (Matrix.diagonal (extEigVec (d + 2) k)) ≤ ((d + 2 : ℕ) : ℝ) - k :=
      (div_le_one hnk_pos).mp
        ((div_mul_eq_mul_div (-a) (((d + 2 : ℕ) : ℝ) - k) _).symm.trans_le hFu)
    exact (mul_le_mul_of_nonneg_right (neg_le_neg (hi₀_min i (Finset.mem_univ i))) hFext_nn).trans
      hbound_a

/-! ### 3. Theorem `thm:min_eigen`, Remark, and Trace Corollary (Section 2.1 & 5.1) -/

/-- **Hyperbolic-cone minimum-coordinate bound**: for $2 \le k \le n$ and any admissible objective
$F \in \mathcal{F}$, every coordinate of $v \in H(e_k^n)$ with $F(\mathrm{diag}(v)) \le 1$ is
bounded below by $\lambda_1(\tilde{G}(n,k))$. -/
theorem min_le_of_mem_hyperbolicConeEsymm {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F)
    {v : Fin n → ℝ} (hv : v ∈ hyperbolicConeEsymm n k)
    (hFv : F (Matrix.diagonal v) ≤ 1) (i : Fin n) :
    minEigenvalue (by omega) (isHermitian_normalizedGenMat F k) ≤ v i := by
  have hn1 : 1 ≤ n := by omega
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith
  have hFgen_pos : 0 < F (genMat n k) := hF.genMat_pos hn1 hk
  have hev : IsEigenvalueVec (genMat n k) (((k : ℝ) - 1)⁻¹ • extEigVec n k) := by
    rw [show ((k : ℝ) - 1)⁻¹ • extEigVec n k = fun j : Fin n ↦
        if j.1 = 0 then ((k : ℝ) - n) / ((k : ℝ) - 1) else (k : ℝ) / ((k : ℝ) - 1) by
      ext j; simp only [Pi.smul_apply, smul_eq_mul, extEigVec]; split_ifs <;> ring]
    exact isEigenvalueVec_genMat hn1 hk
  have hFext : F (Matrix.diagonal (extEigVec n k)) = ((k : ℝ) - 1) * F (genMat n k) := by
    have h1 := hF.apply_eq_diagonal hev
    rw [show Matrix.diagonal (((k : ℝ) - 1)⁻¹ • extEigVec n k) =
        ((k : ℝ) - 1)⁻¹ • Matrix.diagonal (extEigVec n k) by
          ext r s; by_cases hrs : r = s <;> simp [hrs],
      hF.smul_of_nonneg (inv_nonneg.mpr hk1_pos.le)] at h1
    rw [h1]; field_simp [hk1_pos.ne']
  have hcore := neg_mul_apply_diagonal_extEigVec_le (by omega) hkn hF hv hFv i
  rw [hFext] at hcore
  rw [minEigenvalue_normalizedGenMat_eq hn1 hk hF, div_le_iff₀ hFgen_pos, div_le_iff₀ hk1_pos]
  linarith

/-- **Hyperbolic-cone minimum-eigenvalue bound**: the minimum-eigenvalue bound holds for every
$M \in H(c_k^n)$ with $F(M) = 1$ ($2 \le k \le n$, $F \in \mathcal{F}$). -/
theorem thm_min_eigen_hyperbolicConeMat {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hM_cone : M ∈ hyperbolicConeMat n k) (hFM : F M = 1) :
    minEigenvalue (by omega) (isHermitian_normalizedGenMat F k) ≤
      minEigenvalue (by omega) hM := by
  let v : Fin n → ℝ := fun i ↦ hM.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)
  have hv_eig : IsEigenvalueVec M v := (isEigenvalueVec_iff_eigenvaluesInc v).mpr ⟨hM, 1, rfl⟩
  have hv_cone := (mem_hyperbolicConeMat_iff_eigenvalueVec hv_eig).mp hM_cone
  have hFv : F (Matrix.diagonal v) ≤ 1 := by rw [← hF.apply_eq_diagonal hv_eig, hFM]
  rw [← show v ⟨0, by omega⟩ = minEigenvalue (by omega) hM by rw [minEigenvalue_def]; rfl]
  exact min_le_of_mem_hyperbolicConeEsymm hk hkn hF hv_cone hFv ⟨0, by omega⟩

/-- **Minimum-eigenvalue bound (`thm:min_eigen`)**: for $2 \le k \le n$, any admissible objective
$F \in \mathcal{F}$, and any $M \in \mathcal{S}^{n,k}$ with $F(M) = 1$,
$\lambda_1(\tilde{G}(n,k)) \le \lambda_1(M)$. -/
theorem thm_min_eigen {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : isKLocallyPosSemidef k M) (hFM : F M = 1) :
    minEigenvalue (by omega) (isHermitian_normalizedGenMat F k) ≤
      minEigenvalue (by omega) hM.isHermitian :=
  thm_min_eigen_hyperbolicConeMat hk hkn hF hM.isHermitian (hM.mem_hyperbolicConeMat hkn) hFM

/-- **Tightness of `thm:min_eigen`**: $\tilde{G}(n,k) \in \mathcal{S}^{n,k}$
satisfies $F(\tilde{G}(n,k)) = 1$ and achieves the minimum-eigenvalue lower bound over all
$M \in \mathcal{S}^{n,k}$ with $F(M) = 1$. -/
theorem thm_min_eigen_tight {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ} (hF : IsAdmissibleObjective F) :
    isKLocallyPosSemidef k (normalizedGenMat F k) ∧
      F (normalizedGenMat F k) = 1 ∧
      ∀ (M : Matrix (Fin n) (Fin n) ℝ) (hM : isKLocallyPosSemidef k M), F M = 1 →
        minEigenvalue (by omega) (isHermitian_normalizedGenMat F k) ≤
          minEigenvalue (by omega) hM.isHermitian :=
  ⟨hF.isKLocallyPosSemidef_normalizedGenMat (by omega) hk,
    hF.apply_normalizedGenMat (by omega) hk, fun _ hM hFM ↦ thm_min_eigen hk hkn hF hM hFM⟩

/-- **Trace-normalized minimum-eigenvalue bound**: for $2 \le k \le n$ and $M \in
\mathcal{S}^{n,k}$ with $\mathrm{tr}(M) = 1$, $\lambda_1(M) \ge \frac{k - n}{n(k - 1)}$. -/
theorem cor_min_eigen_trace {n k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : isKLocallyPosSemidef k M) (hMtr : M.trace = 1) :
    ((k : ℝ) - n) / ((n : ℝ) * ((k : ℝ) - 1)) ≤ minEigenvalue (by omega) hM.isHermitian := by
  have hbound := thm_min_eigen hk hkn (isAdmissibleObjective_trace n) hM hMtr
  rw [minEigenvalue_normalizedGenMat_eq (by omega) hk (isAdmissibleObjective_trace n),
    show (genMat n k).trace = n by rw [Matrix.trace]; simp [genMat_apply_diag hk]] at hbound
  simpa [div_div, mul_comm] using hbound

/-! ### 4. Frobenius Norm Identity and Distance Bounds (Corollary `cor:improve`, Section 5.2) -/

section Frobenius

open scoped Matrix.Norms.Frobenius

private theorem frobenius_norm_sq_eq_sum_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ‖A i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num

private theorem frobenius_norm_sq_diagonal {n : ℕ} (v : Fin n → ℝ) :
    ‖Matrix.diagonal v‖ ^ 2 = ∑ i : Fin n, (v i) ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp

private theorem frobenius_norm_eq_unitarilyInvariantSeminorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖A‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) (Matrix.toEuclideanLin A) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hmat : (Matrix.toEuclideanLin A).toMatrix b.toBasis b.toBasis = A := by
    ext i j; rw [LinearMap.toMatrix_apply]
    simp only [b, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
    change (Matrix.toLpLin 2 2 A (EuclideanSpace.single j 1)).ofLp i = A i j
    rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp]; simp [EuclideanSpace.single, Matrix.mulVec_single]
  rw [← LinearMap.frobenius_norm_toMatrix (Matrix.toEuclideanLin A) b b, hmat]

/-- The matrix Frobenius norm belongs to the admissible objective class $\mathcal{F}$. -/
theorem isAdmissibleObjective_frobenius (n : ℕ) :
    IsAdmissibleObjective (fun A : Matrix (Fin n) (Fin n) ℝ ↦ ‖A‖) := by
  rw [isAdmissibleObjective_def]
  refine Or.inr ⟨TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ
      (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)), fun L hL ↦ ?_,
      frobenius_norm_eq_unitarilyInvariantSeminorm⟩
  have h2 : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩
  rwa [← TauCeti.UnitarilyInvariantSeminorm.schatten_two (𝕜 := ℝ),
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff] at hL

/-- Explicit squared Frobenius norm of $G(n,k)$ for $k \ge 2$:
$\|G(n,k)\|_F^2 = \frac{(n - k)^2 + (n - 1)k^2}{(k - 1)^2}$. -/
theorem frobenius_norm_sq_genMat {n k : ℕ} (hk : 2 ≤ k) :
    ‖genMat n k‖ ^ 2 =
      (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) / ((k : ℝ) - 1) ^ 2 := by
  have hk1 : (k : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith
  rw [frobenius_norm_sq_eq_sum_sq]
  have hrow (i : Fin n) : ∑ j : Fin n, (genMat n k i j) ^ 2 =
      1 + (((n : ℝ) - 1) / ((k : ℝ) - 1) ^ 2) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), genMat_apply_diag hk i, one_pow]
    have hoff : ∀ j ∈ Finset.univ.erase i, (genMat n k i j) ^ 2 = 1 / ((k : ℝ) - 1) ^ 2 := by
      intro j hj; rw [genMat_apply_ne (Finset.ne_of_mem_erase hj).symm]; field_simp [hk1]
    rw [Finset.sum_congr rfl hoff, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact i.elim0
    · rw [Nat.cast_sub hn, Nat.cast_one]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hk1]; ring

private theorem frobenius_norm_unitary_conj {n : ℕ} (U : unitaryGroup (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖(U : Matrix (Fin n) (Fin n) ℝ) * A * star (U : Matrix (Fin n) (Fin n) ℝ)‖ = ‖A‖ := by
  let E := EuclideanSpace ℝ (Fin n); let UM : Matrix (Fin n) (Fin n) ℝ := U
  have hU1 : (UnitaryGroup.toLinearIsometryEquiv U : E →ₗ[ℝ] E) = Matrix.toEuclideanLin UM := by
    ext1 y; exact Matrix.UnitaryGroup.toLinearIsometryEquiv_apply U y
  have hU2 : (UnitaryGroup.toLinearIsometryEquiv (star U) : E →ₗ[ℝ] E) =
      Matrix.toEuclideanLin (star UM) := by
    ext1 y; exact Matrix.UnitaryGroup.toLinearIsometryEquiv_apply (star U) y
  rw [frobenius_norm_eq_unitarilyInvariantSeminorm, frobenius_norm_eq_unitarilyInvariantSeminorm,
    show Matrix.toEuclideanLin (UM * A * star UM) =
        (UnitaryGroup.toLinearIsometryEquiv U : E →ₗ[ℝ] E) ∘ₗ Matrix.toEuclideanLin A ∘ₗ
          (UnitaryGroup.toLinearIsometryEquiv (star U) : E →ₗ[ℝ] E) by
      rw [hU1, hU2]
      change Matrix.toLpLin 2 2 (UM * A * star UM) =
        Matrix.toLpLin 2 2 UM ∘ₗ Matrix.toLpLin 2 2 A ∘ₗ Matrix.toLpLin 2 2 (star UM)
      rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_assoc]]
  exact (TauCeti.UnitarilyInvariantSeminorm.frobenius ℝ E E).map_linearIsometryEquiv_comp_comp _ _ _

private noncomputable def posPartMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Matrix (Fin n) (Fin n) ℝ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
    Matrix.diagonal (fun i : Fin n ↦ max (hA.eigenvalues i) 0) *
    star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

private theorem posSemidef_posPartMat {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : (posPartMat hA).PosSemidef := by
  simpa [posPartMat, star_eq_conjTranspose] using
    (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ le_max_right (hA.eigenvalues i) 0)
      |>.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)

private theorem frobenius_norm_sub_posPartMat_sq {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    ‖A - posPartMat hA‖ ^ 2 =
      ∑ i : Fin (Fintype.card (Fin n)), (min (hA.eigenvaluesInc i) 0) ^ 2 := by
  have hspec : A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal hA.eigenvalues * star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hsub : A - posPartMat hA = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      Matrix.diagonal (fun i : Fin n ↦ min (hA.eigenvalues i) 0) *
      star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
    calc A - posPartMat hA
        = _ - posPartMat hA := congrArg (· - posPartMat hA) hspec
      _ = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) * (Matrix.diagonal hA.eigenvalues -
            Matrix.diagonal (fun i : Fin n ↦ max (hA.eigenvalues i) 0)) *
            star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) := by
          rw [posPartMat, ← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = _ := by
          congr 2; ext i j; by_cases hij : i = j
          · subst hij; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq]
            rcases le_total (hA.eigenvalues i) 0 with h | h
            · simp [max_eq_right h, min_eq_left h]
            · simp [max_eq_left h, min_eq_right h]
          · simp [hij]
  rw [hsub, frobenius_norm_unitary_conj, frobenius_norm_sq_diagonal]
  obtain ⟨_, σ, hσ⟩ := (isEigenvalueVec_iff_eigenvaluesInc hA.eigenvalues).mp
    ((isEigenvalueVec_def A hA.eigenvalues).mpr ⟨hA, 1, rfl⟩)
  rw [hσ]
  exact Equiv.sum_comp (σ.trans (finCongr (Fintype.card_fin n).symm))
    fun i ↦ (min (hA.eigenvaluesInc i) 0) ^ 2

/-- **Cauchy interlacing negative-eigenvalue bound**: any matrix in
$\mathcal{S}^{n,k}$ ($k \le n$) has at most $n - k$ negative eigenvalues. -/
theorem card_neg_eigenvaluesInc_le_of_isKLocallyPosSemidef {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : isKLocallyPosSemidef k A) :
    #{i : Fin (Fintype.card (Fin n)) | hA.isHermitian.eigenvaluesInc i < 0} ≤ n - k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [Nat.sub_zero]; exact (Finset.card_filter_le _ _).trans (by simp)
  · let e : Fin k ↪ Fin n := Fin.castLEEmb hkn
    have h0_nn : 0 ≤ (hA.isHermitian.submatrix e).eigenvaluesInc
        (Fin.cast (Fintype.card_fin k).symm ⟨0, hk1⟩) :=
      (isHermitian_posSemidef_iff_eigenvaluesInc_nonneg _).mp
        (((isKLocallyPosSemidef_iff_embedding A).mp hA).2 e) _
    have hnk_nn : 0 ≤ hA.isHermitian.eigenvaluesInc ⟨n - k, by rw [Fintype.card_fin]; omega⟩ := by
      simpa using h0_nn.trans (cauchy_interlacing hA.isHermitian e ⟨0, hk1⟩).2
    have hsub : Finset.univ.filter
        (fun i : Fin (Fintype.card (Fin n)) ↦ hA.isHermitian.eigenvaluesInc i < 0) ⊆
        Finset.univ.filter (fun i : Fin (Fintype.card (Fin n)) ↦ i.1 < n - k) := fun i hi ↦ by
      rw [Finset.mem_filter] at hi ⊢; refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hge; push Not at hge
      have hle : (⟨n - k, by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))) ≤ i :=
        Fin.le_def.mpr hge
      linarith [hA.isHermitian.eigenvaluesInc_mono hle]
    exact (Finset.card_le_card hsub).trans_eq <|
      (Finset.card_bij (t := (Finset.univ : Finset (Fin (n - k))))
        (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun b _ ↦ ⟨⟨b.1, by rw [Fintype.card_fin]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)).trans (by simp)

private theorem frobenius_dist_rhs_nonneg {n k : ℕ} (hkn : k ≤ n) :
    0 ≤ ((n : ℝ) - k) ^ ((3 : ℝ) / 2) /
      Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) :=
  div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkn)) _) (Real.sqrt_nonneg _)

private theorem exists_posSemidef_frobenius_norm_sub_le {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (hA_cone : A ∈ hyperbolicConeMat n k) (hAnorm : ‖A‖ = 1) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧
      ‖A - G‖ ≤ ((n : ℝ) - k) ^ ((3 : ℝ) / 2) /
        Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have hsq := frobenius_norm_sq_eq_sum_sq A
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sq_eq_zero_iff, norm_eq_zero] at hsq
    rw [hsq, norm_zero] at hAnorm; exact zero_ne_one hAnorm
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · refine ⟨0, Matrix.PosSemidef.zero, ?_⟩
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn_pos
    have hrhs : ((n : ℝ) - (0 : ℕ)) ^ ((3 : ℝ) / 2) /
        Real.sqrt (((n : ℝ) - (0 : ℕ)) ^ 2 + ((n : ℝ) - 1) * ((0 : ℕ) : ℝ) ^ 2) =
        Real.sqrt (n : ℝ) := by
      simp only [Nat.cast_zero, sub_zero, zero_pow two_ne_zero, mul_zero, add_zero,
        Real.sqrt_sq (Nat.cast_nonneg n)]
      rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
        Real.rpow_add (Nat.cast_pos.mpr hn_pos), Real.rpow_one, ← Real.sqrt_eq_rpow]
      field_simp [(Nat.cast_pos.mpr hn_pos).ne']
    rw [sub_zero, hAnorm, hrhs, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  · by_cases hpsd : A.PosSemidef
    · exact ⟨A, hpsd, by rw [sub_self, norm_zero]; exact frobenius_dist_rhs_nonneg hkn⟩
    · refine ⟨posPartMat hA, posSemidef_posPartMat hA, ?_⟩
      have hmin_neg : minEigenvalue hn_pos hA < 0 := by
        by_contra hnn; push Not at hnn
        exact hpsd ((isHermitian_posSemidef_iff_minEigenvalue_nonneg hn_pos hA).mpr hnn)
      let v : Fin n → ℝ := fun i ↦ hA.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i)
      have hv_eig : IsEigenvalueVec A v := (isEigenvalueVec_iff_eigenvaluesInc v).mpr ⟨hA, 1, rfl⟩
      have hv_cone := (mem_hyperbolicConeMat_iff_eigenvalueVec hv_eig).mp hA_cone
      have hcard_neg : #{i : Fin (Fintype.card (Fin n)) | hA.eigenvaluesInc i < 0} ≤ n - k := by
        let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
        rw [← Finset.card_bij (fun i _ ↦ e i)
          (fun i hi ↦ by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, v, e, finCongr_apply] using
              hi)
          (fun _ _ _ _ h ↦ e.injective h)
          (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by simpa [v, e] using (Finset.mem_filter.mp hb).2⟩, by simp⟩)]
        exact card_neg_le_of_mem_hyperbolicConeEsymm hkn hv_cone
      have hsq_le : ‖A - posPartMat hA‖ ^ 2 ≤ ((n : ℝ) - k) * (-minEigenvalue hn_pos hA) ^ 2 := by
        rw [frobenius_norm_sub_posPartMat_sq hA]
        let S := Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦ hA.eigenvaluesInc i < 0
        have hzero : ∑ i ∈ Finset.univ.filter
            (fun i : Fin (Fintype.card (Fin n)) ↦ ¬ hA.eigenvaluesInc i < 0),
            (min (hA.eigenvaluesInc i) 0) ^ 2 = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            simp [min_eq_right (not_lt.mp (Finset.mem_filter.mp hi).2)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin (Fintype.card (Fin n)) ↦ hA.eigenvaluesInc i < 0), hzero, add_zero,
          Finset.sum_congr rfl fun i hi ↦ by rw [min_eq_left (Finset.mem_filter.mp hi).2.le]]
        calc ∑ i ∈ S, (hA.eigenvaluesInc i) ^ 2
            ≤ ∑ _ ∈ S, (-minEigenvalue hn_pos hA) ^ 2 := Finset.sum_le_sum fun i hi ↦ by
              have hlt := (Finset.mem_filter.mp hi).2
              have hge : minEigenvalue hn_pos hA ≤ hA.eigenvaluesInc i := by
                rw [minEigenvalue_def]
                exact hA.eigenvaluesInc_mono (Fin.le_def.mpr (Nat.zero_le i.1))
              nlinarith
          _ = (S.card : ℝ) * (-minEigenvalue hn_pos hA) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n : ℝ) - k) * (-minEigenvalue hn_pos hA) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (by have hc : (S.card : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr hcard_neg
                    rwa [Nat.cast_sub hkn] at hc) (sq_nonneg _)
      have hdist_le : ‖A - posPartMat hA‖ ≤
          Real.sqrt ((n : ℝ) - k) * (-minEigenvalue hn_pos hA) := by
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sub_nonneg.mpr (Nat.cast_le.mpr hkn)),
          Real.sqrt_sq (neg_nonneg.mpr hmin_neg.le)] at hsqrt
      have hcore := neg_mul_apply_diagonal_extEigVec_le hk1 hkn (isAdmissibleObjective_frobenius n)
        hv_cone (by rw [← (isAdmissibleObjective_frobenius n).apply_eq_diagonal hv_eig, hAnorm])
        ⟨0, hn_pos⟩
      rw [show v ⟨0, hn_pos⟩ = minEigenvalue hn_pos hA by rw [minEigenvalue_def]; rfl] at hcore
      have hnorm_ext : ‖Matrix.diagonal (extEigVec n k)‖ =
          Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg _), frobenius_norm_sq_diagonal]
        congr 1; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
        rw [Fin.sum_univ_succ]
        simp only [extEigVec, Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      have hden_pos : 0 < Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) := by
        rw [Real.sqrt_pos]
        have hnk_pos : 0 < (n : ℝ) - k := by
          rcases eq_or_lt_of_le hkn with hk_eq | hlt
          · exfalso
            have hneg0 : #{i : Fin (Fintype.card (Fin n)) | hA.eigenvaluesInc i < 0} = 0 := by
              omega
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hneg0
            exact hneg0 (Finset.mem_univ ⟨0, by rw [Fintype.card_fin]; exact hn_pos⟩)
              (minEigenvalue_def hn_pos hA ▸ hmin_neg)
          · exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
        have : (0 : ℝ) ≤ (n : ℝ) - 1 := sub_nonneg.mpr (Nat.one_le_cast.mpr hn_pos); positivity
      have hlam_le := (le_div_iff₀ hden_pos).mpr (hnorm_ext ▸ hcore)
      have hrpow : Real.sqrt ((n : ℝ) - k) * ((n : ℝ) - k) = ((n : ℝ) - k) ^ ((3 : ℝ) / 2) := by
        have hnk_nn : (0 : ℝ) ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hkn)
        rcases eq_or_lt_of_le hnk_nn with h0 | hpos
        · rw [← h0]; norm_num
        · rw [show ((3 : ℝ) / 2) = (1 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hpos,
            Real.rpow_one, ← Real.sqrt_eq_rpow]
      calc ‖A - posPartMat hA‖
          ≤ Real.sqrt ((n : ℝ) - k) * (-minEigenvalue hn_pos hA) := hdist_le
        _ ≤ Real.sqrt ((n : ℝ) - k) *
              (((n : ℝ) - k) /
                Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hlam_le (Real.sqrt_nonneg _)
        _ = ((n : ℝ) - k) ^ ((3 : ℝ) / 2) /
              Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) := by
            rw [← mul_div_assoc, hrpow]

private theorem csInf_frobenius_dist_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (h : ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧ ‖A - G‖ ≤ r) :
    sInf {d : ℝ | ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧ d = ‖A - G‖} ≤ r := by
  have hbdd : BddBelow {d : ℝ | ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧ d = ‖A - G‖} :=
    ⟨0, by rintro d ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  obtain ⟨G, hG, hle⟩ := h
  exact (csInf_le hbdd ⟨G, hG, rfl⟩).trans hle

/-- **Normalized Frobenius distance bound (`cor:improve`, pointwise)**: every $A \in
\mathcal{S}^{n,k}$ ($k \le n$) with $\|A\|_F = 1$ admits a PSD matrix $G \in \mathcal{S}^n$ with
$\|A - G\|_F \le \frac{(n - k)^{3/2}}{\sqrt{(n - k)^2 + (n - 1)k^2}}$. -/
theorem cor_improve_pointwise {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : isKLocallyPosSemidef k A) (hAnorm : ‖A‖ = 1) :
    ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧
      ‖A - G‖ ≤ ((n : ℝ) - k) ^ ((3 : ℝ) / 2) /
        Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) :=
  exists_posSemidef_frobenius_norm_sub_le hkn hA.isHermitian
    (hA.mem_hyperbolicConeMat hkn) hAnorm

/-- **Normalized Frobenius distance bound (`cor:improve`, pointwise infimum)**: for every
$A \in \mathcal{S}^{n,k}$ ($k \le n$) with $\|A\|_F = 1$,
$\inf_{G \in \mathcal{S}^n} \|A - G\|_F \le \frac{(n - k)^{3/2}}{\sqrt{(n - k)^2 + (n - 1)k^2}}$.
-/
theorem cor_improve_sInf {n k : ℕ} (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : isKLocallyPosSemidef k A) (hAnorm : ‖A‖ = 1) :
    sInf {d : ℝ | ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧ d = ‖A - G‖} ≤
      ((n : ℝ) - k) ^ ((3 : ℝ) / 2) /
        Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) :=
  csInf_frobenius_dist_le (cor_improve_pointwise hkn hA hAnorm)

/-- **Normalized Frobenius distance bound (`cor:improve`)**: the normalized Frobenius distance
from $\mathcal{S}^{n,k}$ to the PSD cone $\mathcal{S}^n$ ($k \le n$) satisfies
$\overline{\mathrm{dist}}(\mathcal{S}^{n,k}, \mathcal{S}^n) \le \frac{(n - k)^{3/2}}{\sqrt{(n -
k)^2 + (n - 1)k^2}}$. -/
theorem cor_improve {n k : ℕ} (hkn : k ≤ n) :
    sSup {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
        isKLocallyPosSemidef k A ∧ ‖A‖ = 1 ∧
          r = sInf {d : ℝ | ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧ d = ‖A - G‖}} ≤
      ((n : ℝ) - k) ^ ((3 : ℝ) / 2) /
        Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) :=
  Real.sSup_le (by rintro r ⟨A, hA, hAnorm, rfl⟩; exact cor_improve_sInf hkn hA hAnorm)
    (frobenius_dist_rhs_nonneg hkn)

/-- **Normalized Frobenius distance bound on $H(c_k^n)$**: the same normalized Frobenius
distance bound holds for the entire Renegar derivative $H(c_k^n)$ ($k \le n$). -/
theorem cor_improve_hyperbolicConeMat {n k : ℕ} (hkn : k ≤ n) :
    sSup {r : ℝ | ∃ A : Matrix (Fin n) (Fin n) ℝ,
        A ∈ hyperbolicConeMat n k ∧ ‖A‖ = 1 ∧
          r = sInf {d : ℝ | ∃ G : Matrix (Fin n) (Fin n) ℝ, G.PosSemidef ∧ d = ‖A - G‖}} ≤
      ((n : ℝ) - k) ^ ((3 : ℝ) / 2) /
        Real.sqrt (((n : ℝ) - k) ^ 2 + ((n : ℝ) - 1) * (k : ℝ) ^ 2) :=
  Real.sSup_le
    (by
      rintro r ⟨A, hA_cone, hAnorm, rfl⟩
      exact csInf_frobenius_dist_le (exists_posSemidef_frobenius_norm_sub_le hkn
        (mem_hyperbolicConeMat_iff.mp hA_cone).1 hA_cone hAnorm))
    (frobenius_dist_rhs_nonneg hkn)

end Frobenius

end Papers.arxiv_2012_04031
