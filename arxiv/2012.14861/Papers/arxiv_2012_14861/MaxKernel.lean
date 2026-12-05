module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, Ferdinando Zullo,
   "Linearized trinomials with maximum kernel", arXiv:2012.14861,
   https://arxiv.org/abs/2012.14861, DOI: https://doi.org/10.1016/j.jpaa.2021.106842. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14861.Defs
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Maximum-Kernel Criteria for $\sigma$-Linearized Polynomials

This file proves the general structural results on $\sigma$-linearized polynomials over finite
fields used in the formalization of Santonastaso and Zullo (*Linearized trinomials with maximum
kernel*), all under standard Lean axioms:

* `sigmaMoore_det_ne_zero` and `sigmaCompanion_det`: non-vanishing of the $\sigma$-Moore matrix
  determinant for linearly independent elements and the determinant formula for $\sigma$-companion
  matrices.
* `finrank_ker_sigmaPolyEval_le` and `norm_eq_of_finrank_ker_sigmaPolyEval_eq`: upper bound on the
  kernel dimension of a nonzero $\sigma$-linearized polynomial and the norm identity at maximum
  kernel dimension.
* `finrank_ker_eq_iff_companionProd_eq_one` and `companionProd_eq_one_iff_mulVec_e0`: the
  companion-matrix product characterization of maximum-kernel $\sigma$-linearized polynomials and
  its reduction to the first standard basis vector.
* `finrank_inter_le_of_coprime`: dimension bound for intersecting a subspace of an extension of
  coprime degrees with an intermediate field.
-/

public section

namespace Papers.arxiv_2012_14861

section SigmaMoore

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma sigmaMoore_col_eq_zero [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {m : ℕ} {x : Fin m → E} (hx : LinearIndependent F x) :
    ∀ (n : ℕ) (S : Finset (Fin m)), S.card = n → ∀ (c : Fin m → E),
      (∀ j : ℕ, j < S.card → ∑ i ∈ S, c i * (σ ^ j) (x i) = 0) →
      ∀ i ∈ S, c i = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard c hrel i₀ hi₀
    by_contra hc0
    classical
    let d : Fin m → E := fun i => (c i₀)⁻¹ * c i
    have hd₀ : d i₀ = 1 := inv_mul_cancel₀ hc0
    have hd_rel : ∀ j : ℕ, j < S.card → ∑ i ∈ S, d i * (σ ^ j) (x i) = 0 := by
      intro j hj
      have hmul : ∑ i ∈ S, d i * (σ ^ j) (x i) =
          (c i₀)⁻¹ * ∑ i ∈ S, c i * (σ ^ j) (x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [d]
        ring
      rw [hmul, hrel j hj, mul_zero]
    let T : Finset (Fin m) := S.erase i₀
    have hTcard : T.card < n := by
      rw [← hcard]
      exact Finset.card_erase_lt_of_mem hi₀
    have hTcard_eq : T.card + 1 = S.card := Finset.card_erase_add_one hi₀
    have hTrel : ∀ j : ℕ, j < T.card →
        ∑ i ∈ T, (d i - σ⁻¹ (d i)) * (σ ^ j) (x i) = 0 := by
      intro j hj
      have hjS : j < S.card := by omega
      have hj1S : j + 1 < S.card := by omega
      have h1 := congrArg σ (hd_rel j hjS)
      rw [map_zero, map_sum] at h1
      have h1' : ∑ i ∈ S, σ (d i) * (σ ^ (j + 1)) (x i) = 0 := by
        convert h1 using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        symm
        rw [map_mul, ← AlgEquiv.mul_apply, ← pow_succ']
      have h2 := hd_rel (j + 1) hj1S
      have hdiff : ∑ i ∈ S, (σ (d i) - d i) * (σ ^ (j + 1)) (x i) = 0 := by
        have : ∑ i ∈ S, (σ (d i) - d i) * (σ ^ (j + 1)) (x i) =
            (∑ i ∈ S, σ (d i) * (σ ^ (j + 1)) (x i)) -
              ∑ i ∈ S, d i * (σ ^ (j + 1)) (x i) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [this, h1', h2, sub_self]
      have hTerase : ∑ i ∈ T, (σ (d i) - d i) * (σ ^ (j + 1)) (x i) = 0 := by
        have hadd := Finset.add_sum_erase S
          (fun i => (σ (d i) - d i) * (σ ^ (j + 1)) (x i)) hi₀
        rw [hd₀, map_one, sub_self, zero_mul, zero_add] at hadd
        exact hadd.trans hdiff
      have hinv := congrArg (⇑(σ⁻¹ : E ≃ₐ[F] E)) hTerase
      rw [map_zero, map_sum] at hinv
      convert hinv using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      symm
      rw [map_mul, map_sub]
      have hσ1 : σ⁻¹ (σ (d i)) = d i := by
        change (σ⁻¹ * σ) (d i) = d i
        rw [inv_mul_cancel, AlgEquiv.one_apply]
      have hσ2 : σ⁻¹ ((σ ^ (j + 1)) (x i)) = (σ ^ j) (x i) := by
        change (σ⁻¹ * σ ^ (j + 1)) (x i) = (σ ^ j) (x i)
        rw [pow_succ', ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hσ1, hσ2]
    have hTzero := ih T.card hTcard T rfl (fun i => d i - σ⁻¹ (d i)) hTrel
    have hfixed : ∀ i ∈ S, σ (d i) = d i := by
      intro i hi
      by_cases hii₀ : i = i₀
      · rw [hii₀, hd₀, map_one]
      · have hsub : d i - σ⁻¹ (d i) = 0 := hTzero i (Finset.mem_erase.mpr ⟨hii₀, hi⟩)
        have heq : σ⁻¹ (d i) = d i := (sub_eq_zero.mp hsub).symm
        have happly := congrArg σ heq
        have hσinv : σ (σ⁻¹ (d i)) = d i := by
          change (σ * σ⁻¹) (d i) = d i
          rw [mul_inv_cancel, AlgEquiv.one_apply]
        rw [hσinv] at happly
        exact happly.symm
    have hrange : ∀ i ∈ S, ∃ f : F, algebraMap F E f = d i := fun i hi =>
      hσ.fixed_iff.mp (hfixed i hi)
    let f : Fin m → F := fun i => if hi : i ∈ S then (hrange i hi).choose else 0
    have hf : ∀ i ∈ S, algebraMap F E (f i) = d i := by
      intro i hi
      simp only [f, hi, ↓reduceDIte]
      exact (hrange i hi).choose_spec
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
    have h0 := hd_rel 0 hpos
    have hlin : ∑ i ∈ S, f i • x i = 0 := by
      convert h0 using 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Algebra.smul_def, hf i hi, pow_zero, AlgEquiv.one_apply]
    have hfi₀ : f i₀ = 0 := (linearIndependent_iff'.mp hx) S f hlin i₀ hi₀
    have h10 : (1 : E) = 0 := by
      calc (1 : E) = d i₀ := hd₀.symm
        _ = algebraMap F E (f i₀) := (hf i₀ hi₀).symm
        _ = algebraMap F E 0 := by rw [hfi₀]
        _ = 0 := map_zero _
    exact one_ne_zero h10

/-- The $\sigma$-Moore matrix of an `F`-linearly independent family `x : Fin m → E` has nonzero
determinant when `σ` generates `Gal(E/F)`. -/
theorem sigmaMoore_det_ne_zero [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {m : ℕ} {x : Fin m → E} (hx : LinearIndependent F x) :
    (Matrix.of fun (j i : Fin m) => (σ ^ (j : ℕ)) (x i)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv_ne
  funext i
  refine sigmaMoore_col_eq_zero hσ hx m Finset.univ (by simp) v (fun j hj => ?_) i
    (Finset.mem_univ i)
  have hrow := congrFun hv_mul ⟨j, by simpa using hj⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
  convert hrow using 1
  refine Finset.sum_congr rfl fun l _ => mul_comm _ _

private lemma sigmaMoore_transpose_det_ne_zero [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {m : ℕ} {x : Fin m → E} (hx : LinearIndependent F x) :
    (Matrix.of fun (i j : Fin m) => (σ ^ (j : ℕ)) (x i)).det ≠ 0 := by
  rw [← Matrix.det_transpose]
  exact sigmaMoore_det_ne_zero hσ hx

/-- The determinant of the `k × k` $\sigma$-companion matrix `sigmaCompanion k b` equals
`(-1)^(k - 1) * b 0`. -/
theorem sigmaCompanion_det {k : ℕ} (hk : 0 < k) (b : Fin k → E) :
    (sigmaCompanion k b).det = (-1 : E) ^ (k - 1) * b ⟨0, hk⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Matrix.det_succ_row_zero]
  have hrow0 : ∀ j : Fin (m + 1),
      sigmaCompanion (m + 1) b 0 j = if j = Fin.last m then b 0 else 0 := by
    intro j
    rw [sigmaCompanion_apply]
    by_cases hj : j = Fin.last m
    · subst hj
      simp [Fin.last]
    · have hne : j.1 + 1 ≠ m + 1 := by
        intro h
        exact hj (Fin.ext (by simp [Fin.last]; omega))
      simp only [hne, ↓reduceIte, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, hj]
  have hsum :
      ∑ j : Fin (m + 1), (-1 : E) ^ (j : ℕ) * sigmaCompanion (m + 1) b 0 j *
        ((sigmaCompanion (m + 1) b).submatrix Fin.succ j.succAbove).det =
      (-1 : E) ^ m * b 0 *
        ((sigmaCompanion (m + 1) b).submatrix Fin.succ (Fin.last m).succAbove).det := by
    rw [Finset.sum_eq_single (Fin.last m)]
    · simp only [hrow0 (Fin.last m), ↓reduceIte, Fin.val_last]
    · intro j _ hj
      simp only [hrow0 j, hj, ↓reduceIte, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  have hsub : (sigmaCompanion (m + 1) b).submatrix Fin.succ (Fin.last m).succAbove = 1 := by
    ext i j
    simp only [Matrix.submatrix_apply, sigmaCompanion_apply, Fin.val_succ, Fin.succAbove_last,
      Fin.val_castSucc, Matrix.one_apply]
    have hlt : j.1 + 1 ≠ m + 1 := by omega
    simp only [hlt, ↓reduceIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j.1 + 1 ≠ i.1 + 1 := fun h => hij (Fin.ext (by omega))
      simp only [hne, hij, ↓reduceIte]
  rw [hsub, Matrix.det_one, mul_one]
  rfl

end SigmaMoore

section GowTheorem

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- A nonzero $\sigma$-linearized polynomial of $\sigma$-degree at most `k` over a finite field
extension `E / F` with `Gal(E/F) = ⟨σ⟩` has `F`-kernel dimension at most `k`. -/
theorem finrank_ker_sigmaPolyEval_le [Finite E] {σ : E ≃ₐ[F] E} (hσ : IsGalGenerator F E σ)
    {k : ℕ} {c : Fin (k + 1) → E} (hc : c ≠ 0) :
    Module.finrank F (LinearMap.ker (sigmaPolyEval σ k c)) ≤ k := by
  by_contra hlt
  have hle : k + 1 ≤ Module.finrank F (LinearMap.ker (sigmaPolyEval σ k c)) := by omega
  let b := Module.finBasis F (LinearMap.ker (sigmaPolyEval σ k c))
  let x : Fin (k + 1) → E := fun i => (b (Fin.castLE hle i)).1
  have hx_lin : LinearIndependent F x := by
    have h1 : LinearIndependent F (fun i : Fin (k + 1) => b (Fin.castLE hle i)) :=
      b.linearIndependent.comp (Fin.castLE hle) (Fin.castLE_injective hle)
    exact h1.map' (LinearMap.ker (sigmaPolyEval σ k c)).subtype (Submodule.ker_subtype _)
  have hdet : (Matrix.of fun (i j : Fin (k + 1)) => (σ ^ (j : ℕ)) (x i)).det ≠ 0 :=
    sigmaMoore_transpose_det_ne_zero hσ hx_lin
  have hmul :
      Matrix.mulVec (Matrix.of fun (i j : Fin (k + 1)) => (σ ^ (j : ℕ)) (x i)) c = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have hmem : x i ∈ LinearMap.ker (sigmaPolyEval σ k c) := (b (Fin.castLE hle i)).2
    rw [LinearMap.mem_ker, sigmaPolyEval_apply] at hmem
    convert hmem using 1
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, hmul⟩)

private lemma leading_coeff_ne_zero_of_finrank_ker_eq [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {m : ℕ} {c : Fin (m + 2) → E} (hc : c ≠ 0)
    (hker : Module.finrank F (LinearMap.ker (sigmaPolyEval σ (m + 1) c)) = m + 1) :
    c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ≠ 0 := by
  intro hlast
  let c' : Fin (m + 1) → E := fun i => c i.castSucc
  have hc' : c' ≠ 0 := by
    intro h0
    apply hc
    funext i
    refine Fin.lastCases ?_ ?_ i
    · exact hlast
    · intro j
      exact congrFun h0 j
  have heval : sigmaPolyEval σ (m + 1) c = sigmaPolyEval σ m c' := by
    ext x
    rw [sigmaPolyEval_apply, sigmaPolyEval_apply, Fin.sum_univ_castSucc]
    have hlast' : c (Fin.last (m + 1)) = 0 := hlast
    rw [hlast', zero_mul, add_zero]
    rfl
  have hle := finrank_ker_sigmaPolyEval_le hσ hc'
  rw [← heval, hker] at hle
  omega

private lemma sigmaMoore_mul_sigmaCompanion {σ : E ≃ₐ[F] E} {k : ℕ} (b : Fin k → E)
    (x : Fin k → E) (hx : ∀ i : Fin k, (σ ^ k) (x i) = ∑ l : Fin k, b l * (σ ^ (l : ℕ)) (x i)) :
    (Matrix.of fun (i j : Fin k) => (σ ^ (j : ℕ)) (x i)).map σ =
      (Matrix.of fun (i j : Fin k) => (σ ^ (j : ℕ)) (x i)) * sigmaCompanion k b := by
  ext i j
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply, sigmaCompanion_apply]
  by_cases hj : j.1 + 1 = k
  · simp only [hj, ↓reduceIte]
    have hpow : σ ((σ ^ (j : ℕ)) (x i)) = (σ ^ k) (x i) := by
      rw [← AlgEquiv.mul_apply, ← pow_succ', hj]
    rw [hpow, hx i]
    refine Finset.sum_congr rfl fun l _ => mul_comm _ _
  · simp only [hj, ↓reduceIte]
    have hjlt : j.1 + 1 < k := by omega
    rw [Finset.sum_eq_single ⟨j.1 + 1, hjlt⟩]
    · simp only [↓reduceIte, mul_one]
      rw [pow_succ', AlgEquiv.mul_apply]
    · intro l _ hl
      have hne : j.1 + 1 ≠ l.1 := fun h => hl (Fin.ext h.symm)
      simp only [hne, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- If a nonzero $\sigma$-linearized polynomial $\sum_{i=0}^k c_i x^{\sigma^i}$ attains maximum
`F`-kernel dimension `k`, then the norms of its extreme coefficients satisfy
`N_{E/F}(c_0) = (-1)^{[E:F] k} N_{E/F}(c_k)`. -/
theorem norm_eq_of_finrank_ker_sigmaPolyEval_eq [Finite F] [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {k : ℕ} {c : Fin (k + 1) → E} (hc : c ≠ 0)
    (hker : Module.finrank F (LinearMap.ker (sigmaPolyEval σ k c)) = k) :
    Algebra.norm F (c 0) =
      (-1 : F) ^ (Module.finrank F E * k) * Algebra.norm F (c ⟨k, Nat.lt_succ_self k⟩) := by
  cases k with
  | zero =>
    simp
  | succ m =>
    have hck : c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ ≠ 0 :=
      leading_coeff_ne_zero_of_finrank_ker_eq hσ hc hker
    let b : Fin (m + 1) → E := fun i => -c i.castSucc / c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
    let B := Module.finBasisOfFinrankEq F (LinearMap.ker (sigmaPolyEval σ (m + 1) c)) hker
    let x : Fin (m + 1) → E := fun i => (B i).1
    have hx_lin : LinearIndependent F x :=
      B.linearIndependent.map' (LinearMap.ker (sigmaPolyEval σ (m + 1) c)).subtype
        (Submodule.ker_subtype _)
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
      Matrix.of fun i j => (σ ^ (j : ℕ)) (x i)
    have hMdet : M.det ≠ 0 := sigmaMoore_transpose_det_ne_zero hσ hx_lin
    have hx_eq : ∀ i : Fin (m + 1),
        (σ ^ (m + 1)) (x i) = ∑ l : Fin (m + 1), b l * (σ ^ (l : ℕ)) (x i) := by
      intro i
      have hmem : sigmaPolyEval σ (m + 1) c (x i) = 0 := (B i).2
      rw [sigmaPolyEval_apply, Fin.sum_univ_castSucc] at hmem
      have h1 : c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ * (σ ^ (m + 1)) (x i) =
          -∑ l : Fin (m + 1), c l.castSucc * (σ ^ (l : ℕ)) (x i) :=
        eq_neg_of_add_eq_zero_right hmem
      have h2 : (σ ^ (m + 1)) (x i) =
          (-∑ l : Fin (m + 1), c l.castSucc * (σ ^ (l : ℕ)) (x i)) /
            c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ :=
        eq_div_of_mul_eq hck (by rw [mul_comm]; exact h1)
      rw [h2, ← Finset.sum_neg_distrib, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp [b]
      ring
    have hMmap : M.map σ = M * sigmaCompanion (m + 1) b :=
      sigmaMoore_mul_sigmaCompanion b x hx_eq
    have hdet_eq : σ M.det = M.det * (sigmaCompanion (m + 1) b).det := by
      have h1 := congrArg Matrix.det hMmap
      rw [Matrix.det_mul] at h1
      have hmap : (M.map σ).det = σ M.det := by
        simpa using (σ.toRingHom.map_det M).symm
      rw [← hmap]
      exact h1
    have hCdet : (sigmaCompanion (m + 1) b).det =
        (-1 : E) ^ (m + 1) * (c 0 / c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) := by
      rw [sigmaCompanion_det (Nat.succ_pos m) b]
      have h0 : b ⟨0, Nat.succ_pos m⟩ = -c 0 / c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := rfl
      rw [Nat.succ_sub_one, h0, pow_succ]
      ring
    have hrel : σ M.det * c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ =
        M.det * ((-1 : E) ^ (m + 1) * c 0) := by
      rw [hdet_eq, hCdet]
      field_simp [hck]
    have hnorm := congrArg (Algebra.norm F) hrel
    simp only [map_mul, map_pow, hσ.norm_apply_self] at hnorm
    have hnormM : Algebra.norm F M.det ≠ 0 := by
      intro h0
      have hprod := hσ.norm_eq_prod_fin M.det
      rw [h0, map_zero] at hprod
      have hne : (∏ j : Fin (Module.finrank F E), (σ ^ (j : ℕ)) M.det) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => (map_ne_zero (σ ^ (j : ℕ))).mpr hMdet
      exact hne hprod.symm
    have hcancel : Algebra.norm F (c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) =
        Algebra.norm F (-1 : E) ^ (m + 1) * Algebra.norm F (c 0) :=
      mul_left_cancel₀ hnormM hnorm
    have hneg1 : Algebra.norm F (-1 : E) = (-1 : F) ^ Module.finrank F E := by
      have h : (-1 : E) = algebraMap F E (-1) := by simp
      rw [h, Algebra.norm_algebraMap]
    rw [hneg1, ← pow_mul] at hcancel
    calc Algebra.norm F (c 0)
        = (-1 : F) ^ (Module.finrank F E * (m + 1)) *
            ((-1 : F) ^ (Module.finrank F E * (m + 1)) * Algebra.norm F (c 0)) := by
          rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      _ = (-1 : F) ^ (Module.finrank F E * (m + 1)) *
            Algebra.norm F (c ⟨m + 1, Nat.lt_succ_self (m + 1)⟩) := by
          rw [hcancel]

end GowTheorem

section MaxKernelCriterion

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma sigmaMoore_map_pow {σ : E ≃ₐ[F] E} {k : ℕ}
    {M C : Matrix (Fin k) (Fin k) E} (hMC : M.map σ = M * C) (m : ℕ) :
    M.map (σ ^ m) = M * companionProd σ C m := by
  induction m with
  | zero =>
    ext i j
    simp
  | succ m ih =>
    have hcomp : M.map (σ ^ (m + 1)) = (M.map σ).map (σ ^ m) := by
      ext i j
      simp only [Matrix.map_apply, pow_succ, AlgEquiv.mul_apply]
    rw [hcomp, hMC, companionProd_succ, ← Matrix.mul_assoc, ← ih]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]

private lemma companionProd_succ_left {σ : E ≃ₐ[F] E} {k : ℕ}
    (C : Matrix (Fin k) (Fin k) E) (m : ℕ) :
    companionProd σ C (m + 1) = C * (companionProd σ C m).map σ := by
  induction m with
  | zero =>
    rw [companionProd_one, companionProd_zero]
    have h1 : (1 : Matrix (Fin k) (Fin k) E).map σ = 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [h1, Matrix.mul_one]
  | succ m ih =>
    calc companionProd σ C (m + 2)
        = companionProd σ C (m + 1) * C.map (σ ^ (m + 1)) := companionProd_succ σ C (m + 1)
      _ = (C * (companionProd σ C m).map σ) * C.map (σ ^ (m + 1)) := by rw [ih]
      _ = C * ((companionProd σ C m).map σ * C.map (σ ^ (m + 1))) := Matrix.mul_assoc _ _ _
      _ = C * (companionProd σ C m * C.map (σ ^ m)).map σ := by
          congr 1
          ext i j
          simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, pow_succ',
            AlgEquiv.mul_apply]
      _ = C * (companionProd σ C (m + 1)).map σ := by rw [companionProd_succ]

private lemma mem_ker_snoc_iff {σ : E ≃ₐ[F] E} {k : ℕ} (a : Fin k → E) (x : E) :
    x ∈ LinearMap.ker (sigmaPolyEval σ k (Fin.snoc a (-1))) ↔
      (σ ^ k) x = ∑ i : Fin k, a i * (σ ^ (i : ℕ)) x := by
  rw [LinearMap.mem_ker, sigmaPolyEval_apply, Fin.sum_univ_castSucc, Fin.snoc_last]
  simp only [Fin.snoc_castSucc, Fin.val_castSucc, Fin.val_last, neg_one_mul]
  constructor
  · intro h
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h)).symm
  · intro h
    rw [h]
    ring

private def companionFixedSubmodule (σ : E ≃ₐ[F] E) (k : ℕ) (a : Fin k → E) :
    Submodule F (Fin k → E) where
  carrier := {w : Fin k → E | Matrix.vecMul w (sigmaCompanion k a) = fun j => σ (w j)}
  zero_mem' := by
    ext j
    simp
  add_mem' := by
    intro u v hu hv
    ext j
    simp only [Set.mem_ofPred_eq] at hu hv ⊢
    rw [Matrix.add_vecMul, Pi.add_apply, hu, hv, Pi.add_apply, map_add]
  smul_mem' := by
    intro r w hw
    ext j
    simp only [Set.mem_ofPred_eq] at hw ⊢
    have hsmul : Matrix.vecMul (r • w) (sigmaCompanion k a) =
        r • Matrix.vecMul w (sigmaCompanion k a) := by
      ext l
      simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, Algebra.smul_def, Finset.mul_sum,
        mul_assoc]
    rw [hsmul, hw, Pi.smul_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def, map_mul,
      σ.commutes r]

private lemma mem_companionFixedSubmodule {σ : E ≃ₐ[F] E} {k : ℕ} {a : Fin k → E}
    {w : Fin k → E} :
    w ∈ companionFixedSubmodule σ k a ↔
      Matrix.vecMul w (sigmaCompanion k a) = fun j => σ (w j) := Iff.rfl

private lemma mem_companionFixedSubmodule_coord {σ : E ≃ₐ[F] E} {k : ℕ} (hk : 0 < k)
    (a : Fin k → E) {w : Fin k → E} (hw : w ∈ companionFixedSubmodule σ k a) :
    ∀ j : Fin k, w j = (σ ^ (j : ℕ)) (w ⟨0, hk⟩) := by
  intro j
  rcases j with ⟨n, hn⟩
  induction n with
  | zero => simp
  | succ n ih =>
    have hn' : n < k := by omega
    have hstep := congrFun (mem_companionFixedSubmodule.mp hw) ⟨n, hn'⟩
    simp only [Matrix.vecMul, dotProduct, sigmaCompanion_apply] at hstep
    have hne : n + 1 ≠ k := by omega
    simp only [hne, ↓reduceIte] at hstep
    rw [Finset.sum_eq_single ⟨n + 1, hn⟩] at hstep
    · simp only [↓reduceIte, mul_one] at hstep
      rw [hstep, ih hn', pow_succ', AlgEquiv.mul_apply]
    · intro l _ hl
      have hne' : n + 1 ≠ l.1 := fun h => hl (Fin.ext h.symm)
      simp only [hne', ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

private def companionFixedEquivKer (σ : E ≃ₐ[F] E) {k : ℕ} (hk : 0 < k) (a : Fin k → E) :
    companionFixedSubmodule σ k a ≃ₗ[F] LinearMap.ker (sigmaPolyEval σ k (Fin.snoc a (-1))) where
  toFun := fun w => ⟨w.1 ⟨0, hk⟩, by
    rw [mem_ker_snoc_iff]
    have hlast := congrFun (mem_companionFixedSubmodule.mp w.2) ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
    simp only [Matrix.vecMul, dotProduct, sigmaCompanion_apply] at hlast
    have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
    simp only [hk1, ↓reduceIte] at hlast
    have hcoord := mem_companionFixedSubmodule_coord hk a w.2
    have h1 : σ (w.1 ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩) = (σ ^ k) (w.1 ⟨0, hk⟩) := by
      rw [hcoord ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩, ← AlgEquiv.mul_apply, ← pow_succ', hk1]
    rw [← h1, ← hlast]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoord i, mul_comm]⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  invFun := fun x => ⟨fun j => (σ ^ (j : ℕ)) x.1, by
    rw [mem_companionFixedSubmodule]
    ext j
    simp only [Matrix.vecMul, dotProduct, sigmaCompanion_apply]
    by_cases hj : j.1 + 1 = k
    · simp only [hj, ↓reduceIte]
      have hmem := (mem_ker_snoc_iff a x.1).mp x.2
      have hpow : σ ((σ ^ (j : ℕ)) x.1) = (σ ^ k) x.1 := by
        rw [← AlgEquiv.mul_apply, ← pow_succ', hj]
      rw [hpow, hmem]
      refine Finset.sum_congr rfl fun l _ => mul_comm _ _
    · simp only [hj, ↓reduceIte]
      have hjlt : j.1 + 1 < k := by omega
      rw [Finset.sum_eq_single ⟨j.1 + 1, hjlt⟩]
      · simp only [↓reduceIte, mul_one, pow_succ', AlgEquiv.mul_apply]
      · intro l _ hl
        have hne : j.1 + 1 ≠ l.1 := fun h => hl (Fin.ext h.symm)
        simp only [hne, ↓reduceIte, mul_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h⟩
  left_inv := fun w => by
    ext j
    exact (mem_companionFixedSubmodule_coord hk a w.2 j).symm
  right_inv := fun x => by
    ext
    simp

private lemma traceVec_mem_companionFixedSubmodule [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {k : ℕ} (a : Fin k → E)
    (hAn : companionProd σ (sigmaCompanion k a) (Module.finrank F E) = 1) (v : Fin k → E) :
    (fun j => ∑ r ∈ Finset.range (Module.finrank F E),
      (σ ^ (-(r : ℤ))) (Matrix.vecMul v (companionProd σ (sigmaCompanion k a) r) j)) ∈
      companionFixedSubmodule σ k a := by
  set n := Module.finrank F E
  set C := sigmaCompanion k a
  let u : ℕ → Fin k → E := fun r j => (σ ^ (-(r : ℤ))) (Matrix.vecMul v (companionProd σ C r) j)
  have hstep : ∀ r : ℕ, Matrix.vecMul (u r) C = fun j => σ (u (r + 1) j) := by
    intro r
    ext j
    change ∑ l : Fin k, (σ ^ (-(r : ℤ))) (Matrix.vecMul v (companionProd σ C r) l) * C l j =
      σ ((σ ^ (-((r + 1 : ℕ) : ℤ))) (Matrix.vecMul v (companionProd σ C (r + 1)) j))
    have hCeq : ∀ l : Fin k, C l j = (σ ^ (-(r : ℤ))) ((C.map (σ ^ r)) l j) := by
      intro l
      simp only [Matrix.map_apply]
      change C l j = (σ ^ (-(r : ℤ)) * σ ^ (r : ℤ)) (C l j)
      rw [← zpow_add, neg_add_cancel, zpow_zero, AlgEquiv.one_apply]
    have h1 :
        ∑ l : Fin k, (σ ^ (-(r : ℤ))) (Matrix.vecMul v (companionProd σ C r) l) * C l j =
          (σ ^ (-(r : ℤ)))
            (∑ l : Fin k, Matrix.vecMul v (companionProd σ C r) l * (C.map (σ ^ r)) l j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, ← hCeq l]
    rw [h1]
    have h2 :
        ∑ l : Fin k, Matrix.vecMul v (companionProd σ C r) l * (C.map (σ ^ r)) l j =
          Matrix.vecMul v (companionProd σ C (r + 1)) j := by
      rw [companionProd_succ, ← Matrix.vecMul_vecMul]
      rfl
    rw [h2]
    change (σ ^ (-(r : ℤ))) _ = (σ * σ ^ (-((r + 1 : ℕ) : ℤ))) _
    have hexp : σ * σ ^ (-((r + 1 : ℕ) : ℤ)) = σ ^ (-(r : ℤ)) := by
      calc σ * σ ^ (-((r + 1 : ℕ) : ℤ))
          = σ ^ (1 : ℤ) * σ ^ (-((r + 1 : ℕ) : ℤ)) := by rw [zpow_one]
        _ = σ ^ ((1 : ℤ) + -((r + 1 : ℕ) : ℤ)) := (zpow_add σ 1 (-((r + 1 : ℕ) : ℤ))).symm
        _ = σ ^ (-(r : ℤ)) := by congr 1; push_cast; ring
    rw [hexp]
  have hun : u n = u 0 := by
    ext j
    simp only [u, hAn, companionProd_zero, Matrix.vecMul_one]
    have hzn : σ ^ (-(n : ℤ)) = 1 := by
      rw [zpow_neg, hσ.zpow_finrank_eq_one, inv_one]
    rw [hzn, Nat.cast_zero, neg_zero, zpow_zero]
  rw [mem_companionFixedSubmodule]
  ext j
  have hsum_vec : Matrix.vecMul (fun l => ∑ r ∈ Finset.range n, u r l) C =
      fun l => ∑ r ∈ Finset.range n, Matrix.vecMul (u r) C l := by
    ext l
    simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum_vec, map_sum]
  simp only [hstep]
  have hpos : 0 < n := Module.finrank_pos
  obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [hm, Finset.sum_range_succ, Finset.sum_range_succ']
  rw [← hm, hun, add_comm]

private lemma span_companionFixedSubmodule_eq_top [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {k : ℕ} (a : Fin k → E)
    (hAn : companionProd σ (sigmaCompanion k a) (Module.finrank F E) = 1) :
    Submodule.span E (companionFixedSubmodule σ k a : Set (Fin k → E)) = ⊤ := by
  set n := Module.finrank F E
  set C := sigmaCompanion k a
  set S : Submodule E (Fin k → E) :=
    Submodule.span E (companionFixedSubmodule σ k a : Set (Fin k → E))
  by_contra hne
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : Fin k → E, v₀ ∉ S := by
    by_contra hall
    push Not at hall
    exact hne (eq_top_iff.mpr fun v _ => hall v)
  let B := Module.Basis.ofVectorSpace E ((Fin k → E) ⧸ S)
  have hq0 : S.mkQ v₀ ≠ 0 := by
    intro h0
    exact hv₀ ((Submodule.Quotient.mk_eq_zero S).mp h0)
  have hrepr : B.repr (S.mkQ v₀) ≠ 0 := fun h => hq0 (B.repr.injective (by rw [h, map_zero]))
  obtain ⟨idx, hidx⟩ : ∃ idx, B.repr (S.mkQ v₀) idx ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hrepr (Finsupp.ext hall)
  let φ : (Fin k → E) →ₗ[E] E := (B.coord idx).comp S.mkQ
  have hφ_ne : φ v₀ ≠ 0 := hidx
  have hφ_W : ∀ w ∈ companionFixedSubmodule σ k a, φ w = 0 := by
    intro w hw
    change B.coord idx (S.mkQ w) = 0
    have hmem : w ∈ S := Submodule.subset_span hw
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hmem, map_zero]
  let c : Fin k → E := fun j => φ (Pi.single j 1)
  have hφ_eq : ∀ w : Fin k → E, φ w = ∑ j : Fin k, w j * c j := by
    intro w
    have hw : w = ∑ j : Fin k, w j • Pi.single j (1 : E) := by
      ext l
      simp [Pi.single_apply]
    conv_lhs => rw [hw]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by simp [c]
  have hc_zero : ∀ i : Fin k, c i = 0 := by
    intro i
    let τ : Fin n → (E →ₐ[F] E) := fun r => (σ ^ (-(r.1 : ℤ))).toAlgHom
    have hτ_inj : Function.Injective τ := by
      intro r₁ r₂ hr
      have heq : σ ^ (-(r₁.1 : ℤ)) = σ ^ (-(r₂.1 : ℤ)) :=
        AlgEquiv.ext fun x => AlgHom.congr_fun hr x
      have hpos_eq : σ ^ r₁.1 = σ ^ r₂.1 := by
        have hinv := congrArg Inv.inv heq
        simpa [zpow_neg, zpow_natCast] using hinv
      exact hσ.pow_injective_fin hpos_eq
    have hlin : LinearIndependent E (fun r : Fin n => (τ r).toLinearMap) :=
      (linearIndependent_algHom_toLinearMap F E E).comp τ hτ_inj
    let α : Fin n → E := fun r =>
      ∑ j : Fin k, (σ ^ (-(r.1 : ℤ))) (companionProd σ C r.1 i j) * c j
    have hcomb : ∑ r : Fin n, α r • (τ r).toLinearMap = 0 := by
      ext lam
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
      have hmem := traceVec_mem_companionFixedSubmodule hσ a hAn (Pi.single i lam)
      have h0 := hφ_W _ hmem
      rw [hφ_eq] at h0
      rw [← h0]
      have hvec : ∀ (r : ℕ) (j : Fin k),
          Matrix.vecMul (Pi.single i lam) (companionProd σ C r) j =
            lam * companionProd σ C r i j := by
        intro r j
        simp [Matrix.vecMul, dotProduct, Pi.single_apply]
      calc ∑ r : Fin n, α r * (τ r).toLinearMap lam
          = ∑ r : Fin n, ∑ j : Fin k,
              (σ ^ (-(r.1 : ℤ))) lam *
                (σ ^ (-(r.1 : ℤ))) (companionProd σ C r.1 i j) * c j := by
            refine Finset.sum_congr rfl fun r _ => ?_
            simp only [α, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            change (σ ^ (-(r.1 : ℤ))) (companionProd σ C r.1 i j) * c j *
              (σ ^ (-(r.1 : ℤ))) lam = _
            ring
        _ = ∑ j : Fin k, ∑ r : Fin n,
              (σ ^ (-(r.1 : ℤ))) (lam * companionProd σ C r.1 i j) * c j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
            rw [map_mul]
        _ = ∑ j : Fin k, (∑ r ∈ Finset.range n,
              (σ ^ (-(r : ℤ)))
                (Matrix.vecMul (Pi.single i lam) (companionProd σ C r) j)) * c j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul,
              Fin.sum_univ_eq_sum_range (fun r =>
                (σ ^ (-(r : ℤ))) (lam * companionProd σ C r i j) * c j)]
            refine Finset.sum_congr rfl fun r _ => by rw [hvec]
    have hα0 : α ⟨0, Module.finrank_pos⟩ = 0 :=
      (linearIndependent_iff'.mp hlin) Finset.univ α hcomb ⟨0, Module.finrank_pos⟩
        (Finset.mem_univ _)
    simp only [α, companionProd_zero, Nat.cast_zero, neg_zero, zpow_zero, AlgEquiv.one_apply,
      Matrix.one_apply] at hα0
    simpa using hα0
  apply hφ_ne
  rw [hφ_eq]
  exact Finset.sum_eq_zero fun j _ => by rw [hc_zero j, mul_zero]

/-- A monic $\sigma$-linearized polynomial
$a_0 x + \cdots + a_{k-1} x^{\sigma^{k-1}} - x^{\sigma^k}$ over a finite field extension `E / F`
with `Gal(E/F) = ⟨σ⟩` has maximum `F`-kernel dimension `k` if and only if its companion-matrix
Frobenius product equals the identity matrix. -/
theorem finrank_ker_eq_iff_companionProd_eq_one [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {k : ℕ} (a : Fin k → E) :
    Module.finrank F (LinearMap.ker (sigmaPolyEval σ k (Fin.snoc a (-1)))) = k ↔
      companionProd σ (sigmaCompanion k a) (Module.finrank F E) = 1 := by
  cases k with
  | zero =>
    constructor
    · intro _
      exact Subsingleton.elim _ _
    · intro _
      have hker : LinearMap.ker (sigmaPolyEval σ 0 (Fin.snoc a (-1))) = ⊥ := by
        ext x
        rw [mem_ker_snoc_iff]
        simp
      rw [hker, finrank_bot]
  | succ m =>
    constructor
    · intro hker
      let B := Module.finBasisOfFinrankEq F
        (LinearMap.ker (sigmaPolyEval σ (m + 1) (Fin.snoc a (-1)))) hker
      let x : Fin (m + 1) → E := fun i => (B i).1
      have hx_lin : LinearIndependent F x :=
        B.linearIndependent.map'
          (LinearMap.ker (sigmaPolyEval σ (m + 1) (Fin.snoc a (-1)))).subtype
          (Submodule.ker_subtype _)
      let M : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
        Matrix.of fun i j => (σ ^ (j : ℕ)) (x i)
      have hMdet : M.det ≠ 0 := sigmaMoore_transpose_det_ne_zero hσ hx_lin
      have hMC : M.map σ = M * sigmaCompanion (m + 1) a :=
        sigmaMoore_mul_sigmaCompanion a x fun i => (mem_ker_snoc_iff a (x i)).mp (B i).2
      have hMn := sigmaMoore_map_pow hMC (Module.finrank F E)
      have hM1 : M.map (σ ^ Module.finrank F E) = M := by
        ext i j
        simp only [Matrix.map_apply, hσ.pow_finrank_eq_one, AlgEquiv.one_apply]
      rw [hM1] at hMn
      have hinv : IsUnit M.det := isUnit_iff_ne_zero.mpr hMdet
      calc companionProd σ (sigmaCompanion (m + 1) a) (Module.finrank F E)
          = (M⁻¹ * M) * companionProd σ (sigmaCompanion (m + 1) a) (Module.finrank F E) := by
            rw [Matrix.nonsing_inv_mul M hinv, Matrix.one_mul]
        _ = M⁻¹ * (M * companionProd σ (sigmaCompanion (m + 1) a) (Module.finrank F E)) := by
            rw [Matrix.mul_assoc]
        _ = M⁻¹ * M := by rw [← hMn]
        _ = 1 := Matrix.nonsing_inv_mul M hinv
    · intro hAn
      have hc_ne : (Fin.snoc a (-1) : Fin (m + 2) → E) ≠ 0 := by
        intro h0
        have hlast := congrFun h0 (Fin.last (m + 1))
        simp at hlast
      have hle : Module.finrank F (LinearMap.ker (sigmaPolyEval σ (m + 1) (Fin.snoc a (-1)))) ≤
          m + 1 := finrank_ker_sigmaPolyEval_le hσ hc_ne
      have hspan := span_companionFixedSubmodule_eq_top hσ a hAn
      obtain ⟨s, hs_sub, hspan_s, hlin_s⟩ :=
        exists_linearIndependent E (companionFixedSubmodule σ (m + 1) a : Set (Fin (m + 1) → E))
      rw [hspan] at hspan_s
      let bE : Module.Basis s E (Fin (m + 1) → E) :=
        Module.Basis.mk hlin_s (by rw [Subtype.range_coe]; exact hspan_s.ge)
      have hcard_s : Nat.card s = m + 1 := by
        have hfin := Module.finrank_eq_nat_card_basis bE
        simpa [Module.finrank_fin_fun] using hfin.symm
      have hlin_F : LinearIndependent F ((↑) : s → Fin (m + 1) → E) :=
        hlin_s.restrict_scalars' F
      let g : s → companionFixedSubmodule σ (m + 1) a := fun y => ⟨y.1, hs_sub y.2⟩
      have hlin_W : LinearIndependent F g :=
        LinearIndependent.of_comp (companionFixedSubmodule σ (m + 1) a).subtype hlin_F
      have : Finite s := Subtype.finite
      have := Fintype.ofFinite s
      have hge_W : m + 1 ≤ Module.finrank F (companionFixedSubmodule σ (m + 1) a) := by
        have hcard_le := hlin_W.fintype_card_le_finrank
        rwa [← Nat.card_eq_fintype_card, hcard_s] at hcard_le
      have hge : m + 1 ≤
          Module.finrank F (LinearMap.ker (sigmaPolyEval σ (m + 1) (Fin.snoc a (-1)))) := by
        rwa [(companionFixedEquivKer σ (Nat.succ_pos m) a).finrank_eq] at hge_W
      omega

/-- The companion-matrix Frobenius product `A_n` equals the identity matrix if and only if it fixes
the first standard basis vector `e_0`. -/
theorem companionProd_eq_one_iff_mulVec_e0 [Finite E] {σ : E ≃ₐ[F] E}
    (hσ : IsGalGenerator F E σ) {k : ℕ} (hk : 0 < k) (a : Fin k → E) :
    companionProd σ (sigmaCompanion k a) (Module.finrank F E) = 1 ↔
      (companionProd σ (sigmaCompanion k a) (Module.finrank F E)).mulVec
        (Pi.single ⟨0, hk⟩ 1) = Pi.single ⟨0, hk⟩ 1 := by
  set n := Module.finrank F E
  set C := sigmaCompanion k a
  set A := companionProd σ C n
  constructor
  · intro hA
    rw [hA, Matrix.one_mulVec]
  · intro he0
    have hcomm : A * C = C * A.map σ := by
      have h1 : companionProd σ C (n + 1) = A * C := by
        rw [companionProd_succ]
        have hC1 : C.map (σ ^ n) = C := by
          ext i j
          simp only [Matrix.map_apply]
          dsimp only [n]
          rw [hσ.pow_finrank_eq_one, AlgEquiv.one_apply]
        rw [hC1]
      rw [← h1]
      exact companionProd_succ_left C n
    have hC_shift : ∀ (j : ℕ) (hj : j < k) (hj1 : j + 1 < k),
        C.mulVec (Pi.single ⟨j, hj⟩ 1) = Pi.single ⟨j + 1, hj1⟩ 1 := by
      intro j hj hj1
      ext i
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [C]
      rw [sigmaCompanion_apply]
      have hne : j + 1 ≠ k := by omega
      simp only [hne, ↓reduceIte]
      by_cases hi : i = ⟨j + 1, hj1⟩
      · subst hi; simp
      · have hne' : j + 1 ≠ i.1 := fun h => hi (Fin.ext h.symm)
        simp only [hne', hi, ↓reduceIte]
    have hA_basis : ∀ (j : ℕ) (hj : j < k),
        A.mulVec (Pi.single ⟨j, hj⟩ 1) = Pi.single ⟨j, hj⟩ 1 := by
      intro j
      induction j with
      | zero =>
        intro _
        exact he0
      | succ j ih =>
        intro hj1
        have hj : j < k := by omega
        have hmap_single : (A.map σ).mulVec (Pi.single ⟨j, hj⟩ 1) = Pi.single ⟨j, hj⟩ 1 := by
          ext i
          have hcol : (A.map σ).mulVec (Pi.single ⟨j, hj⟩ 1) i =
              σ (A.mulVec (Pi.single ⟨j, hj⟩ 1) i) := by
            simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [hcol, ih hj]
          by_cases hi : i = ⟨j, hj⟩
          · subst hi; simp
          · simp [hi]
        calc A.mulVec (Pi.single ⟨j + 1, hj1⟩ 1)
            = A.mulVec (C.mulVec (Pi.single ⟨j, hj⟩ 1)) := by rw [hC_shift j hj hj1]
          _ = (A * C).mulVec (Pi.single ⟨j, hj⟩ 1) := by rw [Matrix.mulVec_mulVec]
          _ = (C * A.map σ).mulVec (Pi.single ⟨j, hj⟩ 1) := by rw [hcomm]
          _ = C.mulVec ((A.map σ).mulVec (Pi.single ⟨j, hj⟩ 1)) := by rw [Matrix.mulVec_mulVec]
          _ = C.mulVec (Pi.single ⟨j, hj⟩ 1) := by rw [hmap_single]
          _ = Pi.single ⟨j + 1, hj1⟩ 1 := hC_shift j hj hj1
    ext i j
    have hj := congrFun (hA_basis j.1 j.2) i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.one_apply] at hj ⊢
    exact hj

end MaxKernelCriterion

section CoprimeSubspaceBound

/-- If `K` and `L` are subfields of `M` over `F` with coprime degrees `[K : F]` and `[L : F]`
whose product equals `[M : F]`, then for any `K`-subspace `U'` of `M`, the `F`-dimension of the
intersection `U' ∩ L` is at most the `K`-dimension of `U'`. -/
theorem finrank_inter_le_of_coprime
    {F K L M : Type*} [Field F] [Field K] [Field L] [Field M]
    [Algebra F K] [Algebra F L] [Algebra F M] [Algebra K M] [Algebra L M]
    [IsScalarTower F K M] [IsScalarTower F L M]
    [Module.Finite F K] [Module.Finite F L] [Module.Finite F M]
    (hcop : Nat.Coprime (Module.finrank F K) (Module.finrank F L))
    (hM : Module.finrank F M = Module.finrank F K * Module.finrank F L)
    (U' : Submodule K M) :
    Module.finrank F ((U'.restrictScalars F).comap ((Algebra.linearMap L M).restrictScalars F)) ≤
      Module.finrank K U' := by
  classical
  set s := Module.finrank F K
  set n := Module.finrank F L
  let K' : IntermediateField F M := (IsScalarTower.toAlgHom F K M).fieldRange
  let L' : IntermediateField F M := (IsScalarTower.toAlgHom F L M).fieldRange
  have hfinK' : Module.finrank F K' = s :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F K M)).toLinearEquiv.finrank_eq.symm
  have hfinL' : Module.finrank F L' = n :=
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom F L M)).toLinearEquiv.finrank_eq.symm
  let S : IntermediateField F M := K' ⊔ L'
  have hK'_dvd : s ∣ Module.finrank F S := by
    let : Algebra K' S := RingHom.toAlgebra (IntermediateField.inclusion le_sup_left).toRingHom
    have : IsScalarTower F K' S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hmul := Module.finrank_mul_finrank F K' S
    rw [hfinK'] at hmul
    exact ⟨Module.finrank K' S, hmul.symm⟩
  have hL'_dvd : n ∣ Module.finrank F S := by
    let : Algebra L' S := RingHom.toAlgebra (IntermediateField.inclusion le_sup_right).toRingHom
    have : IsScalarTower F L' S := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have hmul := Module.finrank_mul_finrank F L' S
    rw [hfinL'] at hmul
    exact ⟨Module.finrank L' S, hmul.symm⟩
  have hsn_dvd : s * n ∣ Module.finrank F S := hcop.mul_dvd_of_dvd_of_dvd hK'_dvd hL'_dvd
  have hS_pos : 0 < Module.finrank F S := Module.finrank_pos
  have hS_le : Module.finrank F S ≤ s * n := by
    rw [← hM]
    exact Submodule.finrank_le S.toSubmodule
  have hS_eq : Module.finrank F S = Module.finrank F M := by
    have hge := Nat.le_of_dvd hS_pos hsn_dvd
    omega
  have hS_top : S = ⊤ := by
    have hsub : S.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq hS_eq
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    change x ∈ S.toSubmodule
    rw [hsub]
    trivial
  let e : Module.Basis (Fin s) F K := Module.finBasis F K
  let f : Fin s → M := fun i => algebraMap K M (e i)
  let W : Submodule L M := Submodule.span L (Set.range f)
  have hK_mem : ∀ k : K, algebraMap K M k ∈ W := by
    intro k
    have hk : algebraMap K M k = algebraMap K M (∑ i : Fin s, e.repr k i • e i) :=
      congrArg (algebraMap K M) (e.sum_repr k).symm
    rw [hk, map_sum]
    refine Submodule.sum_mem W fun i _ => ?_
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F K M,
      IsScalarTower.algebraMap_apply F L M, ← Algebra.smul_def]
    exact Submodule.smul_mem W (algebraMap F L (e.repr k i)) (Submodule.subset_span ⟨i, rfl⟩)
  have hW_one : (1 : M) ∈ W := by
    simpa [map_one] using hK_mem 1
  have hW_mul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩ y hy
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        simpa [f, map_mul] using hK_mem (e i * e j)
      · rw [mul_zero]; exact W.zero_mem
      · intro a b _ _ ha hb
        rw [mul_add]; exact W.add_mem ha hb
      · intro l a _ ha
        rw [mul_smul_comm]; exact W.smul_mem l ha
    · intro y _; rw [zero_mul]; exact W.zero_mem
    · intro a b _ _ ha hb y hy
      rw [add_mul]; exact W.add_mem (ha y hy) (hb y hy)
    · intro l a _ ha y hy
      rw [smul_mul_assoc]; exact W.smul_mem l (ha y hy)
  have hW_inv : ∀ x ∈ W, x⁻¹ ∈ W := by
    intro x hx
    by_cases hx0 : x = 0
    · rw [hx0, inv_zero]; exact W.zero_mem
    · let WF : Submodule F M := W.restrictScalars F
      let μ : WF →ₗ[F] WF :=
        { toFun := fun y => ⟨x * y.1, hW_mul x hx y.1 y.2⟩
          map_add' := fun a b => by ext; simp [mul_add]
          map_smul' := fun r a => by ext; simp [Algebra.smul_def]; ring }
      have hinj : Function.Injective μ := by
        intro a b hab
        ext
        exact mul_left_cancel₀ hx0 (congrArg Subtype.val hab)
      have hsurj : Function.Surjective μ := LinearMap.injective_iff_surjective.mp hinj
      obtain ⟨u, hu⟩ := hsurj ⟨1, hW_one⟩
      have hxu : x * u.1 = 1 := congrArg Subtype.val hu
      have hu_eq : u.1 = x⁻¹ := by
        calc u.1 = x⁻¹ * (x * u.1) := by rw [← mul_assoc, inv_mul_cancel₀ hx0, one_mul]
          _ = x⁻¹ := by rw [hxu, mul_one]
      rw [← hu_eq]
      exact u.2
  let I : IntermediateField F M :=
    { carrier := (W : Set M)
      mul_mem' := fun ha hb => hW_mul _ ha _ hb
      one_mem' := hW_one
      add_mem' := fun ha hb => W.add_mem ha hb
      zero_mem' := W.zero_mem
      algebraMap_mem' := fun r => by
        rw [IsScalarTower.algebraMap_apply F K M]
        exact hK_mem (algebraMap F K r)
      inv_mem' := hW_inv }
  have hK'_le : K' ≤ I := by
    rintro _ ⟨k, rfl⟩
    exact hK_mem k
  have hL'_le : L' ≤ I := by
    rintro _ ⟨l, rfl⟩
    change algebraMap L M l ∈ W
    have : algebraMap L M l = l • (1 : M) := by rw [Algebra.smul_def, mul_one]
    rw [this]
    exact W.smul_mem l hW_one
  have hW_top : W = ⊤ := by
    have hI_top : I = ⊤ := top_unique (hS_top ▸ sup_le hK'_le hL'_le)
    ext x
    simp only [Submodule.mem_top, iff_true]
    change x ∈ I
    rw [hI_top]
    trivial
  have hfin_LM : Module.finrank L M = s := by
    have hmul := Module.finrank_mul_finrank F L M
    rw [hM] at hmul
    have hn_pos : 0 < n := Module.finrank_pos
    exact Nat.eq_of_mul_eq_mul_left hn_pos (by linarith)
  have hf_lin : LinearIndependent L f := by
    have : Module.Finite L M := Module.Finite.of_restrictScalars_finite F L M
    exact linearIndependent_of_top_le_span_of_card_eq_finrank hW_top.ge (by simp [hfin_LM])
  set U : Submodule F L :=
    (U'.restrictScalars F).comap ((Algebra.linearMap L M).restrictScalars F)
  let bU := Module.finBasis F U
  let v : Fin (Module.finrank F U) → U' := fun i => ⟨algebraMap L M (bU i).1, (bU i).2⟩
  have hv_lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hM0 : ∑ i : Fin (Module.finrank F U),
        algebraMap K M (g i) * algebraMap L M (bU i).1 = 0 := by
      have := congrArg Subtype.val hg
      simpa [v, Algebra.smul_def] using this
    have hswap : ∑ j : Fin s,
        (∑ i : Fin (Module.finrank F U), (e.repr (g i) j) • (bU i).1) • f j = 0 := by
      calc ∑ j : Fin s,
            (∑ i : Fin (Module.finrank F U), (e.repr (g i) j) • (bU i).1) • f j
          = ∑ j : Fin s, ∑ i : Fin (Module.finrank F U),
              algebraMap F M (e.repr (g i) j) * algebraMap L M (bU i).1 * f j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Algebra.smul_def, Algebra.smul_def, map_mul,
              ← IsScalarTower.algebraMap_apply F L M]
        _ = ∑ i : Fin (Module.finrank F U), ∑ j : Fin s,
              algebraMap F M (e.repr (g i) j) * f j * algebraMap L M (bU i).1 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin (Module.finrank F U),
              algebraMap K M (g i) * algebraMap L M (bU i).1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_mul]
            congr 1
            conv_rhs => rw [← e.sum_repr (g i)]
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F K M]
        _ = 0 := hM0
    have hcoeff : ∀ j : Fin s,
        ∑ i : Fin (Module.finrank F U), (e.repr (g i) j) • (bU i).1 = 0 :=
      Fintype.linearIndependent_iff.mp hf_lin _ hswap
    have hbU_lin : LinearIndependent F (fun i : Fin (Module.finrank F U) => (bU i).1) :=
      bU.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
    have hrepr0 : ∀ i : Fin (Module.finrank F U), ∀ j : Fin s, e.repr (g i) j = 0 := by
      intro i j
      exact Fintype.linearIndependent_iff.mp hbU_lin (fun i => e.repr (g i) j) (hcoeff j) i
    intro i
    apply e.repr.injective
    ext j
    simp [hrepr0 i j]
  have : Module.Finite K M := Module.Finite.of_restrictScalars_finite F K M
  simpa using hv_lin.fintype_card_le_finrank

end CoprimeSubspaceBound

end Papers.arxiv_2012_14861
