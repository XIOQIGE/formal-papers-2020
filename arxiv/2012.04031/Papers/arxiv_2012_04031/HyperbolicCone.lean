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

public import Papers.arxiv_2012_04031.ExtremalMatrix

import PaperLib.Analysis.NonlinearPotentialPDE.HessianConeAlgebra
import PaperLib.Analysis.NonlinearPotentialPDE.HessianGardingCone
import PaperLib.Analysis.NonlinearPotentialPDE.GardingConeDuality
import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous

/-!
# Hyperbolic Cones, Boundary Characterization, and Rolle Bounds for `arxiv-2012.04031`

Formalizes $H(c_k^n)$ and $H(e_k^n)$, Gårding's convexity and boundary theorem
(`lem:hyperbolic_boundary`), hyperbolicity and boundary characterization of $e_k^n$, and
Rolle's theorem bounds on negative coordinates (`revision.tex` L187-191, L344, L365, L418-430,
L1134+, L1235). Source discrepancies: none for these results.
-/

public section

namespace Papers.arxiv_2012_04031

open Matrix Polynomial Finset Filter Metric Set Topology

/-! ### 1. Observation L187-191: $\mathcal{S}^{n,k} \subseteq H(c_k^n)$ and $H(e_k^n)$ -/

private theorem elemSymmMatrix_eq_sum_principalMinor {n l : ℕ} (hl : l ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    TauCeti.PDE.elemSymmMatrix l A =
      ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard l, A.principalMinor s := by
  rw [TauCeti.PDE.elemSymmMatrix_eq_esymm_eigenvalues_pub hA l,
    ← Matrix.eigenEsymm_eq_sum_powersetCard A hA l,
    Matrix.eigenEsymm_eq_sum_principal_minors A hA hl]
  exact Finset.sum_congr rfl fun s _ ↦ (Matrix.principalMinor_def A s).symm

private theorem elemSymmMatrix_eq_eval_esymm {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} (hA : A.IsHermitian) (hv : IsEigenvalueVec A v) :
    TauCeti.PDE.elemSymmMatrix l A = MvPolynomial.eval v (MvPolynomial.esymm (Fin n) ℝ l) := by
  rw [TauCeti.PDE.elemSymmMatrix_eq_esymm_eigenvalues_pub hA l, eval_esymm_eq_sum]
  obtain ⟨_, hcp⟩ := (isEigenvalueVec_iff_charpoly v).mp hv
  have heig : Finset.univ.val.map v = Finset.univ.val.map hA.eigenvalues := by
    have h := congr_arg Polynomial.roots (hcp.symm.trans (by simpa using hA.charpoly_eq))
    simpa [Polynomial.roots_prod_X_sub_C_map] using h
  rw [← Finset.esymm_map_val hA.eigenvalues, ← Finset.esymm_map_val v, heig]

/-- **Inclusion $\mathcal{S}^{n,k} \subseteq H(c_k^n)$ (pointwise)**: every $k$-locally PSD
matrix belongs to $H(c_k^n)$. -/
theorem isKLocallyPosSemidef.mem_hyperbolicConeMat {n k : ℕ} (hkn : k ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : isKLocallyPosSemidef k X) :
    X ∈ hyperbolicConeMat n k := by
  rw [mem_hyperbolicConeMat_iff]; refine ⟨hX.isHermitian, fun l _ hlk ↦ ?_⟩
  rw [elemSymmMatrix_eq_sum_principalMinor (hlk.trans hkn) hX.isHermitian]
  exact Finset.sum_nonneg fun s hs ↦
    hX.principalMinor_nonneg_of_le hlk hkn (Finset.mem_powersetCard.mp hs).2

/-- **Inclusion $\mathcal{S}^{n,k} \subseteq H(c_k^n)$**: $\mathcal{S}^{n,k} \subseteq
H(c_k^n)$. -/
theorem isKLocallyPosSemidef_subset_hyperbolicConeMat {n k : ℕ} (hkn : k ≤ n) :
    {X : Matrix (Fin n) (Fin n) ℝ | isKLocallyPosSemidef k X} ⊆ hyperbolicConeMat n k :=
  fun _ hX ↦ hX.mem_hyperbolicConeMat hkn

/-- **Eigenvalue characterization of $H(c_k^n)$ via $H(e_k^n)$**: $X \in H(c_k^n) \iff v \in
H(e_k^n)$ for any eigenvalue vector $v$ of $X$. -/
theorem mem_hyperbolicConeMat_iff_eigenvalueVec {n k : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} {v : Fin n → ℝ} (hv : IsEigenvalueVec X v) :
    X ∈ hyperbolicConeMat n k ↔ v ∈ hyperbolicConeEsymm n k := by
  rw [mem_hyperbolicConeMat_iff, mem_hyperbolicConeEsymm_iff]
  rcases (isEigenvalueVec_def X v).mp hv with ⟨hX, _⟩
  refine ⟨fun ⟨_, hc⟩ l hl ↦ ?_, fun hvm ↦ ⟨hX, fun l _ hlk ↦ by
    rw [elemSymmMatrix_eq_eval_esymm hX hv]; exact hvm l hlk⟩⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · simp
  · rw [← elemSymmMatrix_eq_eval_esymm hX hv]; exact hc l hl1 hl

/-- **Eigenvalue image of $H(c_k^n)$ equals $H(e_k^n)$**: $v$ is an eigenvalue vector of some $X
\in H(c_k^n)$ if and only if $v \in H(e_k^n)$. -/
theorem isEigenvalueVec_mem_hyperbolicConeMat_iff (n k : ℕ) (v : Fin n → ℝ) :
    (∃ X ∈ hyperbolicConeMat n k, IsEigenvalueVec X v) ↔ v ∈ hyperbolicConeEsymm n k :=
  ⟨fun ⟨_, hX, hv⟩ ↦ (mem_hyperbolicConeMat_iff_eigenvalueVec hv).mp hX, fun hv ↦
    ⟨Matrix.diagonal v, (mem_hyperbolicConeMat_iff_eigenvalueVec
      (isEigenvalueVec_diagonal v)).mpr hv, isEigenvalueVec_diagonal v⟩⟩

/-- Eigenvalue vectors of matrices in $\mathcal{S}^{n,k}$ lie in $H(e_k^n)$ ($k \le n$). -/
theorem isKLocallyPosSemidef.eigenvalueVec_mem_hyperbolicConeEsymm {n k : ℕ} (hkn : k ≤ n)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : isKLocallyPosSemidef k X) {v : Fin n → ℝ}
    (hv : IsEigenvalueVec X v) : v ∈ hyperbolicConeEsymm n k :=
  (mem_hyperbolicConeMat_iff_eigenvalueVec hv).mp (hX.mem_hyperbolicConeMat hkn)

private theorem hyperbolicConeMat_eq_setOf (n k : ℕ) :
    hyperbolicConeMat n k =
      {A : Matrix (Fin n) (Fin n) ℝ | TauCeti.PDE.IsKAdmissibleMatrix k A} := by
  ext A; change A ∈ hyperbolicConeMat n k ↔ TauCeti.PDE.IsKAdmissibleMatrix k A
  rw [mem_hyperbolicConeMat_iff, TauCeti.PDE.isKAdmissibleMatrix_iff]

/-- $H(c_k^n)$ is convex ($k \le n$). -/
theorem convex_hyperbolicConeMat {n k : ℕ} (hkn : k ≤ n) : Convex ℝ (hyperbolicConeMat n k) := by
  rw [hyperbolicConeMat_eq_setOf]; exact TauCeti.PDE.convex_isKAdmissibleMatrix hkn

/-- $H(c_k^n)$ is closed. -/
theorem isClosed_hyperbolicConeMat (n k : ℕ) : IsClosed (hyperbolicConeMat n k) := by
  rw [hyperbolicConeMat_eq_setOf]; exact TauCeti.PDE.isClosed_isKAdmissibleMatrix k

/-- $H(e_k^n)$ is convex ($k \le n$). -/
theorem convex_hyperbolicConeEsymm {n k : ℕ} (hkn : k ≤ n) :
    Convex ℝ (hyperbolicConeEsymm n k) := by
  let L : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := Matrix.diagonal, map_add' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [h]
      map_smul' := fun _ _ ↦ by ext i j; by_cases h : i = j <;> simp [h] }
  rw [show hyperbolicConeEsymm n k = L ⁻¹' hyperbolicConeMat n k from Set.ext fun x ↦
    (mem_hyperbolicConeMat_iff_eigenvalueVec (isEigenvalueVec_diagonal x)).symm]
  exact (convex_hyperbolicConeMat hkn).linear_preimage L

private theorem continuous_eval_mvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.eval_C]; exact continuous_const
  | add _ _ hp hq => simp only [MvPolynomial.eval_add]; exact hp.add hq
  | mul_X _ i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply i)

/-- $H(e_k^n)$ is closed. -/
theorem isClosed_hyperbolicConeEsymm (n k : ℕ) : IsClosed (hyperbolicConeEsymm n k) := by
  rw [show hyperbolicConeEsymm n k = ⋂ l ∈ Finset.Iic k,
      {x : Fin n → ℝ | 0 ≤ MvPolynomial.eval x (MvPolynomial.esymm (Fin n) ℝ l)} by
    ext x; simp [mem_hyperbolicConeEsymm_iff]]
  exact isClosed_biInter fun l _ ↦ isClosed_le continuous_const (continuous_eval_mvPolynomial _)

/-- $H(e_k^n)$ is closed under vector addition ($k \le n$). -/
theorem hyperbolicConeEsymm_add {n k : ℕ} (hkn : k ≤ n) {x y : Fin n → ℝ}
    (hx : x ∈ hyperbolicConeEsymm n k) (hy : y ∈ hyperbolicConeEsymm n k) :
    x + y ∈ hyperbolicConeEsymm n k := by
  have h2 := mem_hyperbolicConeEsymm_smul (by norm_num : (0 : ℝ) ≤ 2)
    ((convex_hyperbolicConeEsymm hkn) hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rwa [show (2 : ℝ) • ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) = x + y by ext i; simp; ring] at h2

/-! ### 2. General Hyperbolicity Cone Theorem (`lem:hyperbolic_boundary`, L428-430) -/

private def ofRealVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℂ := fun i ↦ (x i : ℂ)

private noncomputable def linePolyC {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (x w : Fin n → ℂ) : ℂ[X] :=
  MvPolynomial.aeval (fun i ↦ C (x i) + C (w i) * X) (MvPolynomial.map Complex.ofRealHom p)

private theorem eval_map_ofReal {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    MvPolynomial.eval (ofRealVec x) (MvPolynomial.map Complex.ofRealHom p) =
      (MvPolynomial.eval x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ _ hp => simp [hp, ofRealVec]

private theorem eval_linePolyC {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x w : Fin n → ℂ) (z : ℂ) :
    (linePolyC p x w).eval z =
      MvPolynomial.eval (x + z • w) (MvPolynomial.map Complex.ofRealHom p) := by
  rw [linePolyC]; induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X _ _ hp =>
    simp only [map_mul, MvPolynomial.map_X, eval_mul, hp, MvPolynomial.aeval_X, eval_add,
      eval_C, eval_X, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

private theorem linePolyC_ofReal {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x w : Fin n → ℝ) :
    linePolyC p (ofRealVec x) (ofRealVec w) = (linePoly p x w).map Complex.ofRealHom := by
  rw [linePolyC, linePoly_def]; induction p using MvPolynomial.induction_on with
  | C _ => simp | add _ _ hp hq => simp [hp, hq]
  | mul_X _ _ hp =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, Polynomial.map_mul,
      Polynomial.map_add, Polynomial.map_C, Polynomial.map_X]; rw [hp]; simp [ofRealVec]

private theorem continuous_coeff_linePolyC {B : Type*} [TopologicalSpace B] {n : ℕ}
    (p : MvPolynomial (Fin n) ℝ) (x w : B → Fin n → ℂ)
    (hx : ∀ i, Continuous fun b ↦ x b i) (hw : ∀ i, Continuous fun b ↦ w b i) (j : ℕ) :
    Continuous fun b ↦ (linePolyC p (x b) (w b)).coeff j := by
  suffices h : ∀ (q : MvPolynomial (Fin n) ℂ) (j : ℕ), Continuous fun b ↦
      (MvPolynomial.aeval (fun i ↦ C (x b i) + C (w b i) * X) q).coeff j from h _ j
  intro q j; induction q using MvPolynomial.induction_on generalizing j with
  | C _ => simp only [MvPolynomial.aeval_C, Polynomial.algebraMap_eq]; exact continuous_const
  | add _ _ hp hq => simp only [map_add, coeff_add]; exact (hp j).add (hq j)
  | mul_X _ i hp =>
    have hmul (b) (f : ℂ[X]) : (f * (C (x b i) + C (w b i) * X)).coeff j =
        f.coeff j * x b i + (match j with | 0 => 0 | k + 1 => f.coeff k * w b i) := by
      rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]; cases j <;> simp [coeff_mul_X]
    simp only [map_mul, MvPolynomial.aeval_X, hmul]
    exact ((hp j).mul (hx i)).add
      (match j with | 0 => continuous_const | _ + 1 => (hp _).mul (hw i))

private theorem eval_smul_of_isHomogeneous {n d : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous d) (c : R) (x : Fin n → R) :
    MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [← p.support_sum_monomial_coeff]
  conv_rhs => rw [← p.support_sum_monomial_coeff]
  simp only [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hm)
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, Finsupp.prod]
  rw [show ∏ i ∈ m.support, (c * x i) ^ m i =
      c ^ (∑ i ∈ m.support, m i) * ∏ i ∈ m.support, x i ^ m i by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum],
    ← Finsupp.degree_apply, hdeg]; ring

private theorem linePolyC_degree_eq {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (x w : Fin n → ℂ)
    (hw : MvPolynomial.eval w (MvPolynomial.map Complex.ofRealHom p) ≠ 0) :
    (linePolyC p x w).degree = d := by
  have hmul {f g : ℂ[X]} {a b : ℕ} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
      (f * g).natDegree ≤ a + b ∧ (f * g).coeff (a + b) = f.coeff a * g.coeff b := by
    refine ⟨natDegree_mul_le.trans (Nat.add_le_add hf hg), ?_⟩
    rw [coeff_mul, Finset.sum_eq_single (a, b)]
    · rintro ⟨i, j⟩ hij hne; rw [Finset.mem_antidiagonal] at hij
      rcases lt_or_gt_of_ne (fun h ↦ hne (Prod.ext h (by omega))) with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < j), mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < i), zero_mul]
    · simp
  have hlin (a b : ℂ) (k : ℕ) : ((C a + C b * X) ^ k).natDegree ≤ k ∧
      ((C a + C b * X) ^ k).coeff k = b ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (C a + C b * X).natDegree ≤ 1 := (natDegree_add_le _ _).trans
        (max_le (by simp) ((natDegree_C_mul_le b X).trans (by simp)))
      obtain ⟨hd, hc⟩ := hmul ih.1 h1
      rw [pow_succ, hc, ih.2, pow_succ]; exact ⟨hd, congrArg (_ * ·) (by simp)⟩
  have hprod (s : Finset (Fin n)) (f : Fin n → ℕ) :
      (∏ i ∈ s, (C (x i) + C (w i) * X) ^ f i).natDegree ≤ ∑ i ∈ s, f i ∧
        (∏ i ∈ s, (C (x i) + C (w i) * X) ^ f i).coeff (∑ i ∈ s, f i) = ∏ i ∈ s, w i ^ f i := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      rw [Finset.prod_insert his, Finset.sum_insert his, Finset.prod_insert his]
      have hm := hmul (hlin (x i) (w i) (f i)).1 ih.1
      rwa [(hlin (x i) (w i) (f i)).2, ih.2] at hm
  let term (m : Fin n →₀ ℕ) : ℂ[X] :=
    C (p.coeff m : ℂ) * ∏ i ∈ m.support, (C (x i) + C (w i) * X) ^ m i
  have hmp (m : Fin n →₀ ℕ) (hm : m ∈ p.support) : (term m).natDegree ≤ d ∧
      (term m).coeff d = (p.coeff m : ℂ) * ∏ i ∈ m.support, w i ^ m i := by
    have hdeg : ∑ i ∈ m.support, m i = d := by
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_weight_one]
      exact hp (MvPolynomial.mem_support_iff.mp hm)
    obtain ⟨hd, hc⟩ := hprod m.support m; rw [hdeg] at hd hc
    exact ⟨(natDegree_C_mul_le _ _).trans hd, by simp [term, hc]⟩
  rw [show linePolyC p x w = ∑ m ∈ p.support, term m by
    rw [linePolyC]; conv_lhs => rw [← p.support_sum_monomial_coeff]
    simp only [map_sum, MvPolynomial.monomial_eq, map_mul, map_finsuppProd, map_pow]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [term, Finsupp.prod]]
  have hlc : (∑ m ∈ p.support, term m).coeff d ≠ 0 := fun h0 ↦ hw (by
    conv_lhs => rw [← p.support_sum_monomial_coeff]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial, Finsupp.prod]
    exact (Finset.sum_congr rfl fun m hm ↦ by simpa using (hmp m hm).2).symm.trans
      ((map_sum (lcoeff ℂ d) _ _).symm.trans h0))
  rw [degree_eq_natDegree (fun h0 ↦ hlc (by rw [h0, coeff_zero])),
    le_antisymm (natDegree_sum_le_of_forall_le _ _ fun m hm ↦ (hmp m hm).1)
      (le_natDegree_of_ne_zero hlc)]

private theorem eval_neg_ne_zero {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    {v : Fin n → ℝ} (hv : MvPolynomial.eval v p ≠ 0) : MvPolynomial.eval (-v) p ≠ 0 := by
  rw [show (-v : Fin n → ℝ) = (-1 : ℝ) • v by ext i; simp, eval_smul_of_isHomogeneous hp]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hv

private theorem linePoly_ne_zero {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    {x w : Fin n → ℝ} (hw : MvPolynomial.eval w p ≠ 0) :
    linePoly p x w ≠ 0 ∧ (linePolyC p (ofRealVec x) (ofRealVec w)).degree = d := by
  have hdeg := linePolyC_degree_eq hp (ofRealVec x) _
    (by rw [eval_map_ofReal]; exact Complex.ofReal_ne_zero.mpr hw)
  exact ⟨fun h0 ↦ absurd (by rw [linePolyC_ofReal, h0, Polynomial.map_zero] at hdeg; exact hdeg)
    (by simp), hdeg⟩

private theorem degree_eq_ne_zero {p : ℂ[X]} {d : ℕ} (h : p.degree = d) : p ≠ 0 := fun h0 ↦ by
  rw [h0, degree_zero] at h; cases h

private theorem eval_map_ofReal_poly (q : ℝ[X]) (r : ℝ) :
    (q.map Complex.ofRealHom).eval (r : ℂ) = ((q.eval r : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]; exact Polynomial.eval₂_hom Complex.ofRealHom r

private theorem splits_real_iff_forall_roots_im_eq_zero {q : ℝ[X]} :
    q.Splits ↔ ∀ z ∈ (q.map Complex.ofRealHom).roots, z.im = 0 :=
  ⟨fun hs z hz ↦ by
    rw [hs.roots_map_of_injective Complex.ofReal_injective, Multiset.mem_map] at hz
    obtain ⟨_, _, rfl⟩ := hz; simp,
   fun hz ↦ (IsAlgClosed.splits (q.map Complex.ofRealHom)).of_splits_map_of_injective
    Complex.ofReal_injective fun z hzr ↦ ⟨z.re, Complex.ext rfl (by simp [hz z hzr])⟩⟩

private theorem splits_neg_dir {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {y w : Fin n → ℝ}
    (h : (linePoly p y (-w)).Splits) : (linePoly p y w).Splits :=
  (show linePoly p y w = (linePoly p y (-w)).comp (-X) from Polynomial.funext fun _ ↦ by simp) ▸
    h.comp_neg_X

private theorem eq_zero_of_frontier_lt {f : ℂ → ℝ} (hf : Continuous f) {z : ℂ}
    (h : z ∈ frontier {w : ℂ | 0 < f w}) : f z = 0 := by
  have h1 : 0 ≤ f z :=
    closure_minimal (fun _ hw ↦ le_of_lt hw) (isClosed_le continuous_const hf) h.1
  have h2 : ¬ 0 < f z := by have := h.2; rwa [(isOpen_lt continuous_const hf).interior_eq] at this
  linarith

private theorem isOpen_roots_mem {B : Type*} [TopologicalSpace B] {F : B → ℂ[X]} {d : ℕ}
    {U : Set ℂ} {S : Set B} (hU : IsOpen U) (hS : IsOpen S)
    (hcont : ∀ i ≤ d, Continuous fun b ↦ (F b).coeff i) (hdeg : ∀ b ∈ S, (F b).degree = d)
    (hnobdry : ∀ b ∈ S, ∀ z ∈ (F b).roots, z ∉ frontier U) :
    IsOpen (S ∩ {b | ∀ z ∈ (F b).roots, z ∈ U}) ∧
      IsOpen (S ∩ {b | ¬ ∀ z ∈ (F b).roots, z ∈ U}) := by
  classical
  have hSd (b₀) (hb₀ : b₀ ∈ S) : ∀ᶠ b in 𝓝 b₀, (F b).degree = d :=
    Filter.eventually_of_mem (hS.mem_nhds hb₀) hdeg
  constructor
  · rw [isOpen_iff_eventually]; rintro b₀ ⟨hb₀S, hb₀⟩
    have hex : ∃ ε > 0, ∀ z ∈ (F b₀).roots, Metric.ball z ε ⊆ U := by
      by_cases hemp : (F b₀).roots.toFinset.Nonempty
      · let r : ℂ → ℝ := fun z ↦ if h : z ∈ U then (Metric.isOpen_iff.mp hU z h).choose else 1
        refine ⟨(F b₀).roots.toFinset.inf' hemp r, (Finset.lt_inf'_iff hemp).mpr fun z hz ↦ ?_,
          fun z hz ↦ ?_⟩
        · have hzU := hb₀ z (Multiset.mem_toFinset.mp hz)
          dsimp only [r]; split_ifs; exact (Metric.isOpen_iff.mp hU z hzU).choose_spec.1
        · have hzU := hb₀ z hz; have hle := Finset.inf'_le r (Multiset.mem_toFinset.mpr hz)
          dsimp only [r] at hle; split_ifs at hle
          exact (Metric.ball_subset_ball hle).trans (Metric.isOpen_iff.mp hU z hzU).choose_spec.2
      · exact ⟨1, zero_lt_one, fun z hz ↦ absurd ⟨z, Multiset.mem_toFinset.mpr hz⟩ hemp⟩
    obtain ⟨ε, hε, hball⟩ := hex
    filter_upwards [hS.mem_nhds hb₀S, Polynomial.eventually_rel_roots_norm_sub_lt
      (fun i hi ↦ (hcont i hi).continuousAt) (hSd b₀ hb₀S) hε] with b hbS hrel
    refine ⟨hbS, fun z hz ↦ ?_⟩
    obtain ⟨_, a, f, ha, hf, haf⟩ := Multiset.rel_iff_exists_fin.mp hrel
    rw [hf, Multiset.mem_map] at hz; obtain ⟨i, hi, rfl⟩ := hz
    exact hball (a i) (ha ▸ Multiset.mem_map_of_mem _ hi)
      (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using haf i)
  · rw [isOpen_iff_eventually]; rintro b₀ ⟨hb₀S, hb₀⟩
    have hex : ∃ z₀ ∈ (F b₀).roots, z₀ ∉ U := by by_contra h; push Not at h; exact hb₀ h
    obtain ⟨z₀, hz₀, _⟩ := hex
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z₀
      fun hc ↦ hnobdry b₀ hb₀S z₀ hz₀ ⟨hc, by rwa [hU.interior_eq]⟩
    filter_upwards [hS.mem_nhds hb₀S, Polynomial.eventually_rel_roots_norm_sub_lt
      (fun i hi ↦ (hcont i hi).continuousAt) (hSd b₀ hb₀S) hε] with b hbS hrel
    refine ⟨hbS, fun hb ↦ ?_⟩
    obtain ⟨_, a, f, ha, hf, haf⟩ := Multiset.rel_iff_exists_fin.mp hrel
    rw [ha, Multiset.mem_map] at hz₀; obtain ⟨i, hi, rfl⟩ := hz₀
    exact hball (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using haf i)
      (subset_closure (hb (f i) (hf ▸ Multiset.mem_map_of_mem _ hi)))

private theorem forall_roots_mem_Icc_one {F : ℝ → ℂ[X]} {d : ℕ} {U : Set ℂ}
    (hU : IsOpen U) (hcont : ∀ i ≤ d, Continuous fun s ↦ (F s).coeff i)
    (hdeg : ∀ s ∈ Icc (0 : ℝ) 1, (F s).degree = d)
    (hnobdry : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ (F s).roots, z ∉ frontier U)
    (h0 : ∀ z ∈ (F 0).roots, z ∈ U) : ∀ z ∈ (F 1).roots, z ∈ U := by
  let T : Set (Icc (0 : ℝ) 1) := {t | ∀ z ∈ (F t.1).roots, z ∈ U}
  have hcl := isOpen_roots_mem (B := Icc (0 : ℝ) 1) (F := fun t ↦ F t.1) (S := Set.univ) hU
    isOpen_univ (fun i hi ↦ (hcont i hi).comp continuous_subtype_val) (fun t _ ↦ hdeg t.1 t.2)
    (fun t _ ↦ hnobdry t.1 t.2)
  have hTo : IsOpen T := by convert hcl.1 using 1; ext t; simp [T]
  have hTco : IsOpen Tᶜ := by convert hcl.2 using 1; ext t; simp [T]
  rcases (@isClopen_iff _ _ (Subtype.preconnectedSpace isPreconnected_Icc) _).mp
      ⟨isOpen_compl_iff.mp hTco, hTo⟩ with hemp | huniv
  · exfalso; have h0' : (⟨0, ⟨le_rfl, zero_le_one⟩⟩ : Icc (0 : ℝ) 1) ∈ T := h0
    rw [hemp] at h0'; exact h0'
  · exact (huniv.symm ▸ trivial : (⟨1, ⟨zero_le_one, le_rfl⟩⟩ : Icc (0 : ℝ) 1) ∈ T)

private def gardingOpenCone {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (v : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∀ t : ℝ, MvPolynomial.eval (x - t • v) p = 0 → 0 < t}

private theorem gardingOpenCone_subset_ne_zero {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {v : Fin n → ℝ} : gardingOpenCone p v ⊆ {x | MvPolynomial.eval x p ≠ 0} := fun _ hx h0 ↦
  lt_irrefl 0 (hx 0 (by simpa using h0))

private theorem mem_gardingOpenCone_self {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} {v : Fin n → ℝ}
    (hp : IsHyperbolicPoly d p v) : v ∈ gardingOpenCone p v := by
  rw [isHyperbolicPoly_def] at hp; intro t ht
  rw [show v - t • v = (1 - t) • v by ext i; simp; ring, eval_smul_of_isHomogeneous hp.1] at ht
  rcases mul_eq_zero.mp ht with h1 | h2
  · by_contra hle; exact pow_ne_zero d (by linarith) h1
  · linarith [hp.2.1]

private theorem gardingOpenCone_segment_subset {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {v : Fin n → ℝ} (hp : p.IsHomogeneous d) (hv : MvPolynomial.eval v p ≠ 0)
    {x : Fin n → ℝ} (hx : x ∈ gardingOpenCone p v) :
    segment ℝ x v ⊆ {y | MvPolynomial.eval y p ≠ 0} := by
  rintro y ⟨a, b, ha, hb, _, rfl⟩; rw [Set.mem_ofPred_eq]
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [show b = 1 by linarith]; simpa using hv
  · rw [show a • x + b • v = a • (x - (-(b / a)) • v) by
        ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, neg_mul,
          sub_neg_eq_add]; field_simp [ha_pos.ne'], eval_smul_of_isHomogeneous hp]
    exact mul_ne_zero (pow_ne_zero _ ha_pos.ne') fun h0 ↦
      by linarith [hx (-(b / a)) h0, neg_nonpos.mpr (div_nonneg hb ha)]

private theorem gardingOpenCone_isOpen_and_compl_open {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {v : Fin n → ℝ} (hp : IsHyperbolicPoly d p v) :
    IsOpen (gardingOpenCone p v) ∧
      IsOpen ({x | MvPolynomial.eval x p ≠ 0} \ gardingOpenCone p v) := by
  have hp0 := hp; rw [isHyperbolicPoly_def] at hp
  let D : Set (Fin n → ℝ) := {x | MvPolynomial.eval x p ≠ 0}; let U : Set ℂ := {z | 0 < z.re}
  let F : (Fin n → ℝ) → ℂ[X] := fun x ↦ linePolyC p (ofRealVec x) (ofRealVec (-v))
  have hdeg (x : Fin n → ℝ) : (F x).degree = d :=
    (linePoly_ne_zero hp.1 (eval_neg_ne_zero hp.1 hp.2.1.ne')).2
  have hreal (x : Fin n → ℝ) (z : ℂ) (hz : z ∈ (F x).roots) : z.im = 0 :=
    splits_real_iff_forall_roots_im_eq_zero.mp (hp.2.2 x) z (linePolyC_ofReal p x (-v) ▸ hz)
  have hiff (x : Fin n → ℝ) (t : ℝ) :
      (t : ℂ) ∈ (F x).roots ↔ MvPolynomial.eval (x - t • v) p = 0 := by
    rw [mem_roots (degree_eq_ne_zero (hdeg x)), IsRoot, eval_linePolyC,
      show ofRealVec x + (t : ℂ) • ofRealVec (-v) = ofRealVec (x - t • v) by
        ext i; simp [ofRealVec, sub_eq_add_neg], eval_map_ofReal, Complex.ofReal_eq_zero]
  have hnb (x : Fin n → ℝ) (hxD : x ∈ D) (z : ℂ) (hz : z ∈ (F x).roots)
      (hfr : z ∈ frontier U) : False := by
    have hz0 : z = 0 :=
      Complex.ext (eq_zero_of_frontier_lt Complex.continuous_re hfr) (hreal x z hz)
    exact hxD (by simpa using (hiff x 0).mp (by simpa [hz0] using hz))
  have hDG : (fun x ↦ MvPolynomial.eval x p) ⁻¹' {y | y ≠ 0} ∩
      {x | ∀ z ∈ (F x).roots, z ∈ U} = gardingOpenCone p v := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, U]
    refine ⟨fun ⟨_, hx⟩ t ht ↦ hx (t : ℂ) ((hiff x t).mpr ht), fun hx ↦
      ⟨gardingOpenCone_subset_ne_zero hx, fun z hz ↦ ?_⟩⟩
    have hzr : (z.re : ℂ) = z := Complex.ext rfl (by simp [hreal x z hz])
    exact hx z.re ((hiff x z.re).mp (hzr ▸ hz))
  have hDd : (fun x ↦ MvPolynomial.eval x p) ⁻¹' {y | y ≠ 0} ∩
      {x | ¬ ∀ z ∈ (F x).roots, z ∈ U} = D \ gardingOpenCone p v := by
    ext x; rw [← hDG]; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_sdiff, D]; tauto
  have hres := isOpen_roots_mem (isOpen_lt continuous_const Complex.continuous_re)
    (isOpen_ne.preimage (continuous_eval_mvPolynomial p))
    (fun i _ ↦ continuous_coeff_linePolyC p (fun x ↦ ofRealVec x) (fun _ ↦ ofRealVec (-v))
      (fun j ↦ Complex.continuous_ofReal.comp (continuous_apply j)) (fun _ ↦ continuous_const) i)
    (fun x _ ↦ hdeg x) hnb
  rwa [hDG, hDd] at hres

private theorem connectedComponentIn_eq_gardingOpenCone {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {v : Fin n → ℝ} (hp : IsHyperbolicPoly d p v) :
    connectedComponentIn {x | MvPolynomial.eval x p ≠ 0} v = gardingOpenCone p v := by
  have hp0 := hp; rw [isHyperbolicPoly_def] at hp
  let D : Set (Fin n → ℝ) := {x | MvPolynomial.eval x p ≠ 0}
  have hG_sub : gardingOpenCone p v ⊆ connectedComponentIn D v := fun x hx ↦
    (convex_segment x v).isPreconnected.subset_connectedComponentIn (right_mem_segment ℝ x v)
      (gardingOpenCone_segment_subset hp.1 hp.2.1.ne' hx) (left_mem_segment ℝ x v)
  obtain ⟨hGo, hDGo⟩ := gardingOpenCone_isOpen_and_compl_open hp0
  rcases isPreconnected_connectedComponentIn.subset_or_subset hGo hDGo disjoint_sdiff_self_right
      (fun x hx ↦ by_cases Or.inl fun h ↦ Or.inr ⟨connectedComponentIn_subset D v hx, h⟩) with
    hC | hC
  · exact subset_antisymm hC hG_sub
  · exact absurd (mem_gardingOpenCone_self hp0) (hC (mem_connectedComponentIn hp.2.1.ne')).2

private theorem isHyperbolicPoly_of_mem_gardingOpenCone {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    {v u : Fin n → ℝ} (hp : IsHyperbolicPoly d p v) (hu : u ∈ gardingOpenCone p v) :
    IsHyperbolicPoly d p u := by
  have hp0 := hp; rw [isHyperbolicPoly_def] at hp
  have huC : u ∈ connectedComponentIn {x | MvPolynomial.eval x p ≠ 0} v :=
    (connectedComponentIn_eq_gardingOpenCone hp0).symm ▸ hu
  have hpos_u : 0 < MvPolynomial.eval u p := by
    by_contra hle
    have hcov : connectedComponentIn {x | MvPolynomial.eval x p ≠ 0} v ⊆
        {x | 0 < MvPolynomial.eval x p} ∪ {x | MvPolynomial.eval x p < 0} := fun x hx ↦
      lt_or_gt_of_ne ((connectedComponentIn_subset _ _ hx : MvPolynomial.eval x p ≠ 0)).symm
    rcases isPreconnected_connectedComponentIn.subset_or_subset
        (isOpen_lt continuous_const (continuous_eval_mvPolynomial p))
        (isOpen_lt (continuous_eval_mvPolynomial p) continuous_const)
        (Set.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Set.mem_ofPred_eq] at h1 h2; linarith)
        hcov with h | h
    · linarith [show 0 < MvPolynomial.eval u p from h huC]
    · linarith [show MvPolynomial.eval v p < 0 from h (mem_connectedComponentIn hp.2.1.ne'),
        hp.2.1]
  rw [isHyperbolicPoly_def]; refine ⟨hp.1, hpos_u, fun x ↦ ?_⟩
  have hneg_u := eval_neg_ne_zero hp.1 hpos_u.ne'
  have hneg_uC : MvPolynomial.eval (ofRealVec (-u)) (MvPolynomial.map Complex.ofRealHom p) ≠ 0 := by
    rw [eval_map_ofReal]; exact Complex.ofReal_ne_zero.mpr hneg_u
  have hpert (ε : ℝ) (hε : 0 < ε) : ∀ z ∈ (linePolyC p
      (fun i ↦ (x i : ℂ) + Complex.I * ε * (v i : ℂ)) (ofRealVec (-u))).roots, 0 < z.im := by
    let xF : ℝ → Fin n → ℂ := fun s i ↦ (s : ℂ) * (x i : ℂ) + Complex.I * ε * (v i : ℂ)
    let wF : ℝ → Fin n → ℂ := fun _ ↦ ofRealVec (-u)
    let F : ℝ → ℂ[X] := fun s ↦ linePolyC p (xF s) (wF s)
    have hF_deg (s : ℝ) (_ : s ∈ Icc (0 : ℝ) 1) : (F s).degree = d :=
      linePolyC_degree_eq hp.1 _ _ hneg_uC
    have hF_nb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : z ∈ (F s).roots)
        (hfr : z ∈ frontier {w : ℂ | 0 < w.im}) : False := by
      have hzr : z = (z.re : ℂ) :=
        Complex.ext rfl (by simp [eq_zero_of_frontier_lt Complex.continuous_im hfr])
      have hev : (F s).eval (z.re : ℂ) = 0 :=
        hzr ▸ (mem_roots (degree_eq_ne_zero (hF_deg s hs))).mp hz
      rw [eval_linePolyC] at hev
      have hev2 : ((linePoly p (s • x - z.re • u) (-v)).map Complex.ofRealHom).eval
          (-Complex.I * ε) = 0 := by
        rw [← linePolyC_ofReal, eval_linePolyC, show ofRealVec (s • x - z.re • u) +
            (-Complex.I * ↑ε) • ofRealVec (-v) = xF s + (z.re : ℂ) • wF s by
              ext i; simp [xF, wF, ofRealVec]; ring, hev]
      have hne_v :=
        (linePoly_ne_zero hp.1 (x := s • x - z.re • u) (eval_neg_ne_zero hp.1 hp.2.1.ne')).1
      have him := splits_real_iff_forall_roots_im_eq_zero.mp (hp.2.2 (s • x - z.re • u))
        (-Complex.I * ε) ((mem_roots (Polynomial.map_ne_zero hne_v)).mpr hev2)
      simp at him; linarith
    have hF_0 (z : ℂ) (hz : z ∈ (F 0).roots) : z ∈ {w : ℂ | 0 < w.im} := by
      have hev : (F 0).eval z = 0 :=
        (mem_roots (degree_eq_ne_zero (hF_deg 0 ⟨le_rfl, zero_le_one⟩))).mp hz
      rw [eval_linePolyC] at hev
      have hz0 : z ≠ 0 := by
        rintro rfl; rw [show xF 0 + (0 : ℂ) • wF 0 = (Complex.I * (ε : ℂ)) • ofRealVec v by
            ext i; simp [xF, ofRealVec],
          eval_smul_of_isHomogeneous (hp.1.map Complex.ofRealHom), eval_map_ofReal] at hev
        exact absurd hev (mul_ne_zero (pow_ne_zero _
          (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hε.ne')))
          (Complex.ofReal_ne_zero.mpr hp.2.1.ne'))
      have hsc : ((linePoly p u (-v)).map Complex.ofRealHom).eval (Complex.I * ε / z) = 0 := by
        rw [← linePolyC_ofReal, eval_linePolyC, show ofRealVec u + (Complex.I * (ε : ℂ) / z) •
            ofRealVec (-v) = (-z)⁻¹ • (xF 0 + z • wF 0) by
              ext i; simp [xF, wF, ofRealVec]; field_simp [hz0]; ring,
          eval_smul_of_isHomogeneous (hp.1.map Complex.ofRealHom), hev, mul_zero]
      have hne_u := (linePoly_ne_zero hp.1 (x := u) (eval_neg_ne_zero hp.1 hp.2.1.ne')).1
      have him := splits_real_iff_forall_roots_im_eq_zero.mp (hp.2.2 u)
        (Complex.I * ε / z) ((mem_roots (Polynomial.map_ne_zero hne_u)).mpr hsc)
      have hteq : Complex.I * (ε : ℂ) / z = ((Complex.I * (ε : ℂ) / z).re : ℂ) :=
        Complex.ext rfl (by simp [him])
      have hre_pos : 0 < (Complex.I * (ε : ℂ) / z).re := by
        rw [hteq, eval_map_ofReal_poly, eval_linePoly,
          show u + (Complex.I * (ε : ℂ) / z).re • (-v) =
            u - (Complex.I * (ε : ℂ) / z).re • v by ext i; simp [sub_eq_add_neg]] at hsc
        exact hu _ (Complex.ofReal_eq_zero.mp hsc)
      rw [show z = Complex.I * ε / ((Complex.I * (ε : ℂ) / z).re : ℂ) by
        rw [← hteq]
        field_simp [hz0, Complex.ofReal_ne_zero.mpr hre_pos.ne',
          Complex.ofReal_ne_zero.mpr hε.ne']]
      simpa [Complex.div_ofReal_im] using div_pos hε hre_pos
    simpa [F, xF, wF] using forall_roots_mem_Icc_one
      (isOpen_lt continuous_const Complex.continuous_im)
      (fun i _ ↦ continuous_coeff_linePolyC p xF wF (fun _ ↦
        (Complex.continuous_ofReal.mul continuous_const).add continuous_const)
        (fun _ ↦ continuous_const) i) hF_deg hF_nb hF_0
  have hnonneg : ∀ z ∈ (linePolyC p (ofRealVec x) (ofRealVec (-u))).roots, 0 ≤ z.im := by
    let xP : ℝ → Fin n → ℂ := fun ε i ↦ (x i : ℂ) + Complex.I * ε * (v i : ℂ)
    let wP : ℝ → Fin n → ℂ := fun _ ↦ ofRealVec (-u)
    intro z hz; by_contra hneg; push Not at hneg
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      (Polynomial.eventually_rel_roots_norm_sub_lt (x₀ := (0 : ℝ)) (fun i _ ↦
        (continuous_coeff_linePolyC p xP wP (fun _ ↦ continuous_const.add
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
          (fun _ ↦ continuous_const) i).continuousAt)
        (Filter.Eventually.of_forall fun _ ↦ linePolyC_degree_eq hp.1 _ _ hneg_uC)
        (neg_pos.mpr hneg))
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
    have hxP0 : xP 0 = ofRealVec x := by ext i; simp [xP, ofRealVec]
    obtain ⟨_, a, f, ha, hf, haf⟩ := Multiset.rel_iff_exists_fin.mp (hball hdist)
    have hz' : z ∈ (linePolyC p (xP 0) (wP 0)).roots := by rw [hxP0]; exact hz
    rw [ha, Multiset.mem_map] at hz'; obtain ⟨i, hi, rfl⟩ := hz'
    have him : |(a i).im - (f i).im| ≤ ‖a i - f i‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (a i - f i)
    linarith [hpert (δ / 2) (half_pos hδ) (f i) (hf ▸ Multiset.mem_map_of_mem _ hi),
      (abs_le.mp (him.trans (haf i).le)).1]
  have hne_xu := (linePoly_ne_zero hp.1 (x := x) hneg_u).1
  refine splits_real_iff_forall_roots_im_eq_zero.mpr fun z hz ↦ ?_
  have hconj : starRingEnd ℂ z ∈ (linePolyC p (ofRealVec x) (ofRealVec (-u))).roots := by
    rw [mem_roots (Polynomial.map_ne_zero hne_xu), IsRoot] at hz
    rw [linePolyC_ofReal, mem_roots (Polynomial.map_ne_zero hne_xu), IsRoot,
      show ((linePoly p x (-u)).map Complex.ofRealHom).eval (starRingEnd ℂ z) =
        starRingEnd ℂ (((linePoly p x (-u)).map Complex.ofRealHom).eval z) by
      rw [eval_eq_sum_range, eval_eq_sum_range, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [coeff_map, Complex.conj_ofReal], hz, map_zero]
  have h2 := hnonneg (starRingEnd ℂ z) hconj; simp only [Complex.conj_im] at h2
  linarith [hnonneg z ((linePolyC_ofReal p x (-u)).symm ▸ hz)]

private theorem gardingOpenCone_add {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} {v : Fin n → ℝ}
    (hp : IsHyperbolicPoly d p v) {x y : Fin n → ℝ}
    (hx : x ∈ gardingOpenCone p v) (hy : y ∈ gardingOpenCone p v) :
    x + y ∈ gardingOpenCone p v := by
  have hp0 := hp; rw [isHyperbolicPoly_def] at hp
  have hC_eq := connectedComponentIn_eq_gardingOpenCone hp0
  have hu_mem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (1 - s) • v + s • x ∈ gardingOpenCone p v := by
    rw [← hC_eq]; exact (convex_segment x v).isPreconnected.subset_connectedComponentIn
      (right_mem_segment ℝ x v) (gardingOpenCone_segment_subset hp.1 hp.2.1.ne' hx)
      ⟨s, 1 - s, hs.1, sub_nonneg.mpr hs.2, by ring, by ext i; simp; ring⟩
  let xF : ℝ → Fin n → ℂ := fun _ ↦ ofRealVec y
  let wF : ℝ → Fin n → ℂ := fun s ↦ ofRealVec ((1 - s) • v + s • x)
  let F : ℝ → ℂ[X] := fun s ↦ linePolyC p (xF s) (wF s)
  have hF_deg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : (F s).degree = d :=
    (linePoly_ne_zero hp.1 (gardingOpenCone_subset_ne_zero (hu_mem s hs))).2
  have hF_nb (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (z : ℂ) (hz : z ∈ (F s).roots)
      (hfr : z ∈ frontier {w : ℂ | w.re < 0}) : False := by
    have hhyp := (isHyperbolicPoly_def _ _ _).mp
      (isHyperbolicPoly_of_mem_gardingOpenCone hp0 (hu_mem s hs))
    have hre : (-z).re = 0 := by
      have hf : z ∈ frontier {w : ℂ | 0 < (-w).re} := by simpa using hfr
      simpa using eq_zero_of_frontier_lt Complex.continuous_re.neg hf
    have him := splits_real_iff_forall_roots_im_eq_zero.mp (splits_neg_dir (hhyp.2.2 y)) z
      (linePolyC_ofReal p y _ ▸ hz)
    have hz0 : z = 0 := Complex.ext (by simpa using hre) him
    have hev0 : (F s).eval 0 = 0 := (mem_roots (degree_eq_ne_zero (hF_deg s hs))).mp (hz0 ▸ hz)
    rw [eval_linePolyC, zero_smul, add_zero, eval_map_ofReal, Complex.ofReal_eq_zero] at hev0
    exact gardingOpenCone_subset_ne_zero hy hev0
  have hF_0 (z : ℂ) (hz : z ∈ (F 0).roots) : z ∈ {w : ℂ | w.re < 0} := by
    have hF0 : F 0 = (linePoly p y v).map Complex.ofRealHom := by
      simpa [F, xF, wF] using linePolyC_ofReal p y v
    have him := splits_real_iff_forall_roots_im_eq_zero.mp (splits_neg_dir (hp.2.2 y)) z (hF0 ▸ hz)
    have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
    have h0 := (mem_roots (degree_eq_ne_zero (hF_deg 0 ⟨le_rfl, zero_le_one⟩))).mp hz
    rw [IsRoot, hF0, hzr, eval_map_ofReal_poly, eval_linePoly,
      show y + z.re • v = y - (-z.re) • v by ext i; simp [sub_eq_add_neg]] at h0
    change z.re < 0; linarith [hy (-z.re) (Complex.ofReal_eq_zero.mp h0)]
  have hwF (i) : Continuous fun s ↦ wF s i := Complex.continuous_ofReal.comp
    (((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const))
  have hF_1 := forall_roots_mem_Icc_one (isOpen_lt Complex.continuous_re continuous_const)
    (fun i _ ↦ continuous_coeff_linePolyC p xF wF (fun _ ↦ continuous_const) hwF i)
    hF_deg hF_nb hF_0
  have hseg_ne : segment ℝ y (y + x) ⊆ {w | MvPolynomial.eval w p ≠ 0} := by
    rintro w ⟨a, b, _, _, hab, rfl⟩
    rw [Set.mem_ofPred_eq, show a • y + b • (y + x) = y + b • x by
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination (y i) * hab]
    intro h0
    have hF1 : F 1 = (linePoly p y x).map Complex.ofRealHom := by
      simpa [F, xF, wF] using linePolyC_ofReal p y x
    have hmem : (b : ℂ) ∈ (F 1).roots := by
      rw [mem_roots (degree_eq_ne_zero (hF_deg 1 ⟨zero_le_one, le_rfl⟩)), IsRoot, hF1,
        eval_map_ofReal_poly, eval_linePoly, h0, Complex.ofReal_zero]
    linarith [show b < 0 from hF_1 (b : ℂ) hmem]
  rw [add_comm x y, ← hC_eq, connectedComponentIn_eq (hC_eq ▸ hy : y ∈ connectedComponentIn _ v)]
  exact (convex_segment y (y + x)).isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ y (y + x)) hseg_ne (right_mem_segment ℝ y (y + x))

private theorem gardingOpenCone_convex {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} {v : Fin n → ℝ}
    (hp : IsHyperbolicPoly d p v) : Convex ℝ (gardingOpenCone p v) := by
  have hp_hom : p.IsHomogeneous d := (isHyperbolicPoly_def d p v).mp hp |>.1
  have hsmul {c : ℝ} {x : Fin n → ℝ} (hc : 0 < c) (hx : x ∈ gardingOpenCone p v) :
      c • x ∈ gardingOpenCone p v := fun t ht ↦ by
    rw [show c • x - t • v = c • (x - (t / c) • v) by
        ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hc.ne'],
      eval_smul_of_isHomogeneous hp_hom] at ht
    exact (div_mul_cancel₀ t hc.ne') ▸ mul_pos (hx (t / c)
      ((mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hc.ne'))) hc
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simpa using hx
    · exact gardingOpenCone_add hp (hsmul ha_pos hx) (hsmul hb_pos hy)

/-- **Gårding's Theorem (`lem:hyperbolic_boundary`, Part 1)**: $H_v(p)$ is convex. -/
theorem hyperbolicityCone_convex {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} {v : Fin n → ℝ}
    (hp : IsHyperbolicPoly d p v) : Convex ℝ (hyperbolicityCone p v) := by
  rw [hyperbolicityCone_def, connectedComponentIn_eq_gardingOpenCone hp]
  exact (gardingOpenCone_convex hp).closure

/-- **Gårding's Theorem (`lem:hyperbolic_boundary`, Part 2)**: $\partial H_v(p) = H_v(p) \cap
V(p)$. -/
theorem frontier_hyperbolicityCone {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} {v : Fin n → ℝ}
    (hp : IsHyperbolicPoly d p v) :
    frontier (hyperbolicityCone p v) =
      hyperbolicityCone p v ∩ {x | MvPolynomial.eval x p = 0} := by
  rw [hyperbolicityCone_def, connectedComponentIn_eq_gardingOpenCone hp]
  obtain ⟨hGo, hDGo⟩ := gardingOpenCone_isOpen_and_compl_open hp
  rw [frontier, closure_closure,
    (gardingOpenCone_convex hp).interior_closure_eq_interior_of_nonempty_interior
      ⟨v, by rw [hGo.interior_eq]; exact mem_gardingOpenCone_self hp⟩, hGo.interior_eq]
  ext x; simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨hcl, hnG⟩ ↦ ⟨hcl, by_contra fun hne ↦ ?_⟩,
    fun ⟨hcl, h0⟩ ↦ ⟨hcl, fun hxG ↦ gardingOpenCone_subset_ne_zero hxG h0⟩⟩
  obtain ⟨y, hy_open, hy_G⟩ := mem_closure_iff.mp hcl _ hDGo ⟨hne, hnG⟩; exact hy_open.2 hy_G

/-! ### 3. Hyperbolicity of $e_k^n$ & Boundary Characterization (L344, L418-421) -/

private theorem linePoly_esymm_eq_shiftSymmPoly {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    linePoly (MvPolynomial.esymm (Fin n) ℝ k) x (fun _ ↦ 1) =
      TauCeti.PDE.shiftSymmPoly k (Matrix.diagonal x) := by
  apply Polynomial.funext; intro t
  rw [eval_linePoly, TauCeti.PDE.eval_shiftSymmPoly hk,
    show Matrix.diagonal x + t • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal (x + t • fun _ ↦ 1) by ext i j; by_cases h : i = j <;> simp [h]]
  rcases (isEigenvalueVec_def _ _).mp (isEigenvalueVec_diagonal (x + t • fun _ ↦ 1)) with ⟨hD, _⟩
  exact (elemSymmMatrix_eq_eval_esymm hD (isEigenvalueVec_diagonal _)).symm

/-- $e_k^n$ is hyperbolic of degree $k$ with respect to the all-ones vector ($k \le n$). -/
theorem isHyperbolicPoly_esymm {n k : ℕ} (hkn : k ≤ n) :
    IsHyperbolicPoly k (MvPolynomial.esymm (Fin n) ℝ k) (fun _ ↦ 1) := by
  rw [isHyperbolicPoly_def]; refine ⟨MvPolynomial.isHomogeneous_esymm k, ?_, fun x ↦ ?_⟩
  · rw [eval_esymm_eq_sum]; simp [Finset.card_powersetCard, Nat.choose_pos hkn]
  · rw [show linePoly (MvPolynomial.esymm (Fin n) ℝ k) x (-(fun _ : Fin n ↦ (1 : ℝ))) =
        (TauCeti.PDE.shiftSymmPoly k (Matrix.diagonal x)).comp (-X) from
      Polynomial.funext fun t ↦ by
        rw [eval_comp, eval_linePoly, ← linePoly_esymm_eq_shiftSymmPoly hkn, eval_linePoly]; simp]
    refine Splits.comp_neg_X (splits_iff_card_roots.mpr ?_)
    rcases (isEigenvalueVec_def _ _).mp (isEigenvalueVec_diagonal x) with ⟨hD, _⟩
    rw [TauCeti.PDE.card_roots_shiftSymmPoly hkn hD, TauCeti.PDE.natDegree_shiftSymmPoly hkn]

/-- Algebraic characterization of $H(e_k^n)$: for $1 \le k \le n$,
$H(e_k^n) = H_{\mathbf{1}}(e_k^n)$. -/
theorem hyperbolicConeEsymm_eq_hyperbolicityCone {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    hyperbolicConeEsymm n k = hyperbolicityCone (MvPolynomial.esymm (Fin n) ℝ k) (fun _ ↦ 1) := by
  let p := MvPolynomial.esymm (Fin n) ℝ k; let v : Fin n → ℝ := fun _ ↦ 1
  rw [hyperbolicityCone_def,
    connectedComponentIn_eq_gardingOpenCone (isHyperbolicPoly_esymm hkn)]
  have hopen (x : Fin n → ℝ) :
      x ∈ gardingOpenCone p v ↔ TauCeti.PDE.IsStrictKAdmissibleMatrix k (Matrix.diagonal x) := by
    rcases (isEigenvalueVec_def _ _).mp (isEigenvalueVec_diagonal x) with ⟨hD, _⟩
    rw [TauCeti.PDE.isStrictKAdmissibleMatrix_iff_roots_neg hk1 hkn hD]
    have hne : TauCeti.PDE.shiftSymmPoly k (Matrix.diagonal x) ≠ 0 := fun h0 ↦ by
      have hdeg := TauCeti.PDE.natDegree_shiftSymmPoly hkn (Matrix.diagonal x)
      rw [h0, natDegree_zero] at hdeg; omega
    refine ⟨fun hx r hr ↦ ?_, fun hneg t ht ↦ ?_⟩
    · have hev := (mem_roots hne).mp hr
      rw [IsRoot, ← linePoly_esymm_eq_shiftSymmPoly hkn, eval_linePoly,
        show x + r • v = x - (-r) • v by ext i; simp [sub_eq_add_neg]] at hev
      linarith [hx (-r) hev]
    · have hev : (TauCeti.PDE.shiftSymmPoly k (Matrix.diagonal x)).eval (-t) = 0 := by
        rw [← linePoly_esymm_eq_shiftSymmPoly hkn, eval_linePoly,
          show x + (-t) • v = x - t • v by ext i; simp [sub_eq_add_neg]]; exact ht
      linarith [hneg (-t) ((mem_roots hne).mpr hev)]
  refine subset_antisymm ?_ (closure_minimal (fun x hx ↦ ?_) (isClosed_hyperbolicConeEsymm n k))
  · intro x hx
    have hAdm : TauCeti.PDE.IsKAdmissibleMatrix k (Matrix.diagonal x) := by
      have hm := (mem_hyperbolicConeMat_iff_eigenvalueVec (isEigenvalueVec_diagonal x)).mpr hx
      rwa [hyperbolicConeMat_eq_setOf, Set.mem_ofPred_eq] at hm
    have hlim : Tendsto (fun δ : ℝ ↦ x + δ • v) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous fun δ : ℝ ↦ x + δ • v :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun δ hδ ↦ ?_)
    rw [hopen, show Matrix.diagonal (x + δ • v) =
        Matrix.diagonal x + δ • (1 : Matrix (Fin n) (Fin n) ℝ) by
      ext i j; by_cases h : i = j <;> simp [h, v]]
    exact hAdm.add_pos_smul_one hk1 hkn hδ
  · have hmem : Matrix.diagonal x ∈ hyperbolicConeMat n k := by
      rw [hyperbolicConeMat_eq_setOf, Set.mem_ofPred_eq]; exact ((hopen x).mp hx).isKAdmissible
    exact (mem_hyperbolicConeMat_iff_eigenvalueVec (isEigenvalueVec_diagonal x)).mp hmem

/-- For $1 \le k \le n$ and $v \in H(e_k^n)$, $v \in \partial H(e_k^n) \iff e_k^n(v) = 0$. -/
theorem mem_frontier_hyperbolicConeEsymm_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {v : Fin n → ℝ} (hv : v ∈ hyperbolicConeEsymm n k) :
    v ∈ frontier (hyperbolicConeEsymm n k) ↔
      MvPolynomial.eval v (MvPolynomial.esymm (Fin n) ℝ k) = 0 := by
  rw [hyperbolicConeEsymm_eq_hyperbolicityCone hk1 hkn] at hv ⊢
  rw [frontier_hyperbolicityCone (isHyperbolicPoly_esymm hkn)]; simp [hv]

/-- For $M \in \mathcal{S}^{n,k}$ and eigenvalue vector $v$, $M$ is $(n,k)$-locally singular if
and only if $v \in \partial H(e_k^n)$. -/
theorem isLocallySingular_iff_eigenvalueVec_mem_frontier {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : isKLocallyPosSemidef k M)
    {v : Fin n → ℝ} (hv : IsEigenvalueVec M v) :
    IsLocallySingular k M ↔ v ∈ frontier (hyperbolicConeEsymm n k) := by
  rw [isLocallySingular_def, mem_frontier_hyperbolicConeEsymm_iff hk1 hkn
      (hM.eigenvalueVec_mem_hyperbolicConeEsymm hkn hv),
    ← elemSymmMatrix_eq_eval_esymm hM.isHermitian hv,
    elemSymmMatrix_eq_sum_principalMinor hkn hM.isHermitian,
    Finset.sum_eq_zero_iff_of_nonneg (fun s hs ↦
      hM.principalMinor_nonneg (Finset.mem_powersetCard.mp hs).2)]
  simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hM, h⟩⟩

/-! ### 4. Negative-Entry Bounds via Rolle (`card_neg_le_of_mem_hyperbolicConeEsymm`) -/

private theorem card_roots_pos_le_derivative (q : ℝ[X]) :
    (q.roots.filter (0 < ·)).card ≤ (q.derivative.roots.filter (0 < ·)).card + 1 := by
  classical
  let s := q.roots.toFinset.filter (0 < ·); let t := q.derivative.roots.toFinset.filter (0 < ·)
  have hcf (m : Multiset ℝ) :
      (m.filter (0 < ·)).card = ∑ x ∈ m.toFinset.filter (0 < ·), m.count x := by
    rw [← Multiset.toFinset_sum_count_eq (m.filter (0 < ·)),
      show (m.filter (0 < ·)).toFinset = m.toFinset.filter (0 < ·) by ext x; simp]
    exact Finset.sum_congr rfl fun x hx ↦ Multiset.count_filter_of_pos (Finset.mem_filter.mp hx).2
  have hs_le : s.card ≤ (t \ s).card + 1 := by
    rcases eq_or_ne q.derivative 0 with hq' | hq'
    · have hs0 : s = ∅ := by simp only [s]; rw [Polynomial.eq_C_of_derivative_eq_zero hq']; simp
      rw [hs0]; simp
    have hq : q ≠ 0 := ne_of_apply_ne Polynomial.derivative (by rwa [derivative_zero])
    refine Finset.card_le_sdiff_of_interleaved fun x hx y hy hxy _ ↦ ?_
    rw [Finset.mem_filter, Multiset.mem_toFinset, mem_roots hq] at hx hy
    obtain ⟨z, hz1, _⟩ := exists_deriv_eq_zero hxy q.continuousOn (hx.1.trans hy.1.symm)
    exact ⟨z, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
      (by rwa [mem_roots hq', IsRoot, ← q.deriv]), hx.2.trans hz1.1⟩, hz1⟩
  calc (q.roots.filter (0 < ·)).card = ∑ x ∈ s, q.roots.count x := hcf q.roots
    _ = ∑ x ∈ s, (q.roots.count x - 1 + 1) := (Eq.symm <| Finset.sum_congr rfl fun x hx ↦
        tsub_add_cancel_of_le <| Nat.succ_le_iff.2 <| Multiset.count_pos.2 <|
          Multiset.mem_toFinset.1 (Finset.mem_filter.mp hx).1)
    _ = (∑ x ∈ s, (q.rootMultiplicity x - 1)) + s.card := by
        simp only [Finset.sum_add_distrib, Finset.card_eq_sum_ones, count_roots]
    _ ≤ (∑ x ∈ s, q.derivative.rootMultiplicity x) + ((t \ s).card + 1) :=
        add_le_add (Finset.sum_le_sum fun _ _ ↦
          rootMultiplicity_sub_one_le_derivative_rootMultiplicity _ _) hs_le
    _ ≤ (∑ x ∈ s, q.derivative.roots.count x) +
          ((∑ x ∈ t \ s, q.derivative.roots.count x) + 1) := by
        simp only [← count_roots, Finset.card_eq_sum_ones]; gcongr with x hx
        exact Nat.succ_le_iff.2 <| Multiset.count_pos.2 <| Multiset.mem_toFinset.1
          (Finset.mem_filter.mp (Finset.mem_sdiff.1 hx).1).1
    _ = (q.derivative.roots.filter (0 < ·)).card + 1 := by
        rw [hcf, ← add_assoc, ← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_self_eq_union, ← Finset.sum_subset Finset.subset_union_right]
        intro x hx hxt
        have hpos : 0 < x := by
          rcases Finset.mem_union.mp hx with h | h <;> exact (Finset.mem_filter.mp h).2
        simpa only [Multiset.mem_toFinset, Multiset.count_eq_zero] using fun hm ↦
          hxt (Finset.mem_filter.mpr ⟨hm, hpos⟩)

/-- **Rolle negative-entry bound**: $x \in H(e_k^n)$ ($k \le n$) has $\le n - k$ negative entries.
-/
theorem card_neg_le_of_mem_hyperbolicConeEsymm {n k : ℕ} (hkn : k ≤ n)
    {x : Fin n → ℝ} (hx : x ∈ hyperbolicConeEsymm n k) :
    #{i : Fin n | x i < 0} ≤ n - k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp only [Nat.sub_zero]; exact (Finset.card_filter_le _ _).trans (by simp)
  · let A := Matrix.diagonal x
    rcases (isEigenvalueVec_def _ _).mp (isEigenvalueVec_diagonal x) with ⟨hA, _⟩
    have hAdm : TauCeti.PDE.IsKAdmissibleMatrix k A := by
      have hm := (mem_hyperbolicConeMat_iff_eigenvalueVec (isEigenvalueVec_diagonal x)).mpr hx
      rwa [hyperbolicConeMat_eq_setOf, Set.mem_ofPred_eq] at hm
    have hk_zero : ((TauCeti.PDE.shiftSymmPoly k A).roots.filter (0 < ·)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
      exact fun r hr ↦ not_lt.mpr ((TauCeti.PDE.isKAdmissibleMatrix_iff_roots_nonpos hk1 hkn
        hA).mp hAdm r (Multiset.mem_filter.mp hr).1) (Multiset.mem_filter.mp hr).2
    have hstep (d : ℕ) (hd : k + d ≤ n) :
        ((TauCeti.PDE.shiftSymmPoly (k + d) A).roots.filter (0 < ·)).card ≤
          ((TauCeti.PDE.shiftSymmPoly k A).roots.filter (0 < ·)).card + d := by
      induction d with
      | zero => simp
      | succ d ih =>
        have hder := TauCeti.PDE.derivative_shiftSymmPoly (by omega : 1 ≤ k + d + 1) hd A
        have hr := card_roots_pos_le_derivative (TauCeti.PDE.shiftSymmPoly (k + d + 1) A)
        rw [hder, roots_C_mul _ (Nat.cast_ne_zero.mpr (by omega)), Nat.add_sub_cancel] at hr
        exact hr.trans (Nat.add_le_add_right (ih (by omega)) 1)
    have hbound := hstep (n - k) (by omega); rw [Nat.add_sub_of_le hkn, hk_zero, zero_add] at hbound
    have hn_poly : TauCeti.PDE.shiftSymmPoly n A = ∏ i : Fin n, (X - C (-x i)) := by
      apply Polynomial.funext; intro t
      rw [TauCeti.PDE.eval_shiftSymmPoly le_rfl, TauCeti.PDE.elemSymmMatrix_self,
        show A + t • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal fun i ↦ t - (-x i) by
          ext i j; by_cases h : i = j <;> simp [A, h, sub_neg_eq_add, add_comm],
        Matrix.det_diagonal, eval_prod]; simp
    have hcard_eq : #{i : Fin n | x i < 0} =
        ((TauCeti.PDE.shiftSymmPoly n A).roots.filter (0 < ·)).card := by
      rw [hn_poly, roots_prod_X_sub_C_map, Multiset.filter_map, Multiset.card_map]
      change (Finset.univ.filter (fun i : Fin n ↦ x i < 0)).card =
        (Finset.univ.val.filter (fun i : Fin n ↦ 0 < -x i)).card
      rw [← Finset.filter_val]; congr 2; ext i; simp
    rwa [hcard_eq]

private theorem eval_esymm_comp_succAbove_of_eq_zero {m : ℕ} {x : Fin (m + 1) → ℝ}
    {j : Fin (m + 1)} (hj : x j = 0) (l : ℕ) :
    MvPolynomial.eval (x ∘ j.succAbove) (MvPolynomial.esymm (Fin m) ℝ l) =
      MvPolynomial.eval x (MvPolynomial.esymm (Fin (m + 1)) ℝ l) := by
  rw [eval_esymm_eq_sum, eval_esymm_eq_sum]
  let e : Fin m ↪ Fin (m + 1) := ⟨j.succAbove, Fin.succAbove_right_injective⟩
  let S := ((Finset.univ : Finset (Fin (m + 1))).powersetCard l).filter (j ∉ ·)
  rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ _) fun s hs hns ↦
    Finset.prod_eq_zero (by_contra fun h ↦ hns (Finset.mem_filter.mpr ⟨hs, h⟩)) hj]
  have hpre (s : Finset (Fin (m + 1))) (hs : s ∈ S) :
      (s.preimage j.succAbove Fin.succAbove_right_injective.injOn).map e = s := by
    ext i; simp only [Finset.mem_map, Finset.mem_preimage, e, Function.Embedding.coeFn_mk]
    refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hi ↦ ?_⟩
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (x := i) (y := j) fun h ↦
      (Finset.mem_filter.mp hs).2 (by subst h; exact hi)
    exact ⟨a, ha ▸ hi, ha⟩
  refine Finset.sum_bij (fun t _ ↦ t.map e) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦
      Finset.map_injective e h) (fun s hs ↦ ?_) (fun t _ ↦ by rw [Finset.prod_map]; rfl)
  · rw [Finset.mem_powersetCard] at ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      simpa using ht.2⟩, fun hm ↦ ?_⟩
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hm; exact Fin.succAbove_ne j a ha
  · refine ⟨s.preimage j.succAbove Fin.succAbove_right_injective.injOn,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hpre s hs⟩
    rw [← Finset.card_map e, hpre s hs]
    exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2

/-- Dropping a zero coordinate via `Fin.succAbove` preserves membership in $H(e_k^\cdot)$. -/
theorem mem_hyperbolicConeEsymm_comp_succAbove_of_eq_zero {m k : ℕ} {x : Fin (m + 1) → ℝ}
    {j : Fin (m + 1)} (hj : x j = 0) (hx : x ∈ hyperbolicConeEsymm (m + 1) k) :
    x ∘ j.succAbove ∈ hyperbolicConeEsymm m k := by
  rw [mem_hyperbolicConeEsymm_iff]; intro l hl
  rw [eval_esymm_comp_succAbove_of_eq_zero hj l]; exact (mem_hyperbolicConeEsymm_iff.mp hx) l hl

/-- If $k < n$, $x \in H(e_k^n)$, and $x$ has a zero entry, then $x$ has $\le n - k - 1$
negative entries. -/
theorem card_neg_le_of_mem_hyperbolicConeEsymm_of_zero {n k : ℕ} (hkn : k < n)
    {x : Fin n → ℝ} (hx : x ∈ hyperbolicConeEsymm n k) {j : Fin n} (hj : x j = 0) :
    #{i : Fin n | x i < 0} ≤ n - k - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hbound := card_neg_le_of_mem_hyperbolicConeEsymm (by omega : k ≤ m)
    (mem_hyperbolicConeEsymm_comp_succAbove_of_eq_zero hj hx)
  have hcard : #{i : Fin (m + 1) | x i < 0} = #{a : Fin m | (x ∘ j.succAbove) a < 0} := by
    symm; refine Finset.card_bij (fun a _ ↦ j.succAbove a) (fun _ ha ↦ by simpa using ha)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h) fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (x := i) (y := j) fun h ↦ by
      subst h; rw [hj] at hi; exact lt_irrefl 0 hi.2
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [ha] using hi.2⟩, ha⟩
  rw [hcard]; omega

/-- If $k < n$, $x \in H(e_k^n)$, and $x$ has $n - k$ negative entries, then $x$ has no zeros. -/
theorem ne_zero_of_mem_hyperbolicConeEsymm_of_card_neg_eq {n k : ℕ} (hkn : k < n)
    {x : Fin n → ℝ} (hx : x ∈ hyperbolicConeEsymm n k)
    (hcard : #{i : Fin n | x i < 0} = n - k) : ∀ i : Fin n, x i ≠ 0 :=
  fun j hj ↦ by have := card_neg_le_of_mem_hyperbolicConeEsymm_of_zero hkn hx hj; omega

/-- For $1 \le k < n$, there exists $u \in \partial H(e_k^n)$ with $e_k^n(u) = 0$, $n - k$
negative entries, and no zero entries. -/
theorem mem_hyperbolicConeEsymm_neg_witness {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ u : Fin n → ℝ, u ∈ frontier (hyperbolicConeEsymm n k) ∧
      MvPolynomial.eval u (MvPolynomial.esymm (Fin n) ℝ k) = 0 ∧
      #{i : Fin n | u i < 0} = n - k ∧ ∀ i : Fin n, u i ≠ 0 := by
  let u : ℝ → Fin n → ℝ := fun s i ↦ if i.1 < n - k then -1 else s
  have hcard_neg : #{i : Fin n | i.1 < n - k} = n - k :=
    (Finset.card_bij (t := (Finset.univ : Finset (Fin (n - k))))
      (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩)).trans
      (by simp)
  have hnot0 : u 0 ∉ hyperbolicConeEsymm n k := fun hmem ↦ by
    have h1 := (mem_hyperbolicConeEsymm_iff.mp hmem) 1 hk1
    rw [eval_esymm_eq_sum, Finset.powersetCard_one, Finset.sum_map] at h1
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton] at h1
    have hA : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k), u 0 i =
        ∑ _ ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k), (-1 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [u, (Finset.mem_filter.mp hi).2]
    have hB : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < n - k), u 0 i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [u, (Finset.mem_filter.mp hi).2]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < n - k),
      hA, Finset.sum_const, hcard_neg, nsmul_eq_mul, mul_neg_one, hB, add_zero] at h1
    linarith [show (0 : ℝ) < ((n - k : ℕ) : ℝ) from Nat.cast_pos.mpr (by omega)]
  let S₀ : ℝ := (2 : ℝ) ^ n + 1
  have hS0_ge1 : 1 ≤ S₀ := by have : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
                              linarith
  have hS0 : u S₀ ∈ hyperbolicConeEsymm n k := by
    rw [mem_hyperbolicConeEsymm_iff]; intro l hl
    rcases Nat.eq_zero_or_pos l with rfl | hl1
    · simp
    · rw [eval_esymm_eq_sum]
      let I : Finset (Fin n) := Finset.univ.filter fun i ↦ n - k ≤ i.1; let G := I.powersetCard l
      have hIc : I.card = k := by
        rw [show I = (Finset.univ.filter fun i : Fin n ↦ i.1 < n - k)ᶜ by ext i; simp [I],
          Finset.card_compl, Fintype.card_fin, hcard_neg]; omega
      have hG : S₀ ^ l ≤ ∑ T ∈ G, ∏ i ∈ T, u S₀ i := by
        have ht : ∀ T ∈ G, ∏ i ∈ T, u S₀ i = S₀ ^ l := fun T hT ↦ by
          rcases Finset.mem_powersetCard.mp hT with ⟨hTI, hTl⟩
          have hp : ∏ i ∈ T, u S₀ i = ∏ _ ∈ T, S₀ := Finset.prod_congr rfl fun i hi ↦ by
            have hni := (Finset.mem_filter.mp (hTI hi)).2; simp [u, not_lt.mpr hni]
          rw [hp, Finset.prod_const, hTl]
        rw [Finset.sum_congr rfl ht, Finset.sum_const, nsmul_eq_mul]
        exact le_mul_of_one_le_left (pow_nonneg (by positivity) l)
          (Nat.one_le_cast.mpr (by rw [Finset.card_powersetCard, hIc]; exact Nat.choose_pos hl))
      have hR : -((2 : ℝ) ^ n * S₀ ^ (l - 1)) ≤
          ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard l \ G, ∏ i ∈ T, u S₀ i := by
        have ht : ∀ T ∈ (Finset.univ : Finset (Fin n)).powersetCard l \ G,
            -(S₀ ^ (l - 1)) ≤ ∏ i ∈ T, u S₀ i := fun T hT ↦ by
          rw [Finset.mem_sdiff, Finset.mem_powersetCard, Finset.mem_powersetCard] at hT
          obtain ⟨i₀, hi₀T, hi₀nI⟩ := Finset.not_subset.mp fun h ↦ hT.2 ⟨h, hT.1.2⟩
          have hi₀ : i₀.1 < n - k := by
            by_contra h; exact hi₀nI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp h⟩)
          have habs : |∏ i ∈ T, u S₀ i| ≤ S₀ ^ (l - 1) := by
            rw [Finset.abs_prod, ← Finset.mul_prod_erase T (fun i ↦ |u S₀ i|) hi₀T,
              show |u S₀ i₀| = 1 by simp [u, hi₀], one_mul]
            refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_).trans_eq
              (by rw [Finset.prod_const, Finset.card_erase_of_mem hi₀T, hT.1.2])
            by_cases h : i.1 < n - k
            · simp [u, h, hS0_ge1]
            · simp [u, h, abs_of_nonneg (by linarith : 0 ≤ S₀)]
          linarith [(abs_le.mp habs).1]
        have hc : (((Finset.univ : Finset (Fin n)).powersetCard l \ G).card : ℝ) ≤
            (2 : ℝ) ^ n := by
          exact_mod_cast ((Finset.card_le_card (Finset.sdiff_subset.trans fun _ _ ↦
            Finset.mem_powerset.mpr (Finset.subset_univ _))).trans_eq (by simp))
        calc -((2 : ℝ) ^ n * S₀ ^ (l - 1))
            ≤ -(((Finset.univ : Finset (Fin n)).powersetCard l \ G).card : ℝ) *
                S₀ ^ (l - 1) := by nlinarith [pow_nonneg (by positivity : 0 ≤ S₀) (l - 1)]
          _ = ∑ _ ∈ (Finset.univ : Finset (Fin n)).powersetCard l \ G, -(S₀ ^ (l - 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ _ := Finset.sum_le_sum ht
      rw [← Finset.sum_sdiff (Finset.powersetCard_mono (Finset.subset_univ I))]
      have hdiff : 0 ≤ S₀ ^ l - (2 : ℝ) ^ n * S₀ ^ (l - 1) := by
        rw [show S₀ ^ l = S₀ * S₀ ^ (l - 1) by rw [← pow_succ', Nat.sub_add_cancel hl1]]
        nlinarith [pow_nonneg (by positivity : 0 ≤ S₀) (l - 1),
          show S₀ - (2 : ℝ) ^ n = 1 by dsimp [S₀]; ring]
      linarith
  let A : Set ℝ := {s ∈ Set.Icc (0 : ℝ) S₀ | u s ∈ hyperbolicConeEsymm n k}
  have hcont_u : Continuous u := continuous_pi fun i ↦ by
    by_cases h : i.1 < n - k <;> simp only [u, h, ↓reduceIte]
    · exact continuous_const
    · exact continuous_id
  have hcl_A : IsClosed A :=
    isClosed_Icc.inter ((isClosed_hyperbolicConeEsymm n k).preimage hcont_u)
  have hbdd_A : BddBelow A := ⟨0, fun _ hs ↦ hs.1.1⟩
  let sstar := sInf A
  have hsA : sstar ∈ A := hcl_A.csInf_mem ⟨S₀, ⟨by linarith, le_rfl⟩, hS0⟩ hbdd_A
  have hs_pos : 0 < sstar := lt_of_le_of_ne hsA.1.1 fun h0 ↦ hnot0 (h0 ▸ hsA.2)
  have hfr : u sstar ∈ frontier (hyperbolicConeEsymm n k) := by
    by_contra hnotfr
    have hint : u sstar ∈ interior (hyperbolicConeEsymm n k) := by
      by_contra hni; exact hnotfr ⟨subset_closure hsA.2, hni⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hcont_u.continuousAt (x := sstar)).eventually (mem_interior_iff_mem_nhds.mp hint))
    have hmin_pos : 0 < min (sstar / 2) (δ / 2) := lt_min (half_pos hs_pos) (half_pos hδ)
    let s' := sstar - min (sstar / 2) (δ / 2)
    have hdist : dist s' sstar < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith [min_le_right (sstar / 2) (δ / 2)]
    have hs'_mem : s' ∈ A :=
      ⟨⟨by linarith [min_le_left (sstar / 2) (δ / 2)], by linarith [hsA.1.2]⟩, hball hdist⟩
    linarith [csInf_le hbdd_A hs'_mem]
  refine ⟨u sstar, hfr, (mem_frontier_hyperbolicConeEsymm_iff hk1 hkn.le hsA.2).mp hfr, ?_, ?_⟩
  · rw [← hcard_neg]; congr 1; ext i
    by_cases h : i.1 < n - k <;> simp [u, h, not_lt.mpr hs_pos.le]
  · intro i; by_cases h : i.1 < n - k <;> simp [u, h, hs_pos.ne']

end Papers.arxiv_2012_04031
