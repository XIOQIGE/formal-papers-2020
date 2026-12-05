module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Coey, Lea Kapelevich, Juan Pablo
   Vielma, "Solving natural conic formulations with Hypatia.jl", arXiv:2005.01136,
   https://arxiv.org/abs/2005.01136. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_01136.NormAndSpectralCones

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Topology.Sequences

/-!
# Polynomial Weighted Sum-of-Squares Scalar and Matrix Cones

This module formalizes under standard Lean axioms the interpolant-basis polynomial weighted
sum-of-squares (WSOS) scalar and symmetric-matrix proper cones ($\mathcal{K}_{\mathrm{SOS}(P)}$,
$\mathcal{K}_{\mathrm{SOS}(P)}^\ast$, $\mathcal{K}_{\mathrm{matSOS}(P)}$, and
$\mathcal{K}_{\mathrm{matSOS}(P)}^\ast$), their unconditional topological closedness, Hilbert
inner-product duality, salience, solidness, and regularity criteria, the $t = 1$ reduction,
positive-semidefinite extended formulations, and a Chebyshev–Lobatto quadratic benchmark from
Coey, Kapelevich, and Vielma, *Solving natural conic formulations with Hypatia.jl*
(`arXiv:2005.01136`).

## Main declarations

- `piPsdEquiv`, `psdProdVecCone`, `innerDual_psdProdVecCone`, `isRegular_psdProdVecCone`.
- `pointSymmVec`, `matWsosSlice`, `ofPointSymmMat`, `inner_eq_sum_inner_matWsosSlice`,
  `matBlock`, `ofMatBlocks`, `oneMulEquiv`.
- `wsosConeSet`, `isClosed_wsosConeSet`, `wsosCone`, `wsosDualCone`, `innerDual_wsosCone`,
  `innerDual_wsosDualCone`, `isSalient_wsosCone`, `isSolid_wsosDualCone`,
  `isSolid_wsosDualCone_of_exists_posDef`.
- `matWsosConeSet`, `isClosed_matWsosConeSet`, `matWsosCone`, `matWsosDualCone`,
  `innerDual_matWsosCone`, `innerDual_matWsosDualCone`, `isSalient_matWsosCone`,
  `mem_matWsosCone_one_iff`, `mem_matWsosDualCone_one_iff`.
- `wsosDualConeEF`, `wsosConeEF`, `matWsosConeEF`, `matWsosDualConeEF`, `chebQuadP`,
  `isRegular_wsosCone_chebQuadP`, `isRegular_matWsosCone_chebQuadP`.

## Source correspondence

- `sections/cones.tex` (, , ,
  , lines 323–345): `wsosConeSet`, `isClosed_wsosConeSet`, `wsosCone`,
  `wsosDualCone`, `innerDual_wsosCone`, `innerDual_wsosDualCone`, `isSalient_wsosCone`,
  `isSolid_wsosDualCone`, `isSolid_wsosDualCone_of_exists_posDef`.
- `sections/cones.tex` (, , lines 346–376):
  `pointSymmVec`, `matWsosSlice`, `ofPointSymmMat`, `inner_eq_sum_inner_matWsosSlice`, `matBlock`,
  `ofMatBlocks`, `matWsosConeSet`, `isClosed_matWsosConeSet`, `matWsosCone`, `matWsosDualCone`,
  `innerDual_matWsosCone`, `innerDual_matWsosDualCone`, `isSalient_matWsosCone`, `oneMulEquiv`,
  `mem_matWsosCone_one_iff`, `mem_matWsosDualCone_one_iff`.
- `sections/cones.tex` (, lines 76–78, and lines 378–380) and
  `sections/testing/polymin.tex` (, lines 4–16): `piPsdEquiv`,
  `psdProdVecCone`, `wsosDualConeEF`, `wsosConeEF`, `matWsosConeEF`, `matWsosDualConeEF`,
  `chebQuadP`, `isRegular_wsosCone_chebQuadP`, `isRegular_matWsosCone_chebQuadP`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2005_01136

/-! ### 1. Positive-semidefinite congruence range and trace compactness helpers -/

private lemma tendsto_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {a : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) a (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) a (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma diagonal_add_pi {n : ℕ} (u v : Fin n → ℝ) :
    Matrix.diagonal (u + v) = Matrix.diagonal u + Matrix.diagonal v := by
  ext i j; simp only [Matrix.diagonal_apply, Matrix.add_apply, Pi.add_apply]; split_ifs <;> ring
private lemma diagonal_smul_pi {n : ℕ} (c : ℝ) (u : Fin n → ℝ) :
    Matrix.diagonal (c • u) = c • Matrix.diagonal u := by
  ext i j; simp only [Matrix.diagonal_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring
private lemma posSemidef_sandwich {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    {Θ : Matrix (Fin m) (Fin m) ℝ} (hΘ : Θ.PosSemidef) : (A * Θ * Aᵀ).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hΘ.conjTranspose_mul_mul_same Aᵀ
private lemma single_dotProduct_mulVec_single {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : Pi.single i (1 : ℝ) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := by
  simp [dotProduct, Matrix.mulVec, Pi.single_apply]
private lemma diag_nonneg_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (i : Fin n) : 0 ≤ M i i := by
  have h := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  rwa [star_trivial, single_dotProduct_mulVec_single] at h

private lemma abs_apply_le_trace_of_posSemidef {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosSemidef) (i j : Fin n) : |M i j| ≤ M.trace := by
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  let ei : Fin n → ℝ := Pi.single i 1; let ej : Fin n → ℝ := Pi.single j 1
  have hii := single_dotProduct_mulVec_single M i i
  have hjj := single_dotProduct_mulVec_single M j j
  have hij := single_dotProduct_mulVec_single M i j
  have hji := (single_dotProduct_mulVec_single M j i).trans (hsymm.apply i j)
  have hpos := hM.dotProduct_mulVec_nonneg (ei + ej)
  rw [star_trivial, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    hii, hij, hji, hjj] at hpos
  have hneg := hM.dotProduct_mulVec_nonneg (ei - ej)
  rw [star_trivial, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    hii, hij, hji, hjj] at hneg
  have hi_le : M i i ≤ M.trace :=
    Finset.single_le_sum (fun k _ ↦ diag_nonneg_of_posSemidef hM k) (Finset.mem_univ i)
  have hj_le : M j j ≤ M.trace :=
    Finset.single_le_sum (fun k _ ↦ diag_nonneg_of_posSemidef hM k) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma exists_posSemidef_sandwich_iff {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (∃ Θ : Matrix (Fin m) (Fin m) ℝ, Θ.PosSemidef ∧ M = A * Θ * Aᵀ) ↔
      M.PosSemidef ∧ ∀ y : Fin n → ℝ, Aᵀ *ᵥ y = 0 → M *ᵥ y = 0 := by
  refine ⟨fun ⟨Θ, hΘ, hM⟩ ↦ ⟨hM ▸ posSemidef_sandwich A hΘ, fun y hy ↦ ?_⟩, fun ⟨hM, hker⟩ ↦ ?_⟩
  · rw [hM, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy,
      Matrix.mulVec_zero, Matrix.mulVec_zero]
  · open scoped MatrixOrder in
    let R : Matrix (Fin n) (Fin n) ℝ := CFC.sqrt M
    have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg M)).isHermitian
    have hRR : R * R = M := CFC.sqrt_mul_sqrt_self M hM.nonneg
    have hR_ker : ∀ y : Fin n → ℝ, Aᵀ *ᵥ y = 0 → R *ᵥ y = 0 := fun y hy ↦ by
      refine dotProduct_self_eq_zero.mp ?_
      calc (R *ᵥ y) ⬝ᵥ (R *ᵥ y) = ((R *ᵥ y) ᵥ* R) ⬝ᵥ y := Matrix.dotProduct_mulVec (R *ᵥ y) R y
        _ = ((R *ᵥ y) ᵥ* Rᵀ) ⬝ᵥ y := by congr 2; exact hR_symm.eq.symm
        _ = ((R * R) *ᵥ y) ⬝ᵥ y := by rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
        _ = 0 := by rw [hRR, hker y hy, zero_dotProduct]
    let L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      { toFun := fun u ↦ WithLp.toLp 2 (A *ᵥ u.ofLp)
        map_add' := fun u v ↦ by ext i; exact congrFun (Matrix.mulVec_add A u.ofLp v.ofLp) i
        map_smul' := fun c u ↦ by ext i; exact congrFun (Matrix.mulVec_smul A c u.ofLp) i }
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range L
    have hcol_mem : ∀ j : Fin n,
        (WithLp.toLp 2 fun i : Fin n ↦ R i j : EuclideanSpace ℝ (Fin n)) ∈ W := fun j ↦ by
      have _ : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
      rw [← Submodule.orthogonal_orthogonal (K := W), Submodule.mem_orthogonal']
      intro v hv
      have hAtv : Aᵀ *ᵥ v.ofLp = 0 := by
        let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Aᵀ *ᵥ v.ofLp)
        have h0 : inner ℝ (L u) v = 0 := hv (L u) ⟨u, rfl⟩
        refine dotProduct_self_eq_zero.mp ?_
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        have heq : (A *ᵥ (Aᵀ *ᵥ v.ofLp)) ⬝ᵥ v.ofLp = inner ℝ (L u) v := by
          rw [PiLp.inner_apply, dotProduct]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [L, u, mul_comm]
        rw [heq, h0]
      rw [PiLp.inner_apply]
      trans (R *ᵥ v.ofLp) j
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        change v.ofLp i * R i j = R j i * v.ofLp i
        rw [hR_symm.apply j i, mul_comm]
      · exact congrFun (hR_ker v.ofLp hAtv) j
    let C : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun k j ↦ ((hcol_mem j).choose).ofLp k
    have hAC : A * C = R := Matrix.ext fun i j ↦ by
      simpa [L, C, Matrix.mul_apply, Matrix.mulVec, dotProduct] using
        congrFun (congrArg WithLp.ofLp (hcol_mem j).choose_spec) i
    refine ⟨C * Cᵀ, ?_, ?_⟩
    · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_self_mul_conjTranspose C
    · calc M = R * R := hRR.symm
        _ = R * Rᵀ := by rw [hR_symm.eq]
        _ = (A * C) * (A * C)ᵀ := by rw [hAC]
        _ = A * (C * Cᵀ) * Aᵀ := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private lemma exists_subseq_tendsto_sandwich {r n : ℕ} {m : Fin r → ℕ}
    (A : ∀ l : Fin r, Matrix (Fin n) (Fin (m l)) ℝ)
    {Θ : ℕ → ∀ l : Fin r, Matrix (Fin (m l)) (Fin (m l)) ℝ} (hΘ : ∀ k l, (Θ k l).PosSemidef)
    {b : ℕ → ℝ} {b₀ : ℝ} (hb_lim : Filter.Tendsto b Filter.atTop (nhds b₀))
    (hb : ∀ k l, (A l * Θ k l * (A l)ᵀ).trace ≤ b k) :
    ∃ (Θ₀ : ∀ l : Fin r, Matrix (Fin (m l)) (Fin (m l)) ℝ) (ψ : ℕ → ℕ),
      Filter.Tendsto ψ Filter.atTop Filter.atTop ∧ (∀ l, (Θ₀ l).PosSemidef) ∧
        ∀ (l : Fin r) (p q : Fin n),
          Filter.Tendsto (fun k ↦ (A l * Θ (ψ k) l * (A l)ᵀ) p q) Filter.atTop
            (nhds ((A l * Θ₀ l * (A l)ᵀ) p q)) := by
  let M : ℕ → Fin r → Fin n → Fin n → ℝ := fun k l p q ↦ (A l * Θ k l * (A l)ᵀ) p q
  have hM_prop : ∀ k l, (A l * Θ k l * (A l)ᵀ).PosSemidef ∧
      ∀ y : Fin n → ℝ, (A l)ᵀ *ᵥ y = 0 → (A l * Θ k l * (A l)ᵀ) *ᵥ y = 0 :=
    fun k l ↦ (exists_posSemidef_sandwich_iff (A l) _).mp ⟨Θ k l, hΘ k l, rfl⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hb_lim.eventually (Iio_mem_nhds (lt_add_one b₀)))
  let box : Set (Fin r → Fin n → Fin n → ℝ) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-(b₀ + 1)) (b₀ + 1)
  have hbox_comp : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem_box : ∀ k : ℕ, M (k + N) ∈ box := fun k l _ p _ q _ ↦
    abs_le.mp ((abs_apply_le_trace_of_posSemidef (hM_prop (k + N) l).1 p q).trans
      ((hb (k + N) l).trans (hN (k + N) (Nat.le_add_left N k)).le))
  obtain ⟨M₀, -, φ, hφ_mono, hφ_lim⟩ := hbox_comp.tendsto_subseq hmem_box
  let ψ : ℕ → ℕ := fun k ↦ φ k + N
  have hψ := Filter.tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) N) hφ_mono.tendsto_atTop
  have hentry : ∀ (l : Fin r) (p q : Fin n),
      Filter.Tendsto (fun k ↦ M (ψ k) l p q) Filter.atTop (nhds (M₀ l p q)) := fun l p q ↦
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hφ_lim) l)) p)) q
  have hM₀_ex : ∀ l : Fin r, ∃ Θl : Matrix (Fin (m l)) (Fin (m l)) ℝ,
      Θl.PosSemidef ∧ Matrix.of (M₀ l) = A l * Θl * (A l)ᵀ := fun l ↦ by
    rw [exists_posSemidef_sandwich_iff]
    refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_, fun y hy ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]; ext p q; simp only [Matrix.of_apply]
      have hsymm : ∀ k, M (ψ k) l q p = M (ψ k) l p q := fun k ↦
        (Matrix.isHermitian_iff_isSymm.mp (hM_prop (ψ k) l).1.isHermitian).apply p q
      exact tendsto_nhds_unique (hentry l q p) (by simpa only [hsymm] using hentry l p q)
    · have hquad : Filter.Tendsto (fun k ↦ star x ⬝ᵥ ((A l * Θ (ψ k) l * (A l)ᵀ) *ᵥ x))
          Filter.atTop (nhds (star x ⬝ᵥ (Matrix.of (M₀ l) *ᵥ x))) := by
        simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply]
        exact tendsto_sum_real Finset.univ fun i _ ↦ Filter.Tendsto.const_mul (x i)
          (tendsto_sum_real Finset.univ fun j _ ↦ Filter.Tendsto.mul_const (x j) (hentry l i j))
      exact ge_of_tendsto hquad
        (Filter.Eventually.of_forall fun k ↦ (hM_prop (ψ k) l).1.dotProduct_mulVec_nonneg x)
    · ext p
      have ht : Filter.Tendsto (fun k ↦ ((A l * Θ (ψ k) l * (A l)ᵀ) *ᵥ y) p)
          Filter.atTop (nhds ((Matrix.of (M₀ l) *ᵥ y) p)) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
        exact tendsto_sum_real Finset.univ fun q _ ↦ Filter.Tendsto.mul_const (y q) (hentry l p q)
      have h0 : (fun k ↦ ((A l * Θ (ψ k) l * (A l)ᵀ) *ᵥ y) p) = fun _ ↦ 0 :=
        funext fun k ↦ congrFun ((hM_prop (ψ k) l).2 y hy) p
      exact tendsto_nhds_unique ht (h0 ▸ tendsto_const_nhds)
  choose Θ₀ hΘ₀ hM₀_eq using hM₀_ex
  exact ⟨Θ₀, ψ, hψ, hΘ₀, fun l p q ↦ by rw [← hM₀_eq l, Matrix.of_apply]; exact hentry l p q⟩

private lemma trace_diagonal_mul_sandwich {n m : ℕ} (v : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) (Θ : Matrix (Fin m) (Fin m) ℝ) :
    (∑ u : Fin n, v u * (A * Θ * Aᵀ) u u) = (((Aᵀ * Matrix.diagonal v * A) * Θ)).trace := by
  rw [Finset.sum_congr rfl fun u _ ↦ (Matrix.diagonal_mul v (A * Θ * Aᵀ) u u).symm]
  calc (Matrix.diagonal v * (A * Θ * Aᵀ)).trace
      = ((Matrix.diagonal v * A * Θ) * Aᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Aᵀ * (Matrix.diagonal v * A * Θ)).trace := Matrix.trace_mul_comm _ _
    _ = (((Aᵀ * Matrix.diagonal v * A) * Θ)).trace := by simp only [Matrix.mul_assoc]

private lemma isSymm_transpose_mul_diagonal_mul {n m : ℕ} (v : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin m) ℝ) : (Aᵀ * Matrix.diagonal v * A).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose]; simp only [Matrix.mul_assoc]

/-! ### 2. Flattened Cartesian products of vectorized PSD cones -/

/-- Splits a dependent sigma over `Fin (r + 1)` into the `0` fiber and the `Fin r` tail. -/
def sigmaFinSuccEquiv {r : ℕ} (α : Fin (r + 1) → Type*) :
    (Σ l : Fin (r + 1), α l) ≃ α 0 ⊕ (Σ j : Fin r, α j.succ) where
  toFun p := Fin.cases (fun x₀ ↦ Sum.inl x₀) (fun j xj ↦ Sum.inr ⟨j, xj⟩) p.1 p.2
  invFun := Sum.elim (fun x₀ ↦ ⟨0, x₀⟩) (fun p ↦ ⟨p.1.succ, p.2⟩)
  left_inv := fun ⟨l, x⟩ ↦ by refine Fin.cases (fun _ ↦ rfl) (fun _ _ ↦ rfl) l x
  right_inv s := by rcases s with x₀ | ⟨j, xj⟩ <;> rfl

/-- Canonical block-concatenation index bijection `(Σ l : Fin r, Fin (q l)) ≃ Fin (∑ l, q l)`. -/
def sigmaFinEquiv : ∀ {r : ℕ} (q : Fin r → ℕ), (Σ l : Fin r, Fin (q l)) ≃ Fin (∑ l : Fin r, q l)
  | 0, _ => ⟨fun p ↦ p.1.elim0, fun k ↦ k.elim0, fun p ↦ p.1.elim0, fun k ↦ k.elim0⟩
  | r + 1, q => ((sigmaFinSuccEquiv fun l ↦ Fin (q l)).trans
      (Equiv.sumCongr (Equiv.refl (Fin (q 0))) (sigmaFinEquiv fun j : Fin r ↦ q j.succ))).trans
      (finSumFinEquiv.trans (finCongr (Fin.sum_univ_succ q).symm))

private lemma sigmaFinEquiv_symm_eval {r : ℕ} {q : Fin r → ℕ}
    (f : ∀ l : Fin r, Fin (q l) → ℝ) (l : Fin r) (i : Fin (q l)) :
    f ((sigmaFinEquiv q).symm (sigmaFinEquiv q ⟨l, i⟩)).1
      ((sigmaFinEquiv q).symm (sigmaFinEquiv q ⟨l, i⟩)).2 = f l i := by rw [Equiv.symm_apply_apply]

/-- Canonical linear isometry equivalence flattening a `PiLp 2` product of `r` vectorized symmetric
matrix spaces `ℝ^(sdim (m l))` into `ℝ^(∑ l, sdim (m l))`. -/
def piPsdEquiv {r : ℕ} (m : Fin r → ℕ) :
    PiLp 2 (fun l : Fin r ↦ EuclideanSpace ℝ (Fin (sdim (m l)))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (m l))) where
  toFun x := WithLp.toLp 2 fun k ↦
    x ((sigmaFinEquiv fun l ↦ sdim (m l)).symm k).1 ((sigmaFinEquiv fun l ↦ sdim (m l)).symm k).2
  invFun y := WithLp.toLp 2 fun l ↦
    WithLp.toLp 2 fun i ↦ y (sigmaFinEquiv (fun l' ↦ sdim (m l')) ⟨l, i⟩)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv x := by ext l i; exact sigmaFinEquiv_symm_eval (fun l' i' ↦ x l' i') l i
  right_inv y := by
    ext k; change y (sigmaFinEquiv _ ⟨((sigmaFinEquiv _).symm k).1,
      ((sigmaFinEquiv _).symm k).2⟩) = y k
    rw [Sigma.eta, Equiv.apply_symm_apply]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(WithLp.toLp 2 _ : EuclideanSpace ℝ _)‖ ^ 2 = ‖x‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2,
      ← (sigmaFinEquiv (fun l ↦ sdim (m l))).sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦
      congrArg (fun v : ℝ ↦ ‖v‖ ^ 2) (sigmaFinEquiv_symm_eval (fun l' i' ↦ x l' i') l i)

@[simp, grind =] lemma piPsdEquiv_symm_apply {r : ℕ} (m : Fin r → ℕ)
    (y : EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (m l)))) (l : Fin r) (i : Fin (sdim (m l))) :
    (piPsdEquiv m).symm y l i = y (sigmaFinEquiv (fun l' ↦ sdim (m l')) ⟨l, i⟩) := rfl

/-- Flattened Cartesian product $\prod_{l=1}^r \mathcal{K}_{\succeq(m_l)}$ of `r` vectorized
positive semidefinite cones in `ℝ^(∑ l, sdim (m l))`. -/
noncomputable def psdProdVecCone {r : ℕ} (m : Fin r → ℕ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (m l)))) :=
  (piProperCone fun l : Fin r ↦ psdVecCone (m l)).comap
    (piPsdEquiv m).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma psdProdVecCone_def {r : ℕ} (m : Fin r → ℕ) :
    psdProdVecCone m = (piProperCone fun l : Fin r ↦ psdVecCone (m l)).comap
      (piPsdEquiv m).symm.toContinuousLinearEquiv.toContinuousLinearMap := rfl

@[simp, grind =] lemma mem_psdProdVecCone_iff {r : ℕ} {m : Fin r → ℕ}
    {y : EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (m l)))} :
    y ∈ psdProdVecCone m ↔ ∀ l : Fin r, (matSymm ((piPsdEquiv m).symm y l)).PosSemidef := by
  rw [psdProdVecCone_def, ProperCone.mem_comap]
  change (piPsdEquiv m).symm y ∈ piProperCone (fun l ↦ psdVecCone (m l)) ↔ _
  simp only [mem_piProperCone_iff, mem_psdVecCone_iff]

theorem mem_interior_psdProdVecCone_iff {r : ℕ} {m : Fin r → ℕ}
    {y : EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (m l)))} :
    y ∈ interior (psdProdVecCone m : Set (EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (m l))))) ↔
      ∀ l : Fin r, (matSymm ((piPsdEquiv m).symm y l)).PosDef := by
  let e := (piPsdEquiv m).symm.toContinuousLinearEquiv.toHomeomorph
  rw [show (psdProdVecCone m : Set _) = e ⁻¹' (piProperCone fun l ↦ psdVecCone (m l) : Set _)
    from rfl, ← e.preimage_interior, Set.mem_preimage, mem_interior_piProperCone_iff]
  exact forall_congr' fun l ↦ mem_interior_psdVecCone_iff

@[simp] theorem innerDual_psdProdVecCone {r : ℕ} (m : Fin r → ℕ) :
    ProperCone.innerDual (psdProdVecCone m : Set _) = psdProdVecCone m := by
  let e := (piPsdEquiv m).symm; ext z; rw [ProperCone.mem_innerDual]
  change (∀ x ∈ psdProdVecCone m, 0 ≤ inner ℝ x z) ↔ z ∈ psdProdVecCone m
  have heq : (∀ x ∈ psdProdVecCone m, 0 ≤ inner ℝ x z) ↔
      ∀ u ∈ piProperCone (fun l ↦ psdVecCone (m l)), 0 ≤ inner ℝ u (e z) := by
    refine ⟨fun h u hu ↦ ?_, fun h x hx ↦ by simpa [e.inner_map_map] using h (e x) hx⟩
    have h0 := h (e.symm u) (by change e (e.symm u) ∈ piProperCone _; rwa [e.apply_symm_apply])
    rwa [← e.inner_map_map, e.apply_symm_apply] at h0
  rw [heq, show (∀ u ∈ piProperCone (fun l ↦ psdVecCone (m l)), 0 ≤ inner ℝ u (e z)) ↔
    e z ∈ ProperCone.innerDual (piProperCone (fun l ↦ psdVecCone (m l)) : Set _) from
    ProperCone.mem_innerDual.symm, innerDual_piProperCone]; simp only [innerDual_psdVecCone]; rfl

theorem isRegular_psdProdVecCone {r : ℕ} (m : Fin r → ℕ) : (psdProdVecCone m).IsRegular :=
  (ProperCone.isSelfDual_iff.mpr (innerDual_psdProdVecCone m)).isRegular

/-! ### 3. Contiguous symmetric-matrix slices and equal-size matrix blocks -/

section SlicesAndBlocks
variable {t d m : ℕ}

lemma sliceIdx_lt (α : Fin (sdim t)) (u : Fin d) : α.1 * d + u.1 < sdim t * d :=
  calc α.1 * d + u.1 < α.1 * d + d := Nat.add_lt_add_left u.2 _
    _ = (α.1 + 1) * d := (Nat.succ_mul α.1 d).symm
    _ ≤ sdim t * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt α.2)

/-- Contiguous slice index bijection `(α, u) ↦ α * d + u` on `Fin (sdim t) × Fin d`. -/
def sliceIdxEquiv (t d : ℕ) : Fin (sdim t) × Fin d ≃ Fin (sdim t * d) :=
  (rectIdxEquiv d (sdim t)).trans (finCongr (Nat.mul_comm d (sdim t)))

lemma sliceIdxEquiv_apply (α : Fin (sdim t)) (u : Fin d) :
    sliceIdxEquiv t d (α, u) = ⟨α.1 * d + u.1, sliceIdx_lt α u⟩ := by
  ext; change (rectIdxEquiv d (sdim t) (α, u)).1 = α.1 * d + u.1; rw [rectIdxEquiv_apply]

/-- Extracts the vectorized symmetric matrix at interpolation node `u : Fin d` from
`w : EuclideanSpace ℝ (Fin (sdim t * d))`. -/
def pointSymmVec (w : EuclideanSpace ℝ (Fin (sdim t * d))) (u : Fin d) :
    EuclideanSpace ℝ (Fin (sdim t)) :=
  WithLp.toLp 2 fun α : Fin (sdim t) ↦ w ⟨α.1 * d + u.1, sliceIdx_lt α u⟩

@[simp, grind =] lemma pointSymmVec_apply (w : EuclideanSpace ℝ (Fin (sdim t * d)))
    (u : Fin d) (α : Fin (sdim t)) : pointSymmVec w u α = w ⟨α.1 * d + u.1, sliceIdx_lt α u⟩ := rfl

/-- Contiguous slice $W_{i,j,:} \in \mathbb{R}^d$ (scaled by $1 / \sqrt{2}$ off the diagonal via
`matSymm` to account for symmetry) at position `(i, j)` of the `t × t` symmetric polynomial matrix
encoded by `w : EuclideanSpace ℝ (Fin (sdim t * d))`. -/
noncomputable def matWsosSlice (w : EuclideanSpace ℝ (Fin (sdim t * d))) (i j : Fin t) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun u : Fin d ↦ matSymm (pointSymmVec w u) i j

lemma matWsosSlice_def (w : EuclideanSpace ℝ (Fin (sdim t * d))) (i j : Fin t) :
    matWsosSlice w i j = WithLp.toLp 2 fun u : Fin d ↦ matSymm (pointSymmVec w u) i j := rfl

@[simp, grind =] lemma matWsosSlice_apply (w : EuclideanSpace ℝ (Fin (sdim t * d)))
    (i j : Fin t) (u : Fin d) : matWsosSlice w i j u = matSymm (pointSymmVec w u) i j := rfl

theorem matWsosSlice_symm (w : EuclideanSpace ℝ (Fin (sdim t * d))) (i j : Fin t) :
    matWsosSlice w i j = matWsosSlice w j i := by
  ext u; exact (isSymm_matSymm (pointSymmVec w u)).apply j i

@[simp] lemma matWsosSlice_zero (i j : Fin t) :
    matWsosSlice (0 : EuclideanSpace ℝ (Fin (sdim t * d))) i j = 0 := by
  ext u; rw [matWsosSlice_apply, show pointSymmVec (0 : EuclideanSpace ℝ (Fin (sdim t * d))) u = 0
    by ext; rfl, show matSymm (0 : EuclideanSpace ℝ _) = 0 from (matSymmCLM t).map_zero]; rfl

@[simp] lemma matWsosSlice_add (w₁ w₂ : EuclideanSpace ℝ (Fin (sdim t * d))) (i j : Fin t) :
    matWsosSlice (w₁ + w₂) i j = matWsosSlice w₁ i j + matWsosSlice w₂ i j := by
  ext u; rw [matWsosSlice_apply, show pointSymmVec (w₁ + w₂) u = pointSymmVec w₁ u +
    pointSymmVec w₂ u by ext; rfl, ← matSymmCLM_apply, map_add, matSymmCLM_apply, matSymmCLM_apply,
    Matrix.add_apply, PiLp.add_apply, matWsosSlice_apply, matWsosSlice_apply]

@[simp] lemma matWsosSlice_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin (sdim t * d))) (i j : Fin t) :
    matWsosSlice (c • w) i j = c • matWsosSlice w i j := by
  ext u; rw [matWsosSlice_apply, show pointSymmVec (c • w) u = c • pointSymmVec w u by ext; rfl,
    ← matSymmCLM_apply, map_smul, matSymmCLM_apply, Matrix.smul_apply, PiLp.smul_apply,
    matWsosSlice_apply]

@[simp] lemma matWsosSlice_neg (w : EuclideanSpace ℝ (Fin (sdim t * d))) (i j : Fin t) :
    matWsosSlice (-w) i j = -matWsosSlice w i j := by
  simpa only [neg_one_smul] using matWsosSlice_smul (-1) w i j

/-- Continuous linear map extracting the `(i, j)` symmetric-matrix slice `matWsosSlice · i j`. -/
noncomputable def matWsosSliceCLM (i j : Fin t) :
    EuclideanSpace ℝ (Fin (sdim t * d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ matWsosSlice w i j
      map_add' := fun w₁ w₂ ↦ matWsosSlice_add w₁ w₂ i j
      map_smul' := fun c w ↦ matWsosSlice_smul c w i j }

@[simp, grind =] lemma matWsosSliceCLM_apply (i j : Fin t)
    (w : EuclideanSpace ℝ (Fin (sdim t * d))) : matWsosSliceCLM i j w = matWsosSlice w i j := rfl

/-- Diagonal slice formula: `matWsosSlice w i i` extracts the unscaled contiguous block of length
`d` at index `upperTriFinEquiv t ⟨(i, i), le_rfl⟩`. -/
theorem matWsosSlice_diag_apply (w : EuclideanSpace ℝ (Fin (sdim t * d))) (i : Fin t) (u : Fin d) :
    matWsosSlice w i i u = w ⟨(upperTriFinEquiv t ⟨(i, i), le_rfl⟩).1 * d + u.1,
      sliceIdx_lt (upperTriFinEquiv t ⟨(i, i), le_rfl⟩) u⟩ := by
  rw [matWsosSlice_apply, matSymm_def, Matrix.svecInv_apply_diag]; rfl

/-- Strictly upper-triangular slice formula (`i < j`): `matWsosSlice w i j` extracts the contiguous
block of length `d` at `upperTriFinEquiv t ⟨(i, j), hij.le⟩` scaled by `1 / √2`. -/
theorem matWsosSlice_apply_of_lt (w : EuclideanSpace ℝ (Fin (sdim t * d)))
    {i j : Fin t} (hij : i < j) (u : Fin d) :
    matWsosSlice w i j u = w ⟨(upperTriFinEquiv t ⟨(i, j), hij.le⟩).1 * d + u.1,
      sliceIdx_lt (upperTriFinEquiv t ⟨(i, j), hij.le⟩) u⟩ / √2 := by
  rw [matWsosSlice_apply, matSymm_def, Matrix.svecInv_apply_of_lt _ hij]; rfl

/-- Strictly lower-triangular slice formula (`j < i`): `matWsosSlice w i j` extracts the contiguous
block of length `d` at `upperTriFinEquiv t ⟨(j, i), hji.le⟩` scaled by `1 / √2`. -/
theorem matWsosSlice_apply_of_gt (w : EuclideanSpace ℝ (Fin (sdim t * d)))
    {i j : Fin t} (hji : j < i) (u : Fin d) :
    matWsosSlice w i j u = w ⟨(upperTriFinEquiv t ⟨(j, i), hji.le⟩).1 * d + u.1,
      sliceIdx_lt (upperTriFinEquiv t ⟨(j, i), hji.le⟩) u⟩ / √2 := by
  rw [matWsosSlice_apply, matSymm_def, Matrix.svecInv_apply_of_gt _ hji]; rfl

/-- Assembles a `d`-tuple of `t × t` matrices `S : Fin d → Matrix (Fin t) (Fin t) ℝ` into
`EuclideanSpace ℝ (Fin (sdim t * d))` via contiguous `vecSymm` slices. -/
noncomputable def ofPointSymmMat (S : Fin d → Matrix (Fin t) (Fin t) ℝ) :
    EuclideanSpace ℝ (Fin (sdim t * d)) :=
  WithLp.toLp 2 fun k ↦ vecSymm (S ((sliceIdxEquiv t d).symm k).2) ((sliceIdxEquiv t d).symm k).1

@[simp] lemma ofPointSymmMat_apply_sliceIdxEquiv (S : Fin d → Matrix (Fin t) (Fin t) ℝ)
    (α : Fin (sdim t)) (u : Fin d) :
    ofPointSymmMat S (sliceIdxEquiv t d (α, u)) = vecSymm (S u) α := by
  change vecSymm (S ((sliceIdxEquiv t d).symm (sliceIdxEquiv t d (α, u))).2)
    ((sliceIdxEquiv t d).symm (sliceIdxEquiv t d (α, u))).1 = vecSymm (S u) α
  rw [Equiv.symm_apply_apply]

@[simp] theorem pointSymmVec_ofPointSymmMat (S : Fin d → Matrix (Fin t) (Fin t) ℝ) (u : Fin d) :
    pointSymmVec (ofPointSymmMat S) u = vecSymm (S u) := by
  ext α; rw [pointSymmVec_apply, ← sliceIdxEquiv_apply α u, ofPointSymmMat_apply_sliceIdxEquiv]

@[simp] lemma ofPointSymmMat_zero : ofPointSymmMat (0 : Fin d → Matrix (Fin t) (Fin t) ℝ) = 0 := by
  ext k; obtain ⟨⟨α, u⟩, rfl⟩ := (sliceIdxEquiv t d).surjective k
  rw [ofPointSymmMat_apply_sliceIdxEquiv]; change vecSymm (0 : Matrix (Fin t) (Fin t) ℝ) α = 0
  rw [show vecSymm (0 : Matrix (Fin t) (Fin t) ℝ) = 0 from (vecSymmCLM t).map_zero]; rfl
lemma ofPointSymmMat_add (S₁ S₂ : Fin d → Matrix (Fin t) (Fin t) ℝ) :
    ofPointSymmMat (S₁ + S₂) = ofPointSymmMat S₁ + ofPointSymmMat S₂ := by
  ext k; obtain ⟨⟨α, u⟩, rfl⟩ := (sliceIdxEquiv t d).surjective k
  rw [PiLp.add_apply, ofPointSymmMat_apply_sliceIdxEquiv, ofPointSymmMat_apply_sliceIdxEquiv,
    ofPointSymmMat_apply_sliceIdxEquiv, Pi.add_apply, ← vecSymmCLM_apply, map_add,
    vecSymmCLM_apply, vecSymmCLM_apply, PiLp.add_apply]
lemma ofPointSymmMat_smul (c : ℝ) (S : Fin d → Matrix (Fin t) (Fin t) ℝ) :
    ofPointSymmMat (c • S) = c • ofPointSymmMat S := by
  ext k; obtain ⟨⟨α, u⟩, rfl⟩ := (sliceIdxEquiv t d).surjective k
  rw [PiLp.smul_apply, ofPointSymmMat_apply_sliceIdxEquiv, ofPointSymmMat_apply_sliceIdxEquiv,
    Pi.smul_apply, ← vecSymmCLM_apply, map_smul, vecSymmCLM_apply, PiLp.smul_apply]

theorem matWsosSlice_ofPointSymmMat {S : Fin d → Matrix (Fin t) (Fin t) ℝ}
    (hS : ∀ u : Fin d, (S u).IsSymm) (i j : Fin t) (u : Fin d) :
    matWsosSlice (ofPointSymmMat S) i j u = S u i j := by
  rw [matWsosSlice_apply, pointSymmVec_ofPointSymmMat, matSymm_vecSymm (hS u)]

@[simp] theorem ofPointSymmMat_matSymm_pointSymmVec (w : EuclideanSpace ℝ (Fin (sdim t * d))) :
    ofPointSymmMat (fun u : Fin d ↦ matSymm (pointSymmVec w u)) = w := by
  ext k; obtain ⟨⟨α, u⟩, rfl⟩ := (sliceIdxEquiv t d).surjective k
  rw [ofPointSymmMat_apply_sliceIdxEquiv, vecSymm_matSymm, pointSymmVec_apply, sliceIdxEquiv_apply]

/-- Exact Frobenius/Euclidean inner-product identity across symmetric-matrix slices:
`inner ℝ w z = ∑ i, ∑ j, inner ℝ (matWsosSlice w i j) (matWsosSlice z i j)`. -/
theorem inner_eq_sum_inner_matWsosSlice (w z : EuclideanSpace ℝ (Fin (sdim t * d))) :
    inner ℝ w z = ∑ i : Fin t, ∑ j : Fin t, inner ℝ (matWsosSlice w i j) (matWsosSlice z i j) := by
  have hsplit : inner ℝ w z = ∑ u : Fin d, inner ℝ (pointSymmVec w u) (pointSymmVec z u) := by
    rw [PiLp.inner_apply, ← (sliceIdxEquiv t d).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [sliceIdxEquiv_apply, pointSymmVec_apply, pointSymmVec_apply]
  have hpt : ∀ u : Fin d, inner ℝ (pointSymmVec w u) (pointSymmVec z u) =
      ∑ i : Fin t, ∑ j : Fin t, inner ℝ (matWsosSlice w i j u) (matWsosSlice z i j u) := fun u ↦ by
    rw [← inner_matSymm_eq_trace, Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, matWsosSlice_apply, matWsosSlice_apply,
        (isSymm_matSymm (pointSymmVec z u)).apply i j, mul_comm]
  rw [hsplit]; simp_rw [hpt]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (PiLp.inner_apply _ _).symm

/-- Extracts the `(i, j)`-th `m × m` block of `Θ : Matrix (Fin (t * m)) (Fin (t * m)) ℝ`. -/
def matBlock (Θ : Matrix (Fin (t * m)) (Fin (t * m)) ℝ) (i j : Fin t) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun a b ↦ Θ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b))

@[simp, grind =] lemma matBlock_apply (Θ : Matrix (Fin (t * m)) (Fin (t * m)) ℝ)
    (i j : Fin t) (a b : Fin m) :
    matBlock Θ i j a b = Θ (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) := rfl

@[simp] lemma matBlock_zero (i j : Fin t) :
    matBlock (0 : Matrix (Fin (t * m)) (Fin (t * m)) ℝ) i j = 0 := by ext; rfl
lemma matBlock_add (Θ₁ Θ₂ : Matrix (Fin (t * m)) (Fin (t * m)) ℝ) (i j : Fin t) :
    matBlock (Θ₁ + Θ₂) i j = matBlock Θ₁ i j + matBlock Θ₂ i j := by ext; rfl
lemma matBlock_smul (c : ℝ) (Θ : Matrix (Fin (t * m)) (Fin (t * m)) ℝ) (i j : Fin t) :
    matBlock (c • Θ) i j = c • matBlock Θ i j := by ext; rfl

/-- Assembles a `t × t` array of `m × m` blocks into `Matrix (Fin (t * m)) (Fin (t * m)) ℝ`. -/
def ofMatBlocks (B : Fin t → Fin t → Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (t * m)) (Fin (t * m)) ℝ :=
  Matrix.of fun p q ↦ B (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1
    (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2

@[simp, grind =] lemma ofMatBlocks_apply_finProdFinEquiv
    (B : Fin t → Fin t → Matrix (Fin m) (Fin m) ℝ) (i j : Fin t) (a b : Fin m) :
    ofMatBlocks B (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) = B i j a b := by
  change B (finProdFinEquiv.symm (finProdFinEquiv (i, a))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j, b))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, a))).2
    (finProdFinEquiv.symm (finProdFinEquiv (j, b))).2 = B i j a b
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp] theorem matBlock_ofMatBlocks (B : Fin t → Fin t → Matrix (Fin m) (Fin m) ℝ)
    (i j : Fin t) : matBlock (ofMatBlocks B) i j = B i j :=
  Matrix.ext fun a b ↦ ofMatBlocks_apply_finProdFinEquiv B i j a b

@[simp] theorem ofMatBlocks_matBlock (Θ : Matrix (Fin (t * m)) (Fin (t * m)) ℝ) :
    ofMatBlocks (matBlock Θ) = Θ := by
  ext p q; obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  exact ofMatBlocks_apply_finProdFinEquiv (matBlock Θ) i j a b

theorem transpose_matBlock_of_isSymm {Θ : Matrix (Fin (t * m)) (Fin (t * m)) ℝ}
    (hΘ : Θ.IsSymm) (i j : Fin t) : (matBlock Θ i j)ᵀ = matBlock Θ j i :=
  Matrix.ext fun a b ↦ hΘ.apply (finProdFinEquiv (j, a)) (finProdFinEquiv (i, b))

theorem isSymm_ofMatBlocks {B : Fin t → Fin t → Matrix (Fin m) (Fin m) ℝ}
    (hB : ∀ i j : Fin t, (B i j)ᵀ = B j i) : (ofMatBlocks B).IsSymm := by
  ext p q; obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [Matrix.transpose_apply, ofMatBlocks_apply_finProdFinEquiv]
  exact congrFun (congrFun (hB j i) a) b

/-- Canonical linear isometry equivalence `ℝ^(sdim 1 * d) ≃ₗᵢ[ℝ] ℝ^d` realizing the `t = 1`
reduction of matrix WSOS cones to scalar WSOS cones. -/
def oneMulEquiv (d : ℕ) : EuclideanSpace ℝ (Fin (sdim 1 * d)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun w := WithLp.toLp 2 fun u : Fin d ↦ w ⟨u.1, by simp [sdim_one]⟩
  invFun v := WithLp.toLp 2 fun k ↦ v ⟨k.1, by simpa only [sdim_one, Nat.one_mul] using k.2⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  norm_map' w := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(WithLp.toLp 2 fun u : Fin d ↦ w ⟨u.1, _⟩ : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖w‖ ^ 2
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← (finCongr (by simp [sdim_one]) : Fin d ≃ Fin (sdim 1 * d)).sum_comp]; rfl

@[grind =] lemma oneMulEquiv_apply (w : EuclideanSpace ℝ (Fin (sdim 1 * d))) (u : Fin d) :
    oneMulEquiv d w u = w ⟨u.1, by simp [sdim_one]⟩ := rfl

@[grind =] lemma oneMulEquiv_symm_apply (v : EuclideanSpace ℝ (Fin d))
    (k : Fin (sdim 1 * d)) :
    (oneMulEquiv d).symm v k = v ⟨k.1, by simpa only [sdim_one, Nat.one_mul] using k.2⟩ := rfl

theorem matWsosSlice_one (w : EuclideanSpace ℝ (Fin (sdim 1 * d))) (i j : Fin 1) :
    matWsosSlice w i j = oneMulEquiv d w := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; ext u
  rw [matWsosSlice_diag_apply, oneMulEquiv_apply]
  exact congrArg (fun k : Fin (sdim 1 * d) ↦ w k) (Fin.ext (by simp))

end SlicesAndBlocks

/-! ### 4. Scalar and matrix interpolant-basis weighted SOS cones and Hilbert duality -/

section WSOSCones
variable {r d : ℕ} {s : Fin r → ℕ}

/-- Carrier set of the interpolant-basis polynomial weighted sum-of-squares scalar cone
$\{w \in \mathbb{R}^d : \exists \Theta_l \succeq 0,\; w = \sum_l \mathrm{diag}(P_l \Theta_l
P_l^\top)\}$. -/
def wsosConeSet (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {w | ∃ Θ : ∀ l : Fin r, Matrix (Fin (s l)) (Fin (s l)) ℝ,
    (∀ l, (Θ l).PosSemidef) ∧ ∀ u : Fin d, w u = ∑ l : Fin r, (P l * Θ l * (P l)ᵀ) u u}

lemma wsosConeSet_def (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    wsosConeSet P = {w | ∃ Θ : ∀ l : Fin r, Matrix (Fin (s l)) (Fin (s l)) ℝ,
      (∀ l, (Θ l).PosSemidef) ∧ ∀ u : Fin d, w u = ∑ l : Fin r, (P l * Θ l * (P l)ᵀ) u u} := rfl

@[simp, grind =] lemma mem_wsosConeSet_iff {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ wsosConeSet P ↔ ∃ Θ : ∀ l : Fin r, Matrix (Fin (s l)) (Fin (s l)) ℝ,
      (∀ l, (Θ l).PosSemidef) ∧ ∀ u : Fin d, w u = ∑ l : Fin r, (P l * Θ l * (P l)ᵀ) u u := .rfl

/-- Carrier set of the interpolant-basis polynomial weighted sum-of-squares matrix cone
$\mathcal{K}_{\mathrm{matSOS}(P)} \subset \mathbb{R}^{\mathrm{sd}(t) d}$. -/
def matWsosConeSet (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    Set (EuclideanSpace ℝ (Fin (sdim t * d))) :=
  {w | ∃ Θ : ∀ l : Fin r, Matrix (Fin (t * s l)) (Fin (t * s l)) ℝ,
    (∀ l, (Θ l).PosSemidef) ∧ ∀ i j : Fin t, j ≤ i → ∀ u : Fin d,
      matWsosSlice w i j u = ∑ l : Fin r, (P l * matBlock (Θ l) i j * (P l)ᵀ) u u}

lemma matWsosConeSet_def (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    matWsosConeSet t P = {w | ∃ Θ : ∀ l : Fin r, Matrix (Fin (t * s l)) (Fin (t * s l)) ℝ,
      (∀ l, (Θ l).PosSemidef) ∧ ∀ i j : Fin t, j ≤ i → ∀ u : Fin d,
        matWsosSlice w i j u = ∑ l : Fin r, (P l * matBlock (Θ l) i j * (P l)ᵀ) u u} := rfl

@[simp, grind =] lemma mem_matWsosConeSet_iff {t : ℕ}
    {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ} {w : EuclideanSpace ℝ (Fin (sdim t * d))} :
    w ∈ matWsosConeSet t P ↔ ∃ Θ : ∀ l : Fin r, Matrix (Fin (t * s l)) (Fin (t * s l)) ℝ,
      (∀ l, (Θ l).PosSemidef) ∧ ∀ i j : Fin t, j ≤ i → ∀ u : Fin d,
        matWsosSlice w i j u = ∑ l : Fin r, (P l * matBlock (Θ l) i j * (P l)ᵀ) u u := .rfl

private lemma sandwich_matBlock_symm {m t : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    {Θ : Matrix (Fin (t * m)) (Fin (t * m)) ℝ} (hΘ : Θ.IsSymm) (i j : Fin t) (u : Fin d) :
    (A * matBlock Θ j i * Aᵀ) u u = (A * matBlock Θ i j * Aᵀ) u u := by
  rw [← transpose_matBlock_of_isSymm hΘ i j]
  have htr : A * (matBlock Θ i j)ᵀ * Aᵀ = (A * matBlock Θ i j * Aᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  rw [htr, Matrix.transpose_apply]

/-- Equivalence between the lower-triangular (`j ≤ i`) slice condition and the full (`∀ i j`)
slice condition for `matWsosConeSet t P`. -/
theorem mem_matWsosConeSet_iff_forall {t : ℕ} {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {w : EuclideanSpace ℝ (Fin (sdim t * d))} :
    w ∈ matWsosConeSet t P ↔ ∃ Θ : ∀ l : Fin r, Matrix (Fin (t * s l)) (Fin (t * s l)) ℝ,
      (∀ l, (Θ l).PosSemidef) ∧ ∀ i j : Fin t, ∀ u : Fin d,
        matWsosSlice w i j u = ∑ l : Fin r, (P l * matBlock (Θ l) i j * (P l)ᵀ) u u := by
  rw [mem_matWsosConeSet_iff]; refine ⟨fun ⟨Θ, hΘ, hle⟩ ↦ ⟨Θ, hΘ, fun i j u ↦ ?_⟩,
    fun ⟨Θ, hΘ, hall⟩ ↦ ⟨Θ, hΘ, fun i j _ u ↦ hall i j u⟩⟩
  rcases le_total j i with hij | hji
  · exact hle i j hij u
  · rw [show matWsosSlice w i j u = matWsosSlice w j i u from
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v u) (matWsosSlice_symm w i j), hle j i hji u]
    exact Finset.sum_congr rfl fun l _ ↦
      sandwich_matBlock_symm (P l) (Matrix.isHermitian_iff_isSymm.mp (hΘ l).isHermitian) i j u

private lemma mem_matWsosConeSet_one_iff {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {w : EuclideanSpace ℝ (Fin (sdim 1 * d))} :
    w ∈ matWsosConeSet 1 P ↔ oneMulEquiv d w ∈ wsosConeSet P := by
  rw [mem_matWsosConeSet_iff_forall, mem_wsosConeSet_iff]
  let e : ∀ l : Fin r, Fin (1 * s l) ≃ Fin (s l) := fun l ↦ finCongr (Nat.one_mul (s l))
  have he_fp : ∀ (l : Fin r) (a : Fin (s l)), e l (finProdFinEquiv (0, a)) = a := fun l a ↦ by
    ext; change a.1 + s l * 0 = a.1; simp
  refine ⟨fun ⟨Θ, hΘ, hall⟩ ↦ ⟨fun l ↦ matBlock (Θ l) 0 0, fun l ↦ ?_, fun u ↦ ?_⟩,
    fun ⟨Θ, hΘ, hdiag⟩ ↦ ⟨fun l ↦ (Θ l).submatrix (e l) (e l), fun l ↦ (hΘ l).submatrix (e l),
      fun i j u ↦ ?_⟩⟩
  · dsimp only; exact (hΘ l).submatrix _
  · have h0 := hall 0 0 u; rwa [matWsosSlice_one] at h0
  · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, matWsosSlice_one, hdiag u]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [show matBlock ((Θ l).submatrix (e l) (e l)) 0 0 = Θ l from Matrix.ext fun a b ↦ by
        change Θ l (e l (finProdFinEquiv (0, a))) (e l (finProdFinEquiv (0, b))) = Θ l a b
        rw [he_fp, he_fp]]

private def diagBlockLift (t : ℕ) {m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    Matrix (Fin (t * d)) (Fin (t * m)) ℝ :=
  Matrix.of fun p q ↦ if (finProdFinEquiv.symm p).1 = (finProdFinEquiv.symm q).1 then
    A (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2 else 0

@[simp] private lemma diagBlockLift_apply (t : ℕ) {m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (i j : Fin t) (u : Fin d) (a : Fin m) :
    diagBlockLift t A (finProdFinEquiv (i, u)) (finProdFinEquiv (j, a)) =
      if i = j then A u a else 0 := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv (i, u))).1 =
    (finProdFinEquiv.symm (finProdFinEquiv (j, a))).1 then _ else 0) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private lemma diagBlockLift_sandwich_apply (t : ℕ) {m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (Θ : Matrix (Fin (t * m)) (Fin (t * m)) ℝ) (i j : Fin t) (u v : Fin d) :
    (diagBlockLift t A * Θ * (diagBlockLift t A)ᵀ)
        (finProdFinEquiv (i, u)) (finProdFinEquiv (j, v)) =
      (A * matBlock Θ i j * Aᵀ) u v := by
  have hl : ∀ (j' : Fin t) (b : Fin m),
      (diagBlockLift t A * Θ) (finProdFinEquiv (i, u)) (finProdFinEquiv (j', b)) =
        ∑ a : Fin m, A u a * Θ (finProdFinEquiv (i, a)) (finProdFinEquiv (j', b)) := fun j' b ↦ by
    rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun a _ ↦ by simp
    · intro i' _ hi'; exact Finset.sum_eq_zero fun a _ ↦ by simp [hi'.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp_rw [hl j]; rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.mul_apply, Matrix.transpose_apply]; simp
  · intro j' _ hj'
    exact Finset.sum_eq_zero fun b _ ↦ by rw [Matrix.transpose_apply]; simp [hj'.symm]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- Unconditional closedness of `matWsosConeSet t P` for arbitrary `t` and basis matrices `P`. -/
theorem isClosed_matWsosConeSet (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    IsClosed (matWsosConeSet t P) := by
  rw [← isSeqClosed_iff_isClosed]; intro seq w hmem hseq
  choose Θ hΘ hall using fun k ↦ mem_matWsosConeSet_iff_forall.mp (hmem k)
  let A : ∀ l : Fin r, Matrix (Fin (t * d)) (Fin (t * s l)) ℝ := fun l ↦ diagBlockLift t (P l)
  have hb_lim : Filter.Tendsto
      (fun k ↦ ∑ i : Fin t, ∑ u : Fin d, matWsosSlice (seq k) i i u) Filter.atTop
      (nhds (∑ i : Fin t, ∑ u : Fin d, matWsosSlice w i i u)) :=
    tendsto_sum_real Finset.univ fun i _ ↦ tendsto_sum_real Finset.univ fun u _ ↦
      (((PiLp.continuous_apply 2 _ u).comp
        (matWsosSliceCLM i i).continuous).continuousAt.tendsto.comp hseq)
  have hb : ∀ k l, (A l * Θ k l * (A l)ᵀ).trace ≤
      ∑ i : Fin t, ∑ u : Fin d, matWsosSlice (seq k) i i u := fun k l ↦ by
    rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
    rw [Matrix.diag_apply, diagBlockLift_sandwich_apply t (P l) (Θ k l) i i u u, hall k i i u]
    exact Finset.single_le_sum (f := fun l' ↦ (P l' * matBlock (Θ k l') i i * (P l')ᵀ) u u)
      (fun l' _ ↦ by
        rw [← diagBlockLift_sandwich_apply t (P l') (Θ k l') i i u u]
        exact diag_nonneg_of_posSemidef (posSemidef_sandwich (A l') (hΘ k l')) _)
      (Finset.mem_univ l)
  obtain ⟨Θ₀, ψ, hψ, hΘ₀, hentry⟩ := exists_subseq_tendsto_sandwich A hΘ hb_lim hb
  refine mem_matWsosConeSet_iff_forall.mpr ⟨Θ₀, hΘ₀, fun i j u ↦ tendsto_nhds_unique
    ((((PiLp.continuous_apply 2 _ u).comp
      (matWsosSliceCLM i j).continuous).continuousAt.tendsto.comp hseq).comp hψ) ?_⟩
  rw [Finset.sum_congr rfl fun l _ ↦ (diagBlockLift_sandwich_apply t (P l) (Θ₀ l) i j u u).symm]
  exact (tendsto_sum_real Finset.univ fun l _ ↦
    hentry l (finProdFinEquiv (i, u)) (finProdFinEquiv (j, u))).congr fun k ↦ by
    change _ = matWsosSlice (seq (ψ k)) i j u; rw [hall (ψ k) i j u]
    exact Finset.sum_congr rfl fun l _ ↦ diagBlockLift_sandwich_apply t (P l) (Θ (ψ k) l) i j u u

/-- Unconditional closedness of `wsosConeSet P` for arbitrary basis matrices `P`. -/
theorem isClosed_wsosConeSet (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    IsClosed (wsosConeSet P) := by
  rw [show wsosConeSet P = (oneMulEquiv d).symm ⁻¹' matWsosConeSet 1 P from Set.ext fun v ↦ by
    rw [Set.mem_preimage, mem_matWsosConeSet_one_iff, LinearIsometryEquiv.apply_symm_apply]]
  exact (isClosed_matWsosConeSet 1 P).preimage (oneMulEquiv d).symm.continuous

/-- Scalar interpolant-basis polynomial weighted sum-of-squares proper cone
$\mathcal{K}_{\mathrm{SOS}(P)} \subset \mathbb{R}^d$. -/
noncomputable def wsosCone (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := wsosConeSet P
  add_mem' {w₁ w₂} := fun ⟨Θ₁, hΘ₁, hd₁⟩ ⟨Θ₂, hΘ₂, hd₂⟩ ↦
    ⟨fun l ↦ Θ₁ l + Θ₂ l, fun l ↦ (hΘ₁ l).add (hΘ₂ l), fun u ↦ by
      rw [PiLp.add_apply, hd₁ u, hd₂ u, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]⟩
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ Matrix.PosSemidef.zero, fun _ ↦ by simp⟩
  smul_mem' c {w} := fun ⟨Θ, hΘ, hd⟩ ↦
    ⟨fun l ↦ (c : ℝ) • Θ l, fun l ↦ (hΘ l).smul c.2, fun u ↦ by
      change ((c : ℝ) • w) u = _; rw [PiLp.smul_apply, smul_eq_mul, hd u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]⟩
  isClosed' := isClosed_wsosConeSet P

lemma wsosCone_def (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    (wsosCone P : Set (EuclideanSpace ℝ (Fin d))) = wsosConeSet P := rfl

@[simp, grind =] lemma mem_wsosCone_iff {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {w : EuclideanSpace ℝ (Fin d)} :
    w ∈ wsosCone P ↔ ∃ Θ : ∀ l : Fin r, Matrix (Fin (s l)) (Fin (s l)) ℝ,
      (∀ l, (Θ l).PosSemidef) ∧ ∀ u : Fin d, w u = ∑ l : Fin r, (P l * Θ l * (P l)ᵀ) u u := .rfl

/-- Matrix interpolant-basis polynomial weighted sum-of-squares proper cone
$\mathcal{K}_{\mathrm{matSOS}(P)} \subset \mathbb{R}^{\mathrm{sd}(t) d}$. -/
noncomputable def matWsosCone (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (sdim t * d))) where
  carrier := matWsosConeSet t P
  add_mem' {w₁ w₂} := fun ⟨Θ₁, hΘ₁, hd₁⟩ ⟨Θ₂, hΘ₂, hd₂⟩ ↦
    ⟨fun l ↦ Θ₁ l + Θ₂ l, fun l ↦ (hΘ₁ l).add (hΘ₂ l), fun i j hij u ↦ by
      rw [matWsosSlice_add, PiLp.add_apply, hd₁ i j hij u, hd₂ i j hij u, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [matBlock_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]⟩
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ Matrix.PosSemidef.zero, fun _ _ _ _ ↦ by simp⟩
  smul_mem' c {w} := fun ⟨Θ, hΘ, hd⟩ ↦
    ⟨fun l ↦ (c : ℝ) • Θ l, fun l ↦ (hΘ l).smul c.2, fun i j hij u ↦ by
      change matWsosSlice ((c : ℝ) • w) i j u = _
      rw [matWsosSlice_smul, PiLp.smul_apply, smul_eq_mul, hd i j hij u, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [matBlock_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]⟩
  isClosed' := isClosed_matWsosConeSet t P

lemma matWsosCone_def (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    (matWsosCone t P : Set (EuclideanSpace ℝ (Fin (sdim t * d)))) = matWsosConeSet t P := rfl

@[simp, grind =] lemma mem_matWsosCone_iff {t : ℕ} {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {w : EuclideanSpace ℝ (Fin (sdim t * d))} :
    w ∈ matWsosCone t P ↔ ∃ Θ : ∀ l : Fin r, Matrix (Fin (t * s l)) (Fin (t * s l)) ℝ,
      (∀ l, (Θ l).PosSemidef) ∧ ∀ i j : Fin t, j ≤ i → ∀ u : Fin d,
        matWsosSlice w i j u = ∑ l : Fin r, (P l * matBlock (Θ l) i j * (P l)ᵀ) u u := .rfl

theorem mem_matWsosCone_iff_forall {t : ℕ} {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {w : EuclideanSpace ℝ (Fin (sdim t * d))} :
    w ∈ matWsosCone t P ↔ ∃ Θ : ∀ l : Fin r, Matrix (Fin (t * s l)) (Fin (t * s l)) ℝ,
      (∀ l, (Θ l).PosSemidef) ∧ ∀ i j : Fin t, ∀ u : Fin d,
        matWsosSlice w i j u = ∑ l : Fin r, (P l * matBlock (Θ l) i j * (P l)ᵀ) u u :=
  mem_matWsosConeSet_iff_forall

/-- For `t = 1`, `matWsosCone 1 P` reduces exactly to `wsosCone P` under `oneMulEquiv d`. -/
theorem mem_matWsosCone_one_iff {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {w : EuclideanSpace ℝ (Fin (sdim 1 * d))} :
    w ∈ matWsosCone 1 P ↔ oneMulEquiv d w ∈ wsosCone P := mem_matWsosConeSet_one_iff

/-- Continuous linear map packing `(vecSymm ((P l)ᵀ * Diag(z) * P l))_l` into
`ℝ^(∑ l, sdim (s l))`. -/
noncomputable def wsosDualMap (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (s l))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ piPsdEquiv s
        (WithLp.toLp 2 fun l ↦ vecSymm ((P l)ᵀ * Matrix.diagonal z.ofLp * P l))
      map_add' := fun x y ↦ by
        rw [← map_add]; refine congrArg (piPsdEquiv s) ?_; ext l i
        change vecSymm ((P l)ᵀ * Matrix.diagonal (x + y).ofLp * P l) i =
          (vecSymm ((P l)ᵀ * Matrix.diagonal x.ofLp * P l) +
            vecSymm ((P l)ᵀ * Matrix.diagonal y.ofLp * P l)) i
        rw [WithLp.ofLp_add, diagonal_add_pi, Matrix.mul_add, Matrix.add_mul,
          ← vecSymmCLM_apply, map_add, vecSymmCLM_apply, vecSymmCLM_apply]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← map_smul]; refine congrArg (piPsdEquiv s) ?_; ext l i
        change vecSymm ((P l)ᵀ * Matrix.diagonal (c • x).ofLp * P l) i =
          (c • vecSymm ((P l)ᵀ * Matrix.diagonal x.ofLp * P l)) i
        rw [WithLp.ofLp_smul, diagonal_smul_pi, Matrix.mul_smul, Matrix.smul_mul,
          ← vecSymmCLM_apply, map_smul, vecSymmCLM_apply] }

@[simp] lemma piPsdEquiv_symm_wsosDualMap (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ)
    (z : EuclideanSpace ℝ (Fin d)) (l : Fin r) :
    (piPsdEquiv s).symm (wsosDualMap P z) l = vecSymm ((P l)ᵀ * Matrix.diagonal z.ofLp * P l) := by
  change (piPsdEquiv s).symm (piPsdEquiv s _) l = _; rw [LinearIsometryEquiv.symm_apply_apply]

private lemma wsosDualMap_mem_iff {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {z : EuclideanSpace ℝ (Fin d)} :
    wsosDualMap P z ∈ psdProdVecCone s ↔
      ∀ l : Fin r, ((P l)ᵀ * Matrix.diagonal z.ofLp * P l).PosSemidef := by
  rw [mem_psdProdVecCone_iff]
  exact forall_congr' fun l ↦ by
    rw [piPsdEquiv_symm_wsosDualMap,
      matSymm_vecSymm (isSymm_transpose_mul_diagonal_mul z.ofLp (P l))]

/-- Dual scalar interpolant-basis polynomial weighted sum-of-squares proper cone
$\mathcal{K}_{\mathrm{SOS}(P)}^\ast = \{z \in \mathbb{R}^d : P_l^\top \mathrm{Diag}(z) P_l \succeq
0,\; \forall l\}$. -/
noncomputable def wsosDualCone (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {z | ∀ l : Fin r, ((P l)ᵀ * Matrix.diagonal z.ofLp * P l).PosSemidef}
  add_mem' {z₁ z₂} hz₁ hz₂ l := by
    change ((P l)ᵀ * Matrix.diagonal (z₁ + z₂).ofLp * P l).PosSemidef
    rw [WithLp.ofLp_add, diagonal_add_pi, Matrix.mul_add, Matrix.add_mul]; exact (hz₁ l).add (hz₂ l)
  zero_mem' _ := by simp [Matrix.PosSemidef.zero]
  smul_mem' c {z} hz l := by
    change ((P l)ᵀ * Matrix.diagonal ((c : ℝ) • z).ofLp * P l).PosSemidef
    rw [WithLp.ofLp_smul, diagonal_smul_pi, Matrix.mul_smul, Matrix.smul_mul]; exact (hz l).smul c.2
  isClosed' := by
    convert (psdProdVecCone s).isClosed.preimage (wsosDualMap P).continuous using 1
    ext z; exact wsosDualMap_mem_iff.symm

lemma wsosDualCone_def (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    (wsosDualCone P : Set (EuclideanSpace ℝ (Fin d))) =
      {z | ∀ l : Fin r, ((P l)ᵀ * Matrix.diagonal z.ofLp * P l).PosSemidef} := rfl

@[simp, grind =] lemma mem_wsosDualCone_iff {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {z : EuclideanSpace ℝ (Fin d)} :
    z ∈ wsosDualCone P ↔ ∀ l : Fin r, ((P l)ᵀ * Matrix.diagonal z.ofLp * P l).PosSemidef := .rfl

lemma wsosDualMap_mem_psdProdVecCone_iff {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {z : EuclideanSpace ℝ (Fin d)} :
    wsosDualMap P z ∈ psdProdVecCone s ↔ z ∈ wsosDualCone P := wsosDualMap_mem_iff

/-- Assembles the `t × t` block matrix `[Aᵀ Diag(W_{i,j,:}) A]_{i,j}` for dual matrix WSOS. -/
noncomputable def matWsosDualBlock (t : ℕ) {m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin (sdim t * d))) : Matrix (Fin (t * m)) (Fin (t * m)) ℝ :=
  ofMatBlocks fun i j : Fin t ↦ Aᵀ * Matrix.diagonal (matWsosSlice z i j).ofLp * A

lemma isSymm_matWsosDualBlock (t : ℕ) {m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (z : EuclideanSpace ℝ (Fin (sdim t * d))) : (matWsosDualBlock t A z).IsSymm :=
  isSymm_ofMatBlocks fun i j ↦ by
    rw [(isSymm_transpose_mul_diagonal_mul (matWsosSlice z i j).ofLp A).eq,
      matWsosSlice_symm z i j]

lemma matWsosDualBlock_add (t : ℕ) {m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (x y : EuclideanSpace ℝ (Fin (sdim t * d))) :
    matWsosDualBlock t A (x + y) = matWsosDualBlock t A x + matWsosDualBlock t A y := by
  ext p q; obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [matWsosDualBlock, ofMatBlocks_apply_finProdFinEquiv, Matrix.add_apply,
    matWsosSlice_add, WithLp.ofLp_add, diagonal_add_pi, Matrix.mul_add, Matrix.add_mul]

lemma matWsosDualBlock_smul (t : ℕ) {m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin (sdim t * d))) :
    matWsosDualBlock t A (c • x) = c • matWsosDualBlock t A x := by
  ext p q; obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  simp only [matWsosDualBlock, ofMatBlocks_apply_finProdFinEquiv, Matrix.smul_apply,
    matWsosSlice_smul, WithLp.ofLp_smul, diagonal_smul_pi, Matrix.mul_smul, Matrix.smul_mul]

@[simp] lemma matWsosDualBlock_zero (t : ℕ) {m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ) :
    matWsosDualBlock t A 0 = 0 := by simpa only [zero_smul] using matWsosDualBlock_smul t A 0 0

/-- Continuous linear map packing `(vecSymm (matWsosDualBlock t (P l) z))_l` into
`ℝ^(∑ l, sdim (t * s l))`. -/
noncomputable def matWsosDualMap (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    EuclideanSpace ℝ (Fin (sdim t * d)) →L[ℝ]
      EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (t * s l))) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ piPsdEquiv (fun l ↦ t * s l)
        (WithLp.toLp 2 fun l ↦ vecSymm (matWsosDualBlock t (P l) z))
      map_add' := fun x y ↦ by
        rw [← map_add]; refine congrArg (piPsdEquiv _) ?_; ext l i
        change vecSymm (matWsosDualBlock t (P l) (x + y)) i =
          (vecSymm (matWsosDualBlock t (P l) x) + vecSymm (matWsosDualBlock t (P l) y)) i
        rw [matWsosDualBlock_add, ← vecSymmCLM_apply, map_add, vecSymmCLM_apply, vecSymmCLM_apply]
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← map_smul]; refine congrArg (piPsdEquiv _) ?_; ext l i
        change vecSymm (matWsosDualBlock t (P l) (c • x)) i =
          (c • vecSymm (matWsosDualBlock t (P l) x)) i
        rw [matWsosDualBlock_smul, ← vecSymmCLM_apply, map_smul, vecSymmCLM_apply] }

@[simp] lemma piPsdEquiv_symm_matWsosDualMap (t : ℕ)
    (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ)
    (z : EuclideanSpace ℝ (Fin (sdim t * d))) (l : Fin r) :
    (piPsdEquiv fun l' ↦ t * s l').symm (matWsosDualMap t P z) l =
      vecSymm (matWsosDualBlock t (P l) z) := by
  change (piPsdEquiv _).symm (piPsdEquiv _ _) l = _; rw [LinearIsometryEquiv.symm_apply_apply]

private lemma matWsosDualMap_mem_iff {t : ℕ} {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {z : EuclideanSpace ℝ (Fin (sdim t * d))} :
    matWsosDualMap t P z ∈ psdProdVecCone (fun l ↦ t * s l) ↔ ∀ l : Fin r,
      (ofMatBlocks fun i j : Fin t ↦
        (P l)ᵀ * Matrix.diagonal (matWsosSlice z i j).ofLp * P l).PosSemidef := by
  rw [mem_psdProdVecCone_iff]
  exact forall_congr' fun l ↦ by
    rw [piPsdEquiv_symm_matWsosDualMap, matSymm_vecSymm (isSymm_matWsosDualBlock t (P l) z)]; rfl

/-- Dual matrix interpolant-basis polynomial weighted sum-of-squares proper cone
$\mathcal{K}_{\mathrm{matSOS}(P)}^\ast = \{z \in \mathbb{R}^{\mathrm{sd}(t) d} :
[P_l^\top \mathrm{Diag}(W_{i,j,:}) P_l]_{i,j \in \llbracket t \rrbracket} \succeq 0,\; \forall
l\}$. -/
noncomputable def matWsosDualCone (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ProperCone ℝ (EuclideanSpace ℝ (Fin (sdim t * d))) where
  carrier := {z | ∀ l : Fin r,
    (ofMatBlocks fun i j : Fin t ↦
      (P l)ᵀ * Matrix.diagonal (matWsosSlice z i j).ofLp * P l).PosSemidef}
  add_mem' {z₁ z₂} hz₁ hz₂ l := by
    change (matWsosDualBlock t (P l) (z₁ + z₂)).PosSemidef
    rw [matWsosDualBlock_add]; exact (hz₁ l).add (hz₂ l)
  zero_mem' l := by
    change (matWsosDualBlock t (P l) 0).PosSemidef
    rw [matWsosDualBlock_zero]; exact Matrix.PosSemidef.zero
  smul_mem' c {z} hz l := by
    change (matWsosDualBlock t (P l) ((c : ℝ) • z)).PosSemidef
    rw [matWsosDualBlock_smul]; exact (hz l).smul c.2
  isClosed' := by
    convert (psdProdVecCone fun l ↦ t * s l).isClosed.preimage (matWsosDualMap t P).continuous
      using 1
    ext z; exact matWsosDualMap_mem_iff.symm

lemma matWsosDualCone_def (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    (matWsosDualCone t P : Set (EuclideanSpace ℝ (Fin (sdim t * d)))) =
      {z | ∀ l : Fin r, (ofMatBlocks fun i j : Fin t ↦
        (P l)ᵀ * Matrix.diagonal (matWsosSlice z i j).ofLp * P l).PosSemidef} := rfl

@[simp, grind =] lemma mem_matWsosDualCone_iff {t : ℕ}
    {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ} {z : EuclideanSpace ℝ (Fin (sdim t * d))} :
    z ∈ matWsosDualCone t P ↔ ∀ l : Fin r, (ofMatBlocks fun i j : Fin t ↦
      (P l)ᵀ * Matrix.diagonal (matWsosSlice z i j).ofLp * P l).PosSemidef := .rfl

lemma matWsosDualMap_mem_psdProdVecCone_iff {t : ℕ}
    {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ} {z : EuclideanSpace ℝ (Fin (sdim t * d))} :
    matWsosDualMap t P z ∈ psdProdVecCone (fun l ↦ t * s l) ↔ z ∈ matWsosDualCone t P :=
  matWsosDualMap_mem_iff

private lemma sum_inner_matBlock_eq_trace {t m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    (B : Matrix (Fin (t * m)) (Fin (t * m)) ℝ) (z : EuclideanSpace ℝ (Fin (sdim t * d))) :
    (∑ i : Fin t, ∑ j : Fin t, ∑ u : Fin d,
      (matWsosSlice z i j).ofLp u * (A * matBlock B i j * Aᵀ) u u) =
      (matWsosDualBlock t A z * B).trace := by
  simp_rw [fun i j ↦ trace_diagonal_mul_sandwich (matWsosSlice z i j).ofLp A (matBlock B i j)]
  rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  trans (∑ j : Fin t, ∑ i : Fin t, ∑ b : Fin m, ∑ a : Fin m,
    (Aᵀ * Matrix.diagonal (matWsosSlice z j i).ofLp * A) b a * matBlock B i j a b)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [matWsosSlice_symm z j i, Matrix.trace]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Matrix.diag_apply, Matrix.mul_apply]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      rw [matWsosDualBlock, ofMatBlocks_apply_finProdFinEquiv, matBlock_apply]

private lemma isSymm_singleTermMat {t m : ℕ} (A : Matrix (Fin d) (Fin m) ℝ)
    {B : Matrix (Fin (t * m)) (Fin (t * m)) ℝ} (hB : B.PosSemidef) (u : Fin d) :
    (Matrix.of fun i j : Fin t ↦ (A * matBlock B i j * Aᵀ) u u).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
  exact sandwich_matBlock_symm A (Matrix.isHermitian_iff_isSymm.mp hB.isHermitian) i j u

private lemma singleTerm_mem_matWsosCone (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ)
    (l₀ : Fin r) {B : Matrix (Fin (t * s l₀)) (Fin (t * s l₀)) ℝ} (hB : B.PosSemidef) :
    ofPointSymmMat (fun u : Fin d ↦ Matrix.of fun i j : Fin t ↦
      (P l₀ * matBlock B i j * (P l₀)ᵀ) u u) ∈ matWsosCone t P := by
  let Θ : ∀ l : Fin r, Matrix (Fin (t * s l)) (Fin (t * s l)) ℝ :=
    fun l ↦ if h : l = l₀ then h ▸ B else 0
  refine mem_matWsosCone_iff_forall.mpr ⟨Θ, fun l ↦ ?_, fun i j u ↦ ?_⟩
  · by_cases h : l = l₀
    · subst h; simpa [Θ] using hB
    · simp [Θ, h, Matrix.PosSemidef.zero]
  · rw [matWsosSlice_ofPointSymmMat (isSymm_singleTermMat (P l₀) hB) i j u, Matrix.of_apply,
      Finset.sum_eq_single l₀]
    · simp [Θ]
    · intro l _ hl; simp [show matBlock (Θ l) i j = 0 by ext; simp [Θ, hl]]
    · intro hl₀; exact False.elim (hl₀ (Finset.mem_univ l₀))

/-- Exact Hilbert inner dual of `matWsosCone t P` is `matWsosDualCone t P`. -/
@[simp] theorem innerDual_matWsosCone (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ProperCone.innerDual (matWsosCone t P : Set (EuclideanSpace ℝ (Fin (sdim t * d)))) =
      matWsosDualCone t P := by
  ext z; simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_matWsosDualCone_iff]
  refine ⟨fun hz l₀ ↦ ?_, fun hz w hw ↦ ?_⟩
  · change (matWsosDualBlock t (P l₀) z).PosSemidef
    rw [(isSymm_matWsosDualBlock t (P l₀) z).posSemidef_iff_forall_trace_mul_nonneg]; intro B hB
    let w₀ := ofPointSymmMat fun u ↦ Matrix.of fun i j : Fin t ↦
      (P l₀ * matBlock B i j * (P l₀)ᵀ) u u
    have h0 : 0 ≤ inner ℝ w₀ z := hz (singleTerm_mem_matWsosCone t P l₀ hB)
    rw [inner_eq_sum_inner_matWsosSlice] at h0; rw [← sum_inner_matBlock_eq_trace (P l₀) B z]
    convert h0 using 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun u _ ↦ by
      rw [RCLike.inner_apply, conj_trivial, matWsosSlice_ofPointSymmMat
        (isSymm_singleTermMat (P l₀) hB) i j u, Matrix.of_apply]
  · obtain ⟨Θ, hΘ, hall⟩ := mem_matWsosCone_iff_forall.mp hw
    change 0 ≤ inner ℝ w z; rw [inner_eq_sum_inner_matWsosSlice]
    rw [show (∑ i : Fin t, ∑ j : Fin t, inner ℝ (matWsosSlice w i j) (matWsosSlice z i j)) =
        ∑ l : Fin r, (matWsosDualBlock t (P l) z * Θ l).trace by
      trans (∑ l : Fin r, ∑ i : Fin t, ∑ j : Fin t, ∑ u : Fin d,
        (matWsosSlice z i j).ofLp u * (P l * matBlock (Θ l) i j * (P l)ᵀ) u u)
      · trans (∑ i : Fin t, ∑ l : Fin r, ∑ j : Fin t, ∑ u : Fin d,
          (matWsosSlice z i j).ofLp u * (P l * matBlock (Θ l) i j * (P l)ᵀ) u u)
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [PiLp.inner_apply, ← Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ ↦ by
            rw [RCLike.inner_apply, conj_trivial, hall i j u, Finset.mul_sum]
        · exact Finset.sum_comm
      · exact Finset.sum_congr rfl fun l _ ↦ sum_inner_matBlock_eq_trace (P l) (Θ l) z]
    exact Finset.sum_nonneg fun l _ ↦ (hz l).trace_mul_nonneg (hΘ l)

/-- Exact Hilbert inner dual of `matWsosDualCone t P` is `matWsosCone t P`. -/
@[simp] theorem innerDual_matWsosDualCone (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ProperCone.innerDual (matWsosDualCone t P : Set (EuclideanSpace ℝ (Fin (sdim t * d)))) =
      matWsosCone t P := by rw [← innerDual_matWsosCone, ProperCone.innerDual_innerDual]

/-- For `t = 1`, `matWsosDualCone 1 P` reduces exactly to `wsosDualCone P` under `oneMulEquiv d`. -/
theorem mem_matWsosDualCone_one_iff {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {z : EuclideanSpace ℝ (Fin (sdim 1 * d))} :
    z ∈ matWsosDualCone 1 P ↔ oneMulEquiv d z ∈ wsosDualCone P := by
  rw [mem_matWsosDualCone_iff, mem_wsosDualCone_iff]
  let e : ∀ l : Fin r, Fin (1 * s l) ≃ Fin (s l) := fun l ↦ finCongr (Nat.one_mul (s l))
  have he_symm : ∀ (l : Fin r) (a : Fin (s l)), (e l).symm a = finProdFinEquiv (0, a) :=
    fun l a ↦ by ext; change a.1 = a.1 + s l * 0; simp
  refine forall_congr' fun l ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert h.submatrix (e l).symm using 1; ext a b
    simp only [Matrix.submatrix_apply, he_symm, ofMatBlocks_apply_finProdFinEquiv, matWsosSlice_one]
  · convert h.submatrix (e l) using 1; ext p q
    obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, ofMatBlocks_apply_finProdFinEquiv,
      matWsosSlice_one, Matrix.submatrix_apply, ← he_symm l a, ← he_symm l b,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Exact Hilbert inner dual of `wsosCone P` is `wsosDualCone P`. -/
@[simp] theorem innerDual_wsosCone (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ProperCone.innerDual (wsosCone P : Set (EuclideanSpace ℝ (Fin d))) = wsosDualCone P := by
  ext z; rw [show (z ∈ wsosDualCone P) ↔ (oneMulEquiv d).symm z ∈ matWsosDualCone 1 P by
      rw [mem_matWsosDualCone_one_iff, LinearIsometryEquiv.apply_symm_apply],
    ← innerDual_matWsosCone, ProperCone.mem_innerDual, ProperCone.mem_innerDual]
  refine ⟨fun hz v hv ↦ ?_, fun hz w hw ↦ ?_⟩
  · have h0 : 0 ≤ inner ℝ (oneMulEquiv d v) z := hz (mem_matWsosCone_one_iff.mp hv)
    rwa [← (oneMulEquiv d).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply] at h0
  · simpa only [(oneMulEquiv d).symm.inner_map_map] using @hz ((oneMulEquiv d).symm w) (by
      rw [SetLike.mem_coe, mem_matWsosCone_one_iff, LinearIsometryEquiv.apply_symm_apply]; exact hw)

/-- Exact Hilbert inner dual of `wsosDualCone P` is `wsosCone P`. -/
@[simp] theorem innerDual_wsosDualCone (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ProperCone.innerDual (wsosDualCone P : Set (EuclideanSpace ℝ (Fin d))) = wsosCone P := by
  rw [← innerDual_wsosCone, ProperCone.innerDual_innerDual]

theorem nonneg_of_mem_wsosCone {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ wsosCone P) (u : Fin d) : 0 ≤ w u := by
  obtain ⟨Θ, hΘ, hdiag⟩ := mem_wsosCone_iff.mp hw; rw [hdiag u]
  exact Finset.sum_nonneg fun l _ ↦ diag_nonneg_of_posSemidef (posSemidef_sandwich (P l) (hΘ l)) u

/-- `wsosCone P` is unconditionally salient for all `P`. -/
theorem isSalient_wsosCone (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    (wsosCone P).IsSalient := by
  intro w hw hnw; ext u; have h1 := nonneg_of_mem_wsosCone hw u
  have h2 := nonneg_of_mem_wsosCone hnw u; rw [PiLp.neg_apply] at h2
  simp only [PiLp.zero_apply]; linarith

/-- `wsosDualCone P` is unconditionally solid for all `P` (by salience–solidity duality). -/
theorem isSolid_wsosDualCone (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    (wsosDualCone P).IsSolid := by
  rw [← innerDual_wsosCone, ProperCone.isSolid_innerDual_iff_isSalient]; exact isSalient_wsosCone P

/-- Every point `z` making `(P l)ᵀ * Diag(z) * P l` positive definite for all `l` lies in the
interior of `wsosDualCone P`. -/
theorem mem_interior_wsosDualCone_of_forall_posDef
    {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ} {z : EuclideanSpace ℝ (Fin d)}
    (hz : ∀ l : Fin r, ((P l)ᵀ * Matrix.diagonal z.ofLp * P l).PosDef) :
    z ∈ interior (wsosDualCone P : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [show (wsosDualCone P : Set _) = wsosDualMap P ⁻¹' (psdProdVecCone s : Set _) from
    Set.ext fun _ ↦ wsosDualMap_mem_psdProdVecCone_iff.symm]
  refine preimage_interior_subset_interior_preimage (wsosDualMap P).continuous ?_
  rw [Set.mem_preimage, mem_interior_psdProdVecCone_iff]; intro l
  rw [piPsdEquiv_symm_wsosDualMap, matSymm_vecSymm (isSymm_transpose_mul_diagonal_mul z.ofLp (P l))]
  exact hz l

/-- Explicit positive-definite witness criterion for `z ∈ interior (wsosDualCone P)` and
solidness of `wsosDualCone P`. -/
theorem isSolid_wsosDualCone_of_exists_posDef {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    (h : ∃ z : EuclideanSpace ℝ (Fin d),
      ∀ l : Fin r, ((P l)ᵀ * Matrix.diagonal z.ofLp * P l).PosDef) :
    (interior (wsosDualCone P : Set (EuclideanSpace ℝ (Fin d)))).Nonempty ∧
      (wsosDualCone P).IsSolid :=
  let ⟨z, hz⟩ := h
  ⟨⟨z, mem_interior_wsosDualCone_of_forall_posDef hz⟩,
    ⟨z, mem_interior_wsosDualCone_of_forall_posDef hz⟩⟩

theorem posDef_transpose_mul_self_of_mulVec_injective {m : ℕ} {A : Matrix (Fin d) (Fin m) ℝ}
    (hinj : Function.Injective A.mulVec) : (Aᵀ * A).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian) fun v hv ↦ ?_
  have hAv : A *ᵥ v ≠ 0 := fun h0 ↦ hv (hinj (by rw [h0, Matrix.mulVec_zero]))
  rw [star_trivial, dotProduct_comm, ← Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose,
    Matrix.transpose_transpose, ← Matrix.dotProduct_mulVec]
  exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _)
    fun h0 ↦ hAv (dotProduct_self_eq_zero.mp h0.symm)

theorem onesVec_mem_interior_wsosDualCone_of_injective
    {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    (hinj : ∀ l : Fin r, Function.Injective (P l).mulVec) :
    onesVec d ∈ interior (wsosDualCone P : Set (EuclideanSpace ℝ (Fin d))) := by
  refine mem_interior_wsosDualCone_of_forall_posDef fun l ↦ ?_
  rw [show Matrix.diagonal (onesVec d).ofLp = (1 : Matrix (Fin d) (Fin d) ℝ) from
    Matrix.diagonal_one, Matrix.mul_one]
  exact posDef_transpose_mul_self_of_mulVec_injective (hinj l)

/-- `matWsosCone t P` is unconditionally salient for all `t` and all `P`. -/
theorem isSalient_matWsosCone (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    (matWsosCone t P).IsSalient := by
  intro w hw hnw
  obtain ⟨Θ, hΘ, hall⟩ := mem_matWsosCone_iff_forall.mp hw
  obtain ⟨Θ', hΘ', hall'⟩ := mem_matWsosCone_iff_forall.mp hnw
  let M : ∀ l, Matrix (Fin (t * d)) (Fin (t * d)) ℝ :=
    fun l ↦ diagBlockLift t (P l) * Θ l * (diagBlockLift t (P l))ᵀ
  let M' : ∀ l, Matrix (Fin (t * d)) (Fin (t * d)) ℝ :=
    fun l ↦ diagBlockLift t (P l) * Θ' l * (diagBlockLift t (P l))ᵀ
  have hM_psd : ∀ l, (M l).PosSemidef := fun l ↦ posSemidef_sandwich _ (hΘ l)
  have hM'_psd : ∀ l, (M' l).PosSemidef := fun l ↦ posSemidef_sandwich _ (hΘ' l)
  have hdiag_zero : ∀ (i : Fin t) (u : Fin d), matWsosSlice w i i u = 0 := fun i u ↦ by
    have h1 : 0 ≤ matWsosSlice w i i u := hall i i u ▸ Finset.sum_nonneg fun l _ ↦ by
      rw [← diagBlockLift_sandwich_apply t (P l) (Θ l) i i u u]
      exact diag_nonneg_of_posSemidef (hM_psd l) _
    have h2 : 0 ≤ matWsosSlice (-w) i i u := hall' i i u ▸ Finset.sum_nonneg fun l _ ↦ by
      rw [← diagBlockLift_sandwich_apply t (P l) (Θ' l) i i u u]
      exact diag_nonneg_of_posSemidef (hM'_psd l) _
    rw [matWsosSlice_neg, PiLp.neg_apply] at h2; linarith
  have htr_zero : ∀ l : Fin r, (M l).trace = 0 := fun l ↦ by
    refine le_antisymm ?_ (Finset.sum_nonneg fun p _ ↦ diag_nonneg_of_posSemidef (hM_psd l) p)
    have hle : (M l).trace ≤ ∑ i : Fin t, ∑ u : Fin d, matWsosSlice w i i u := by
      rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun u _ ↦ ?_
      rw [Matrix.diag_apply, hall i i u, show M l (finProdFinEquiv (i, u))
        (finProdFinEquiv (i, u)) = (P l * matBlock (Θ l) i i * (P l)ᵀ) u u from
        diagBlockLift_sandwich_apply t (P l) (Θ l) i i u u]
      exact Finset.single_le_sum (f := fun l' ↦ (P l' * matBlock (Θ l') i i * (P l')ᵀ) u u)
        (fun l' _ ↦ by
          rw [← diagBlockLift_sandwich_apply t (P l') (Θ l') i i u u]
          exact diag_nonneg_of_posSemidef (hM_psd l') _) (Finset.mem_univ l)
    simp_rw [hdiag_zero, Finset.sum_const_zero] at hle; exact hle
  have hmat_zero : (fun u : Fin d ↦ matSymm (pointSymmVec w u)) = 0 := by
    ext u i j; rw [← matWsosSlice_apply, hall i j u]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← diagBlockLift_sandwich_apply t (P l) (Θ l) i j u u]
    exact abs_nonpos_iff.mp (htr_zero l ▸ abs_apply_le_trace_of_posSemidef (hM_psd l) _ _)
  rw [← ofPointSymmMat_matSymm_pointSymmVec w, hmat_zero, ofPointSymmMat_zero]

/-- `matWsosDualCone t P` is unconditionally solid for all `t` and `P`. -/
theorem isSolid_matWsosDualCone (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    (matWsosDualCone t P).IsSolid := by
  rw [← innerDual_matWsosCone, ProperCone.isSolid_innerDual_iff_isSalient]
  exact isSalient_matWsosCone t P

/-- Positive-definite block criterion for `z ∈ interior (matWsosDualCone t P)`. -/
theorem mem_interior_matWsosDualCone_of_forall_posDef {t : ℕ}
    {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ} {z : EuclideanSpace ℝ (Fin (sdim t * d))}
    (hz : ∀ l : Fin r, (ofMatBlocks fun i j : Fin t ↦
      (P l)ᵀ * Matrix.diagonal (matWsosSlice z i j).ofLp * P l).PosDef) :
    z ∈ interior (matWsosDualCone t P : Set (EuclideanSpace ℝ (Fin (sdim t * d)))) := by
  rw [show (matWsosDualCone t P : Set _) =
      matWsosDualMap t P ⁻¹' (psdProdVecCone (fun l ↦ t * s l) : Set _) from
    Set.ext fun _ ↦ matWsosDualMap_mem_psdProdVecCone_iff.symm]
  refine preimage_interior_subset_interior_preimage (matWsosDualMap t P).continuous ?_
  rw [Set.mem_preimage, mem_interior_psdProdVecCone_iff]; intro l
  rw [piPsdEquiv_symm_matWsosDualMap, matSymm_vecSymm (isSymm_matWsosDualBlock t (P l) z)]
  exact hz l

theorem isSalient_matWsosDualCone_of_zero_sandwich (t : ℕ)
    {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    (hzero : ∀ v : EuclideanSpace ℝ (Fin d),
      (∀ l : Fin r, (P l)ᵀ * Matrix.diagonal v.ofLp * P l = 0) → v = 0) :
    (matWsosDualCone t P).IsSalient := by
  intro z hz hnz
  have hz_map : matWsosDualMap t P z = 0 :=
    (isRegular_psdProdVecCone fun l ↦ t * s l).isSalient
      (matWsosDualMap_mem_psdProdVecCone_iff.mpr hz)
      (by rw [← map_neg]; exact matWsosDualMap_mem_psdProdVecCone_iff.mpr hnz)
  have hblk_zero : ∀ l : Fin r, matWsosDualBlock t (P l) z = 0 := fun l ↦ by
    have hl := congrArg (fun y ↦ matSymm ((piPsdEquiv fun l' ↦ t * s l').symm y l)) hz_map
    simpa only [piPsdEquiv_symm_matWsosDualMap,
      matSymm_vecSymm (isSymm_matWsosDualBlock t (P l) z), map_zero, PiLp.zero_apply,
      show matSymm (0 : EuclideanSpace ℝ (Fin (sdim (t * s l)))) = 0 from
        (matSymmCLM (t * s l)).map_zero] using hl
  have hmat_zero : (fun u : Fin d ↦ matSymm (pointSymmVec z u)) = 0 := by
    ext u i j
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v u) (hzero (matWsosSlice z i j) fun l ↦ by
      simpa [matWsosDualBlock] using congrArg (fun M ↦ matBlock M i j) (hblk_zero l))
  rw [← ofPointSymmMat_matSymm_pointSymmVec z, hmat_zero, ofPointSymmMat_zero]

theorem isSalient_wsosDualCone_of_zero_sandwich {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ}
    (hzero : ∀ z : EuclideanSpace ℝ (Fin d),
      (∀ l : Fin r, (P l)ᵀ * Matrix.diagonal z.ofLp * P l = 0) → z = 0) :
    (wsosDualCone P).IsSalient := fun _ hz hnz ↦ (oneMulEquiv d).symm.injective
  ((isSalient_matWsosDualCone_of_zero_sandwich 1 hzero
    (by rw [mem_matWsosDualCone_one_iff, LinearIsometryEquiv.apply_symm_apply]; exact hz)
    (by rw [← map_neg, mem_matWsosDualCone_one_iff, LinearIsometryEquiv.apply_symm_apply]
        exact hnz)).trans (map_zero _).symm)

/-- When `wsosDualCone P` is salient, both `wsosCone P` and `wsosDualCone P` are regular. -/
theorem isRegular_wsosCone_and_wsosDualCone_of_isSalient_dual
    {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ} (hsal : (wsosDualCone P).IsSalient) :
    (wsosCone P).IsRegular ∧ (wsosDualCone P).IsRegular := by
  have hreg : (wsosDualCone P).IsRegular := ⟨hsal, isSolid_wsosDualCone P⟩
  exact ⟨by rw [← innerDual_wsosDualCone, ProperCone.isRegular_innerDual_iff]; exact hreg, hreg⟩

/-- When `matWsosDualCone t P` is salient, both `matWsosCone t P` and `matWsosDualCone t P` are
regular. -/
theorem isRegular_matWsosCone_and_matWsosDualCone_of_isSalient_dual {t : ℕ}
    {P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ} (hsal : (matWsosDualCone t P).IsSalient) :
    (matWsosCone t P).IsRegular ∧ (matWsosDualCone t P).IsRegular := by
  have hreg : (matWsosDualCone t P).IsRegular := ⟨hsal, isSolid_matWsosDualCone t P⟩
  exact ⟨by rw [← innerDual_matWsosDualCone, ProperCone.isRegular_innerDual_iff]; exact hreg, hreg⟩

end WSOSCones

/-! ### 5. Standard-cone PSD extended formulations -/

section ExtendedFormulations
variable {r d : ℕ} {s : Fin r → ℕ}

private lemma exists_piPsd_vecSymm {m : Fin r → ℕ}
    {Θ : ∀ l : Fin r, Matrix (Fin (m l)) (Fin (m l)) ℝ} (hΘ : ∀ l, (Θ l).PosSemidef) :
    ∃ θ ∈ psdProdVecCone m, ∀ l, matSymm ((piPsdEquiv m).symm θ l) = Θ l := by
  let θ := piPsdEquiv m (WithLp.toLp 2 fun l : Fin r ↦ vecSymm (Θ l))
  have hsymm : ∀ l, matSymm ((piPsdEquiv m).symm θ l) = Θ l := fun l ↦ by
    change matSymm ((piPsdEquiv m).symm (piPsdEquiv m _) l) = Θ l
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact matSymm_vecSymm (Matrix.isHermitian_iff_isSymm.mp (hΘ l).isHermitian)
  exact ⟨θ, mem_psdProdVecCone_iff.mpr fun l ↦ (hsymm l).symm ▸ hΘ l, hsymm⟩

/-- Standard-cone PSD extended formulation of `wsosDualCone P` with `0` auxiliary variables, `0`
equalities, and conic dimension `∑ l, sdim (s l)`. -/
noncomputable def wsosDualConeEF (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ExtendedFormulation (wsosDualCone P) 0 0 (∑ l : Fin r, sdim (s l)) where
  C := 0; D := 0; H₀ := 0; Hs := wsosDualMap P; Hu := 0; KBar := psdProdVecCone s
  equiv_iff _ := ⟨fun hz ↦ ⟨0, by simp, by simpa using wsosDualMap_mem_psdProdVecCone_iff.mpr hz⟩,
    fun ⟨_, _, hmem⟩ ↦ wsosDualMap_mem_psdProdVecCone_iff.mp (by simpa using hmem)⟩

/-- Standard-cone PSD extended formulation of `wsosCone P` with `∑ l, sdim (s l)` auxiliary
variables, `d` equalities, and conic dimension `∑ l, sdim (s l)`. -/
noncomputable def wsosConeEF (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ExtendedFormulation (wsosCone P) (∑ l : Fin r, sdim (s l)) d (∑ l : Fin r, sdim (s l)) where
  C := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  D := LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ WithLp.toLp 2 fun u : Fin d ↦
        -∑ l : Fin r, (P l * matSymm ((piPsdEquiv s).symm θ l) * (P l)ᵀ) u u
      map_add' := fun x y ↦ by
        ext u; simp only [PiLp.add_apply, map_add, ← matSymmCLM_apply, Matrix.mul_add,
          Matrix.add_mul, Matrix.add_apply, Finset.sum_add_distrib, neg_add_rev]; abel
      map_smul' := fun c x ↦ by
        ext u; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul,
          ← matSymmCLM_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
          ← Finset.mul_sum]; ring }
  H₀ := 0; Hs := 0
  Hu := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (s l))))
  KBar := psdProdVecCone s
  equiv_iff w := by
    refine ⟨fun hw ↦ ?_, fun ⟨θ, heq, hcone⟩ ↦ ?_⟩
    · obtain ⟨Θ, hΘ, hdiag⟩ := mem_wsosCone_iff.mp hw
      obtain ⟨θ, hθ, hsymm⟩ := exists_piPsd_vecSymm hΘ
      refine ⟨θ, ?_, by simpa using hθ⟩
      ext u; change w u + -∑ l : Fin r, (P l * matSymm ((piPsdEquiv s).symm θ l) * (P l)ᵀ) u u = 0
      simp only [hsymm, hdiag u, add_neg_cancel]
    · simp only [zero_add, zero_apply, ContinuousLinearMap.id_apply,
        mem_psdProdVecCone_iff] at hcone
      refine mem_wsosCone_iff.mpr ⟨fun l ↦ matSymm ((piPsdEquiv s).symm θ l), hcone, fun u ↦ ?_⟩
      have hu : w u + -∑ l : Fin r, (P l * matSymm ((piPsdEquiv s).symm θ l) * (P l)ᵀ) u u = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v u) heq
      linarith

/-- Pointwise `t × t` matrix of diagonal congruence sums `∑ l, (P l * Θ_{l,i,j} * (P l)ᵀ)_{u,u}`. -/
noncomputable def matWsosDiagMat (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ)
    (θ : EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (t * s l)))) (u : Fin d) :
    Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i j : Fin t ↦ ∑ l : Fin r,
    (P l * matBlock (matSymm ((piPsdEquiv fun l' ↦ t * s l').symm θ l)) i j * (P l)ᵀ) u u

private lemma matWsosDiagMat_add (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ)
    (x y : EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (t * s l)))) :
    matWsosDiagMat t P (x + y) = matWsosDiagMat t P x + matWsosDiagMat t P y := by
  ext u i j; simp only [matWsosDiagMat, Pi.add_apply, Matrix.add_apply, Matrix.of_apply,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [map_add, PiLp.add_apply, ← matSymmCLM_apply, map_add, matSymmCLM_apply, matSymmCLM_apply,
      matBlock_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]

private lemma matWsosDiagMat_smul (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (t * s l)))) :
    matWsosDiagMat t P (c • x) = c • matWsosDiagMat t P x := by
  ext u i j; simp only [matWsosDiagMat, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [map_smul, PiLp.smul_apply, ← matSymmCLM_apply, map_smul, matSymmCLM_apply, matBlock_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

private lemma isSymm_matWsosDiagMat (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ)
    (θ : EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (t * s l)))) (u : Fin d) :
    (matWsosDiagMat t P θ u).IsSymm := by
  ext i j; simp only [matWsosDiagMat, Matrix.transpose_apply, Matrix.of_apply]
  exact Finset.sum_congr rfl fun l _ ↦ sandwich_matBlock_symm (P l) (isSymm_matSymm _) i j u

/-- Standard-cone PSD extended formulation of `matWsosCone t P` with `∑ l, sdim (t * s l)`
auxiliary variables, `sdim t * d` equalities, and conic dimension `∑ l, sdim (t * s l)`. -/
noncomputable def matWsosConeEF (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ExtendedFormulation (matWsosCone t P)
      (∑ l : Fin r, sdim (t * s l)) (sdim t * d) (∑ l : Fin r, sdim (t * s l)) where
  C := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (sdim t * d)))
  D := LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ -ofPointSymmMat (matWsosDiagMat t P θ)
      map_add' := fun x y ↦ by rw [matWsosDiagMat_add, ofPointSymmMat_add, neg_add_rev]; abel
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, matWsosDiagMat_smul, ofPointSymmMat_smul, smul_neg] }
  H₀ := 0; Hs := 0
  Hu := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (∑ l : Fin r, sdim (t * s l))))
  KBar := psdProdVecCone fun l ↦ t * s l
  equiv_iff w := by
    refine ⟨fun hw ↦ ?_, fun ⟨θ, heq, hcone⟩ ↦ ?_⟩
    · obtain ⟨Θ, hΘ, hall⟩ := mem_matWsosCone_iff_forall.mp hw
      obtain ⟨θ, hθ, hsymm⟩ := exists_piPsd_vecSymm hΘ
      refine ⟨θ, ?_, by simpa using hθ⟩
      change w + -ofPointSymmMat (matWsosDiagMat t P θ) = 0
      have hw_eq : w = ofPointSymmMat (matWsosDiagMat t P θ) := by
        conv_lhs => rw [← ofPointSymmMat_matSymm_pointSymmVec w]
        congr 1; ext u i j; rw [← matWsosSlice_apply, hall i j u, matWsosDiagMat, Matrix.of_apply]
        exact Finset.sum_congr rfl fun l _ ↦ by rw [hsymm l]
      rw [← hw_eq, add_neg_cancel]
    · simp only [zero_add, zero_apply, ContinuousLinearMap.id_apply,
        mem_psdProdVecCone_iff] at hcone
      have hw_eq : w = ofPointSymmMat (matWsosDiagMat t P θ) :=
        sub_eq_zero.mp (by simpa [sub_eq_add_neg] using heq)
      refine mem_matWsosCone_iff_forall.mpr
        ⟨fun l ↦ matSymm ((piPsdEquiv fun l' ↦ t * s l').symm θ l), hcone, fun i j u ↦ ?_⟩
      rw [hw_eq, matWsosSlice_ofPointSymmMat (isSymm_matWsosDiagMat t P θ) i j u,
        matWsosDiagMat, Matrix.of_apply]

/-- Standard-cone PSD extended formulation of `matWsosDualCone t P` with `0` auxiliary variables,
`0` equalities, and conic dimension `∑ l, sdim (t * s l)`. -/
noncomputable def matWsosDualConeEF (t : ℕ) (P : ∀ l : Fin r, Matrix (Fin d) (Fin (s l)) ℝ) :
    ExtendedFormulation (matWsosDualCone t P) 0 0 (∑ l : Fin r, sdim (t * s l)) where
  C := 0; D := 0; H₀ := 0; Hs := matWsosDualMap t P; Hu := 0; KBar := psdProdVecCone fun l ↦ t * s l
  equiv_iff _ :=
    ⟨fun hz ↦ ⟨0, by simp, by simpa using matWsosDualMap_mem_psdProdVecCone_iff.mpr hz⟩,
      fun ⟨_, _, hmem⟩ ↦ matWsosDualMap_mem_psdProdVecCone_iff.mp (by simpa using hmem)⟩

end ExtendedFormulations

/-! ### 6. Concrete Chebyshev–Lobatto quadratic polynomial WSOS benchmark on `[-1, 1]` -/

/-- Basis block sizes `(2, 1)` for univariate quadratic weighted SOS on `[-1, 1]` (`1, x` of size
`2`, and `1 - x^2` of size `1`). -/
abbrev chebQuadSizes : Fin 2 → ℕ := Fin.cases 2 (fun _ ↦ 1)
private instance instNeZeroChebQuadSizes (l : Fin 2) : NeZero (chebQuadSizes l) :=
  Fin.cases ⟨Nat.succ_ne_zero 1⟩ (fun _ ↦ ⟨Nat.succ_ne_zero 0⟩) l

/-- Unweighted monomial basis `(1, x)` evaluated at the Chebyshev–Lobatto nodes `(-1, 0, 1)`. -/
def chebQuadP0 : Matrix (Fin 3) (Fin 2) ℝ := !![1, -1; 1, 0; 1, 1]
/-- Weighted basis `1 - x^2` evaluated at the Chebyshev–Lobatto nodes `(-1, 0, 1)`. -/
def chebQuadP1 : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]
/-- Chebyshev–Lobatto (`o = (-1, 0, 1)`) interpolant-basis matrices `P` for quadratic polynomials
on `[-1, 1]`: `P 0 = chebQuadP0` and `P 1 = chebQuadP1`. -/
def chebQuadP : ∀ l : Fin 2, Matrix (Fin 3) (Fin (chebQuadSizes l)) ℝ :=
  Fin.cases chebQuadP0 (fun _ ↦ chebQuadP1)

private lemma chebQuadP_zero_sandwich_imp_eq_zero (v : EuclideanSpace ℝ (Fin 3))
    (h : ∀ l : Fin 2, (chebQuadP l)ᵀ * Matrix.diagonal v.ofLp * chebQuadP l = 0) : v = 0 := by
  have h1 : (chebQuadP1ᵀ * Matrix.diagonal v.ofLp * chebQuadP1) 0 0 = 0 :=
    congrFun (congrFun (h 1) 0) 0
  have h00 : (chebQuadP0ᵀ * Matrix.diagonal v.ofLp * chebQuadP0) 0 0 = 0 :=
    congrFun (congrFun (h 0) 0) 0
  have h01 : (chebQuadP0ᵀ * Matrix.diagonal v.ofLp * chebQuadP0) 0 1 = 0 :=
    congrFun (congrFun (h 0) 0) 1
  simp only [chebQuadP0, chebQuadP1, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.diagonal_apply, Fin.sum_univ_three, Fin.isValue] at h1 h00 h01
  norm_num at h1 h00 h01; ext u; fin_cases u <;> simp <;> linarith

private lemma chebQuadP_mulVec_injective : ∀ l : Fin 2, Function.Injective (chebQuadP l).mulVec :=
  Fin.forall_fin_two.mpr ⟨fun (x y : Fin 2 → ℝ) hxy ↦ by
    have hsub : chebQuadP0 *ᵥ (x - y) = 0 := by
      change chebQuadP0 *ᵥ x = chebQuadP0 *ᵥ y at hxy; rw [Matrix.mulVec_sub, hxy, sub_self]
    have h0 := congrFun hsub 0; have h1 := congrFun hsub 1
    simp only [chebQuadP0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Pi.zero_apply] at h0 h1
    norm_num [Pi.sub_apply] at h0 h1; ext j; fin_cases j <;> simp <;> linarith,
  fun (x y : Fin 1 → ℝ) hxy ↦ by
    have hsub : chebQuadP1 *ᵥ (x - y) = 0 := by
      change chebQuadP1 *ᵥ x = chebQuadP1 *ᵥ y at hxy; rw [Matrix.mulVec_sub, hxy, sub_self]
    have h1 := congrFun hsub 1
    simp only [chebQuadP1, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.isValue,
      Pi.zero_apply] at h1
    norm_num [Pi.sub_apply] at h1; ext j; fin_cases j; simp; linarith⟩

/-- Both `wsosCone chebQuadP` and `wsosDualCone chebQuadP` are regular cones in `ℝ^3`, and
`onesVec 3` lies strictly in the interior of `wsosDualCone chebQuadP`. -/
theorem isRegular_wsosCone_chebQuadP :
    (wsosCone chebQuadP).IsRegular ∧ (wsosDualCone chebQuadP).IsRegular ∧
      onesVec 3 ∈ interior (wsosDualCone chebQuadP : Set (EuclideanSpace ℝ (Fin 3))) := by
  obtain ⟨hr1, hr2⟩ := isRegular_wsosCone_and_wsosDualCone_of_isSalient_dual
    (isSalient_wsosDualCone_of_zero_sandwich chebQuadP_zero_sandwich_imp_eq_zero)
  exact ⟨hr1, hr2, onesVec_mem_interior_wsosDualCone_of_injective chebQuadP_mulVec_injective⟩

/-- For every matrix side dimension `t`, both `matWsosCone t chebQuadP` and
`matWsosDualCone t chebQuadP` are regular cones in `ℝ^(sdim t * 3)`. -/
theorem isRegular_matWsosCone_chebQuadP (t : ℕ) :
    (matWsosCone t chebQuadP).IsRegular ∧ (matWsosDualCone t chebQuadP).IsRegular :=
  isRegular_matWsosCone_and_matWsosDualCone_of_isSalient_dual
    (isSalient_matWsosDualCone_of_zero_sandwich t chebQuadP_zero_sandwich_imp_eq_zero)

/-- Concrete quadratic polynomial witness: the evaluations `(0, 3, 4)` of
$f(x) = (1 + x)^2 + 2(1 - x^2) = 3 + 2x - x^2 \ge 0$ on $[-1, 1]$ at $(-1, 0, 1)$ belong to
`wsosCone chebQuadP`, whereas `(-1, 0, 0)` does not. -/
theorem chebQuad_eval_mem_wsosCone_and_nonMem :
    !₂[(0 : ℝ), 3, 4] ∈ wsosCone chebQuadP ∧ !₂[(-1 : ℝ), 0, 0] ∉ wsosCone chebQuadP := by
  refine ⟨?_, fun hmem ↦ by have hnn := nonneg_of_mem_wsosCone hmem 0; norm_num at hnn⟩
  let A₀ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 1]; let A₁ : Matrix (Fin 1) (Fin 1) ℝ := !![√2]
  let Θ : ∀ l : Fin 2, Matrix (Fin (chebQuadSizes l)) (Fin (chebQuadSizes l)) ℝ :=
    Fin.cases (A₀ᵀ * A₀) (fun _ ↦ A₁ᵀ * A₁)
  refine mem_wsosCone_iff.mpr ⟨Θ, Fin.forall_fin_two.mpr ⟨?_, ?_⟩, fun u ↦ ?_⟩
  · change (A₀ᵀ * A₀).PosSemidef
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A₀
  · change (A₁ᵀ * A₁).PosSemidef
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self A₁
  · have hsq2 : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
    rw [Fin.sum_univ_two]
    change (!₂[(0 : ℝ), 3, 4] : EuclideanSpace ℝ (Fin 3)) u =
      (chebQuadP0 * (A₀ᵀ * A₀) * chebQuadP0ᵀ) u u + (chebQuadP1 * (A₁ᵀ * A₁) * chebQuadP1ᵀ) u u
    fin_cases u <;> simp only [A₀, A₁, chebQuadP0, chebQuadP1, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue] <;> norm_num [hsq2]

end Papers.arxiv_2005_01136
