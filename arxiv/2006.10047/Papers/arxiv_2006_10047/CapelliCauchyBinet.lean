module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "A bijection proof of the Capelli's identity", arXiv:2006.10047 (v1),
https://arxiv.org/abs/2006.10047. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Basic
public import Papers.arxiv_2006_10047.CapelliIdentity

/-! # The Capelli--Cauchy--Binet Identity (Section 4)

This module formalizes Section 4 (`\section{The Capelli--Cauchy--Binet identity}`) of Rui Xiong,
*A bijection proof of the Capelli's identity* (`arXiv:2006.10047v1`):

1. Partial-run summation over $\mathcal{C}^{r+1}_*$ (`section4_partial_sum_identity`, lines
   233--255) and normal-ordering factorization when $\sigma$ fixes $\{0, \dots, r - 1\}$
   (`section4_prefix_factorization`, lines 258--263).
2. A self-contained proof of the classical Cauchy--Binet determinant formula
   `cauchy_binet_det_mul_transpose` over any commutative ring.
3. **Theorem 3** (`capelli_cauchy_binet_identity` and `capelli_cauchy_binet_of_lt`, lines
   266--287), establishing the Capelli--Cauchy--Binet identity with the sharp diagonal shift
   $D_{ij} + \delta_{ij}(m - 1 - i)$ (0-indexed, i.e., $D_{ij} + \delta_{ij}(m - i)$ in 1-indexed
   row coordinates $1 \le i \le m$). See `Counterexamples.lean` for the formal disproof of the
   literal `n - m` diagonal copy-paste typo in lines 268--273 of the preprint.
-/

@[expose] public section

namespace Papers.arxiv_2006_10047

/-! ### Classical Cauchy--Binet Formula Over Commutative Rings -/

/-- Two strictly monotone maps `Fin m ↪o Fin n` with the same range are equal. -/
theorem orderEmbedding_fin_eq_of_range_eq {m n : ℕ} (f₁ f₂ : Fin m ↪o Fin n)
    (hrange : Set.range f₁ = Set.range f₂) : f₁ = f₂ := by
  ext k
  -- Prove `f₁ k = f₂ k` by strong induction on `k.val`:
  have aux : ∀ r : ℕ, (hr : r < m) → f₁ ⟨r, hr⟩ = f₂ ⟨r, hr⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      let idx : Fin m := ⟨r, hr⟩
      have h₁_in : f₁ idx ∈ Set.range f₂ := hrange ▸ Set.mem_range_self idx
      rcases h₁_in with ⟨j₁, hj₁⟩
      have h₂_in : f₂ idx ∈ Set.range f₁ := hrange.symm ▸ Set.mem_range_self idx
      rcases h₂_in with ⟨j₂, hj₂⟩
      have hle₁ : f₂ idx ≤ f₁ idx := by
        rcases lt_trichotomy j₁ idx with hlt | rfl | hgt
        · have heq_prev : f₁ j₁ = f₂ j₁ := ih j₁.val hlt j₁.isLt
          have hlt_val : f₁ j₁ < f₁ idx := f₁.strictMono hlt
          rw [heq_prev, hj₁] at hlt_val
          exact False.elim (lt_irrefl _ hlt_val)
        · exact le_of_eq hj₁
        · rw [← hj₁]
          exact le_of_lt (f₂.strictMono hgt)
      have hle₂ : f₁ idx ≤ f₂ idx := by
        rcases lt_trichotomy j₂ idx with hlt | rfl | hgt
        · have heq_prev : f₁ j₂ = f₂ j₂ := ih j₂.val hlt j₂.isLt
          have hlt_val : f₂ j₂ < f₂ idx := f₂.strictMono hlt
          rw [← heq_prev, hj₂] at hlt_val
          exact False.elim (lt_irrefl _ hlt_val)
        · exact le_of_eq hj₂
        · rw [← hj₂]
          exact le_of_lt (f₁.strictMono hgt)
      exact le_antisymm hle₂ hle₁
  exact congrArg Fin.val (aux k.val k.isLt)

/-- Unique factorization of injective maps `Fin m → Fin n` into a strictly monotone embedding
`Fin m ↪o Fin n` composed with a permutation `Equiv.Perm (Fin m)`. -/
noncomputable def orderEmbPermEquivInjective (m n : ℕ) :
    (Fin m ↪o Fin n) × Equiv.Perm (Fin m) ≃
      {g : Fin m → Fin n // Function.Injective g} :=
  Equiv.ofBijective
    (fun p => ⟨p.1 ∘ p.2, p.1.injective.comp p.2.injective⟩)
    ⟨by
      rintro ⟨f₁, τ₁⟩ ⟨f₂, τ₂⟩ heq
      have hfun : (f₁ : Fin m → Fin n) ∘ τ₁ = (f₂ : Fin m → Fin n) ∘ τ₂ :=
        congrArg Subtype.val heq
      have hrange : Set.range f₁ = Set.range f₂ := by
        have hr₁ : Set.range ((f₁ : Fin m → Fin n) ∘ τ₁) = Set.range f₁ :=
          τ₁.surjective.range_comp f₁
        have hr₂ : Set.range ((f₂ : Fin m → Fin n) ∘ τ₂) = Set.range f₂ :=
          τ₂.surjective.range_comp f₂
        rw [← hr₁, hfun, hr₂]
      have hf : f₁ = f₂ := orderEmbedding_fin_eq_of_range_eq f₁ f₂ hrange
      subst hf
      refine Prod.ext rfl ?_
      apply Equiv.ext
      intro x
      exact f₁.injective (congrFun hfun x),
     by
      rintro ⟨g, hg⟩
      let s : Finset (Fin n) := Finset.univ.image g
      have hcard : s.card = m := by
        rw [Finset.card_image_of_injective Finset.univ hg, Finset.card_univ, Fintype.card_fin]
      let f : Fin m ↪o Fin n := s.orderEmbOfFin hcard
      have hf_mem : ∀ j : Fin m, g j ∈ Set.range f := by
        intro j
        rw [Finset.range_orderEmbOfFin s hcard]
        exact Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ j))
      let τ₀ : Fin m → Fin m := fun j => Classical.choose (hf_mem j)
      have hτ₀_spec : ∀ j : Fin m, f (τ₀ j) = g j :=
        fun j => Classical.choose_spec (hf_mem j)
      have hτ₀_inj : Function.Injective τ₀ := by
        intro j₁ j₂ h
        apply hg
        rw [← hτ₀_spec j₁, ← hτ₀_spec j₂, h]
      let τ : Equiv.Perm (Fin m) :=
        Equiv.ofBijective τ₀ (Finite.injective_iff_bijective.mp hτ₀_inj)
      refine ⟨(f, τ), Subtype.ext ?_⟩
      funext j
      exact hτ₀_spec j⟩

/-- Permuting the columns of an $m \times m$ matrix by `τ` multiplies its determinant by
`τ.sign`. -/
theorem det_submatrix_cols_perm {B : Type*} [CommRing B] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) B) (τ : Equiv.Perm (Fin m)) :
    Matrix.det (M.submatrix id τ) = τ.sign • Matrix.det M := by
  have htr : M.submatrix id τ = (M.transpose.submatrix τ id).transpose := by
    apply Matrix.ext
    intro a b
    rfl
  rw [htr, Matrix.det_transpose, Matrix.det_permute, Matrix.det_transpose,
    Units.smul_def, zsmul_eq_mul]

/-- Classical **Cauchy--Binet Formula** over any commutative ring `B`:
for $m \times n$ matrices $A, C$,
$\det(A C^T) = \sum_{f : \mathrm{Fin}\,m \hookrightarrow_o \mathrm{Fin}\,n}
\det(A_{\bullet, f(\bullet)}) \det(C_{\bullet, f(\bullet)})$. -/
theorem cauchy_binet_det_mul_transpose {B : Type*} [CommRing B] {m n : ℕ}
    (A C : Matrix (Fin m) (Fin n) B) :
    Matrix.det (A * C.transpose) =
      ∑ f : Fin m ↪o Fin n,
        Matrix.det (Matrix.of fun a b : Fin m => A a (f b)) *
          Matrix.det (Matrix.of fun a b : Fin m => C a (f b)) := by
  classical
  -- Step 1: Expand `det (A * Cᵀ)` over all column-selection maps `g : Fin m → Fin n`.
  have hexpand : Matrix.det (A * C.transpose) =
      ∑ g : Fin m → Fin n,
        Matrix.det (Matrix.of fun a b : Fin m => A a (g b)) *
          ∏ j : Fin m, C j (g j) := by
    rw [Matrix.det_apply]
    have hprod : ∀ σ : Equiv.Perm (Fin m),
        σ.sign • (∏ j : Fin m, (A * C.transpose) (σ j) j) =
          ∑ g : Fin m → Fin n,
            (σ.sign • ∏ j : Fin m, A (σ j) (g j)) * ∏ j : Fin m, C j (g j) := by
      intro σ
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Fintype.prod_sum, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro g _
      rw [Finset.prod_mul_distrib, smul_mul_assoc]
    simp_rw [hprod]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    rw [← Finset.sum_mul]
    congr 1
    rw [Matrix.det_apply]
    rfl
  rw [hexpand]
  -- Step 2: Non-injective selections vanish because two columns of `(a, b ↦ A a (g b))` coincide.
  have hinj_filter : (∑ g : Fin m → Fin n,
      Matrix.det (Matrix.of fun a b : Fin m => A a (g b)) * ∏ j : Fin m, C j (g j)) =
      ∑ g : {g : Fin m → Fin n // Function.Injective g},
        Matrix.det (Matrix.of fun a b : Fin m => A a (g.1 b)) * ∏ j : Fin m, C j (g.1 j) := by
    let S_inj := Finset.univ.filter (fun g : Fin m → Fin n => Function.Injective g)
    have hfilt : (∑ g : Fin m → Fin n,
        Matrix.det (Matrix.of fun a b : Fin m => A a (g b)) * ∏ j : Fin m, C j (g j)) =
        ∑ g ∈ S_inj,
          Matrix.det (Matrix.of fun a b : Fin m => A a (g b)) * ∏ j : Fin m, C j (g j) := by
      symm
      apply Finset.sum_filter_of_ne
      intro g _ hnonzero
      by_contra hnot_inj
      unfold Function.Injective at hnot_inj
      push Not at hnot_inj
      rcases hnot_inj with ⟨j₁, j₂, hgeq, hjne⟩
      have hdet0 : Matrix.det (Matrix.of fun a b : Fin m => A a (g b)) = 0 := by
        apply Matrix.det_zero_of_column_eq hjne
        intro a
        simp only [Matrix.of_apply, hgeq]
      rw [hdet0, zero_mul] at hnonzero
      exact hnonzero rfl
    rw [hfilt, ← Finset.sum_coe_sort S_inj]
    let e_sub : S_inj ≃ {g : Fin m → Fin n // Function.Injective g} :=
      { toFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Equiv.sum_comp e_sub fun g =>
      Matrix.det (Matrix.of fun a b => A a (g.1 b)) * ∏ j, C j (g.1 j)
  rw [hinj_filter, ← Equiv.sum_comp (orderEmbPermEquivInjective m n), Fintype.sum_prod_type]
  -- Step 3: Factor each `g = f ∘ τ` into the minor determinant of `A` times `det C_f`.
  apply Finset.sum_congr rfl
  intro f _
  have hcol_perm : ∀ τ : Equiv.Perm (Fin m),
      Matrix.det (Matrix.of fun a b : Fin m => A a ((orderEmbPermEquivInjective m n (f, τ)).1 b)) =
        τ.sign • Matrix.det (Matrix.of fun a b : Fin m => A a (f b)) := by
    intro τ
    let Af : Matrix (Fin m) (Fin m) B := Matrix.of fun a b => A a (f b)
    change Matrix.det (Af.submatrix id τ) = τ.sign • Matrix.det Af
    exact det_submatrix_cols_perm Af τ
  have hC_det : Matrix.det (Matrix.of fun a b : Fin m => C a (f b)) =
      ∑ τ : Equiv.Perm (Fin m), τ.sign • ∏ j : Fin m, C j (f (τ j)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  rw [hC_det, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  rw [hcol_perm τ, smul_mul_assoc, mul_smul_comm]
  rfl

/-! ### Theorem 3: Capelli--Cauchy--Binet Identity (Section 4, lines 266--287) -/

/-- **Theorem 3: Capelli--Cauchy--Binet Identity** (`arXiv:2006.10047v1`, Section 4, lines 266--287,
with repaired diagonal shift $\delta_{ij}(m - 1 - i)$):
For any $m, n \in \mathbb{N}$ and commutative ring $R$, in the differential operator algebra on
$R[x_{ik} : 0 \le i < m,\; 0 \le k < n]$,
$$\mathrm{colDet}_{0 \le i, j < m}\bigl(D_{ij} + \delta_{ij}(m - 1 - i)\bigr) =
\sum_{f : \mathrm{Fin}\,m \hookrightarrow_o \mathrm{Fin}\,n}
\det_{a,b}(x_{a, f(b)}) \cdot \det_{a,b}\left(\frac{\partial}{\partial x_{a, f(b)}}\right).$$ -/
theorem capelli_cauchy_binet_identity (m n : ℕ) (R : Type*) [CommRing R] :
    colDet (rectCapelliMatrix m n R) =
      ∑ f : Fin m ↪o Fin n,
        mulPoly (Matrix.det (Matrix.of fun a b : Fin m => MvPolynomial.X (a, f b))) *
          colDet (fun a b : Fin m => pderivOp (a, f b)) := by
  rw [capelli_rect_colDet_eq]
  let Xb : Matrix (Fin m) (Fin n) (RectBipoly m n R) :=
    Matrix.of fun i k => xVar (i, k)
  let Yb : Matrix (Fin m) (Fin n) (RectBipoly m n R) :=
    Matrix.of fun j k => yVar (j, k)
  have hDelta_mul : (Matrix.of fun i j : Fin m => DeltaPoly (n := n) (R := R) i j) =
      Xb * Yb.transpose := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Xb, Yb, DeltaPoly_def]
  rw [hDelta_mul, cauchy_binet_det_mul_transpose, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro f _
  let Mf : Matrix (Fin m) (Fin m) (RectPoly m n R) :=
    Matrix.of fun a b => MvPolynomial.X (a, f b)
  have hX_minor : (Matrix.of fun a b : Fin m => Xb a (f b)) =
      RingHom.mapMatrix inlEmbed.toRingHom Mf := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.of_apply, Xb, RingHom.mapMatrix_apply, Matrix.map_apply, Mf,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, inlEmbed_X]
  have hY_minor : (Matrix.of fun a b : Fin m => Yb a (f b)) =
      RingHom.mapMatrix inrEmbed.toRingHom Mf := by
    apply Matrix.ext
    intro a b
    simp only [Matrix.of_apply, Yb, RingHom.mapMatrix_apply, Matrix.map_apply, Mf,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, inrEmbed_X]
  rw [hX_minor, hY_minor, ← RingHom.map_det, ← RingHom.map_det]
  change conjRowRev (rectNormalOrder (inlEmbed (Matrix.det Mf) * inrEmbed (Matrix.det Mf))) = _
  rw [rectNormalOrder_apply, normalOrder_pure_mul (rectVars m n) (nodup_rectVars m n)
      (mem_rectVars m n), ← rectEvalPDeriv_apply, map_mul, conjRowRev_mulPoly,
    conjRowRev_rectEvalPDeriv]
  have hrev_det : rowRevAlgEquiv m n R (Matrix.det Mf) =
      (finRevPerm m).sign • Matrix.det Mf :=
    rowRevAlgEquiv_det_submatrix f
  have hmul_zsmul : mulPoly (((finRevPerm m).sign : ℤ) • Matrix.det Mf) =
      ((finRevPerm m).sign : ℤ) • mulPoly (Matrix.det Mf) :=
    map_zsmul (mulPolyRingHom (RectVar m n) R) ((finRevPerm m).sign : ℤ) (Matrix.det Mf)
  rw [hrev_det, Units.smul_def, hmul_zsmul,
    map_zsmul rectEvalPDeriv, smul_mul_smul_comm, ← sq]
  have hsq : ((finRevPerm m).sign : ℤ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, Int.units_sq, Units.val_one]
  rw [hsq, one_smul]
  congr 1
  rw [map_det_eq_colDet rectEvalPDeriv Mf]
  congr 1
  funext a b
  exact evalPDeriv_X (rectVars m n) (nodup_rectVars m n) (mem_rectVars m n) (a, f b)

/-- Explicit $m < n$ specialization of Theorem 3 matching the literal hypothesis `If m < n` in
Section 4 (line 266). -/
theorem capelli_cauchy_binet_of_lt {m n : ℕ} (_hmn : m < n) (R : Type*) [CommRing R] :
    colDet (rectCapelliMatrix m n R) =
      ∑ f : Fin m ↪o Fin n,
        mulPoly (Matrix.det (Matrix.of fun a b : Fin m => MvPolynomial.X (a, f b))) *
          colDet (fun a b : Fin m => pderivOp (a, f b)) :=
  capelli_cauchy_binet_identity m n R

/-- When $m > n$, the $m \times m$ Capelli column determinant on an $m \times n$ variable array
vanishes identically because there are no strictly increasing maps `Fin m ↪o Fin n`. -/
theorem capelli_cauchy_binet_eq_zero_of_gt {m n : ℕ} (hgt : n < m) (R : Type*) [CommRing R] :
    colDet (rectCapelliMatrix m n R) = 0 := by
  rw [capelli_cauchy_binet_identity]
  apply Finset.sum_eq_zero
  intro f _
  have hle : m ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
  exact False.elim (not_lt_of_ge hle hgt)

/-! ### Section 4 Partial-Algorithm Identities (lines 233--263) -/

/-- Section 4 partial-sum identity (lines 233--246): summing the partial telescope from stage $r$
to $n$ over all permutations $\sigma \in \mathcal{S}_n$ fixing $\{0, \dots, r - 1\}$ yields the sum
over $\mathcal{C}^{r+1}_*$ (`inStageStar r`). -/
theorem section4_partial_sum_identity {n : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) (hrn : r ≤ n) :
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin n, j.val < r → σ j = j),
        σ.sign • deltaConfig (n := n) (R := R) (CapelliConfig.ofPerm σ) n) =
      ∑ c' ∈ Finset.univ.filter (fun c' : CapelliConfig n => c'.inStageStar r),
        c'.σ.sign • deltaConfig (n := n) (R := R) c' r := by
  have hstep : ∀ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (Fin n) => ∀ j : Fin n, j.val < r → σ j = j),
      σ.sign • deltaConfig (n := n) (R := R) (CapelliConfig.ofPerm σ) n =
        ∑ c' ∈ Finset.univ.filter
          (fun c' : CapelliConfig n =>
            c'.inStage r ∧ lambdaRange r n c' = CapelliConfig.ofPerm σ),
          c'.σ.sign • deltaConfig c' r := by
    intro σ _
    simpa only [CapelliConfig.ofPerm_σ] using
      capelli_range_fiber_identity hrn (le_refl n) (CapelliConfig.inFinal_ofPerm σ)
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_biUnion]
  · congr 1
    ext c'
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨σ, hσ_fix, hcr, hl⟩
      rw [← lambdaRange_fixes_prefix_iff r hrn hcr]
      intro j hj
      have hlj : (lambdaRange r n c').σ j = σ j := congrArg (fun x => x.σ j) hl
      rw [hlj]
      exact hσ_fix j hj
    · intro hstar
      have hcr : c'.inStage r := hstar.1
      have hfix := (lambdaRange_fixes_prefix_iff r hrn hcr).mpr hstar
      let σ := (lambdaRange r n c').σ
      refine ⟨σ, hfix, hcr, ?_⟩
      have hfin : (lambdaRange r n c').inFinal := inStage_lambdaRange hrn (le_refl n) hcr
      refine CapelliConfig.ext rfl ?_
      funext k
      exact (CapelliConfig.inFinal_iff_eq_id _).mp hfin k
  · intro σ₁ _ σ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c' hc₁ hc₂
    have heq := (Finset.mem_filter.mp hc₁).2.2.symm.trans (Finset.mem_filter.mp hc₂).2.2
    exact hne (congrArg CapelliConfig.σ heq)

/-- Predicate stating that a bipolynomial `B` involves no `y`-indeterminates in row `j`. -/
def NoInrRow {n : ℕ} {R : Type*} [CommRing R] (j : Fin n) (B : RectBipoly n n R) : Prop :=
  ∀ d ∈ B.support, ∀ h : Fin n, d (Sum.inr (j, h)) = 0

private theorem noInrRow_zero {n : ℕ} {R : Type*} [CommRing R] (j : Fin n) :
    NoInrRow j (0 : RectBipoly n n R) := by
  intro d hd
  simp only [MvPolynomial.support_zero, Finset.notMem_empty] at hd

private theorem noInrRow_one {n : ℕ} {R : Type*} [CommRing R] (j : Fin n) :
    NoInrRow j (1 : RectBipoly n n R) := by
  classical
  intro d hd h
  have hne : (1 : RectBipoly n n R).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
  rw [MvPolynomial.coeff_one] at hne
  by_cases hd0 : 0 = d
  · rw [← hd0]
    rfl
  · simp only [hd0, ↓reduceIte, ne_eq, not_true_eq_false] at hne

private theorem noInrRow_add {n : ℕ} {R : Type*} [CommRing R] {j : Fin n}
    {B₁ B₂ : RectBipoly n n R} (h₁ : NoInrRow j B₁) (h₂ : NoInrRow j B₂) :
    NoInrRow j (B₁ + B₂) := by
  classical
  intro d hd h
  rcases Finset.mem_union.mp (MvPolynomial.support_add hd) with hd₁ | hd₂
  · exact h₁ d hd₁ h
  · exact h₂ d hd₂ h

private theorem noInrRow_mul {n : ℕ} {R : Type*} [CommRing R] {j : Fin n}
    {B₁ B₂ : RectBipoly n n R} (h₁ : NoInrRow j B₁) (h₂ : NoInrRow j B₂) :
    NoInrRow j (B₁ * B₂) := by
  classical
  intro d hd h
  by_contra hne
  have hmem := MvPolynomial.mem_support_iff.mp hd
  apply hmem
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨d₁, d₂⟩ hanti
  have hsum : d₁ + d₂ = d := Finset.mem_antidiagonal.mp hanti
  by_cases hc₁ : B₁.coeff d₁ = 0
  · rw [hc₁, zero_mul]
  · by_cases hc₂ : B₂.coeff d₂ = 0
    · rw [hc₂, mul_zero]
    · have z₁ := h₁ d₁ (MvPolynomial.mem_support_iff.mpr hc₁) h
      have z₂ := h₂ d₂ (MvPolynomial.mem_support_iff.mpr hc₂) h
      have zd : d (Sum.inr (j, h)) = 0 := by
        rw [← hsum, Finsupp.coe_add, Pi.add_apply, z₁, z₂, add_zero]
      exact False.elim (hne zd)

theorem noInrRow_DeltaPoly {n : ℕ} {R : Type*} [CommRing R]
    {j u i : Fin n} (hij : i ≠ j) :
    NoInrRow j (DeltaPoly (n := n) (R := R) u i) := by
  classical
  rw [DeltaPoly_def]
  have aux : ∀ S : Finset (Fin n),
      NoInrRow j (∑ k ∈ S, xVar (R := R) (u, k) * yVar (i, k)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact noInrRow_zero j
    | insert k s hk ih =>
      rw [Finset.sum_insert hk]
      apply noInrRow_add _ ih
      apply noInrRow_mul
      · intro d hd h
        have hne : (MvPolynomial.X (Sum.inl (u, k)) : RectBipoly n n R).coeff d ≠ 0 :=
          MvPolynomial.mem_support_iff.mp hd
        rw [MvPolynomial.coeff_X] at hne
        by_cases hd_eq : Finsupp.single (Sum.inl (u, k)) 1 = d
        · rw [← hd_eq]
          simp only [Finsupp.single_apply, reduceCtorEq, ↓reduceIte]
        · simp only [hd_eq, ↓reduceIte, ne_eq, not_true_eq_false] at hne
      · intro d hd h
        have hne : (MvPolynomial.X (Sum.inr (i, k)) : RectBipoly n n R).coeff d ≠ 0 :=
          MvPolynomial.mem_support_iff.mp hd
        rw [MvPolynomial.coeff_X] at hne
        by_cases hd_eq : Finsupp.single (Sum.inr (i, k)) 1 = d
        · rw [← hd_eq]
          have hne_var : Sum.inr (i, k) ≠ (Sum.inr (j, h) : RectVar n n ⊕ RectVar n n) := by
            intro heq
            exact hij (Prod.mk.inj (Sum.inr.inj heq)).1
          exact Finsupp.single_eq_of_ne hne_var.symm
        · simp only [hd_eq, ↓reduceIte, ne_eq, not_true_eq_false] at hne
  exact aux Finset.univ

private theorem rectNormalOrder_mul_DeltaPoly_of_noInrRow {n : ℕ} {R : Type*} [CommRing R]
    {j : Fin n} {B : RectBipoly n n R} (hB : NoInrRow j B) :
    rectNormalOrder (B * DeltaPoly (n := n) (R := R) j j) =
      rectNormalOrder B * polarD j j := by
  classical
  have hx_comm : ∀ h : Fin n,
      rectNormalOrder (B * xVar (j, h)) =
        rectNormalOrder B * mulPoly (MvPolynomial.X (j, h)) := by
    intro h
    conv_lhs => rw [MvPolynomial.as_sum B]
    conv_rhs => rw [MvPolynomial.as_sum B]
    rw [Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    have hz : d (Sum.inr (j, h)) = 0 := hB d hd h
    have hx_def : (xVar (j, h) : RectBipoly n n R) =
        MvPolynomial.monomial (Finsupp.single (Sum.inl (j, h)) 1) 1 := rfl
    rw [hx_def, MvPolynomial.monomial_mul_monomial, mul_one, rectNormalOrder_apply,
      rectNormalOrder_apply, normalOrder_monomial, normalOrder_monomial, smul_mul_assoc,
      xMonomOp_add, xMonomOp_single_inl]
    congr 1
    calc xMonomOp d * mulPoly (MvPolynomial.X (j, h)) *
          yMonomOp (rectVars n n) (d + Finsupp.single (Sum.inl (j, h)) 1)
        = xMonomOp d * mulPoly (MvPolynomial.X (j, h)) * yMonomOp (rectVars n n) d := by
          congr 1
          apply yMonomOp_congr_inr
          intro w
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq,
            ↓reduceIte, add_zero]
      _ = xMonomOp d * (mulPoly (MvPolynomial.X (j, h)) * yMonomOp (rectVars n n) d) := by
          rw [mul_assoc]
      _ = xMonomOp d * (yMonomOp (rectVars n n) d * mulPoly (MvPolynomial.X (j, h))) := by
          have hyc := yMonomOp_mul_mulX (R := R) (nodup_rectVars n n) (j, h) d (Or.inr hz)
          rw [hz, Nat.cast_zero, zero_smul, add_zero] at hyc
          rw [hyc]
      _ = xMonomOp d * yMonomOp (rectVars n n) d * mulPoly (MvPolynomial.X (j, h)) := by
          rw [← mul_assoc]
  rw [DeltaPoly_def, polarD_def, Finset.mul_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  rw [← mul_assoc B, rectNormalOrder_apply,
    normalOrder_mul_yVar (nodup_rectVars n n) (mem_rectVars n n (j, h)),
    ← rectNormalOrder_apply, hx_comm h, mul_assoc]

/-- Section 4 normal-ordering factorization (lines 259--262): whenever $\sigma \in \mathcal{S}_n$
fixes every $j < r$, the tail product $\prod_{i \ge r} \Delta_{\sigma(i)i}$ only differentiates
with respect to rows $\ge r$, whereas $\prod_{j < r} \Delta_{jj}$ only multiplies by variables in
rows $< r$; therefore normal-ordering their product factors into the operator composition
$\bigl(\prod_{i \ge r} \Delta_{\sigma(i)i}\bigr)(\partial) \circ
\bigl(\prod_{j < r} \Delta_{jj}\bigr)(\partial)$. -/
theorem section4_prefix_factorization {n : ℕ} {R : Type*} [CommRing R]
    (r : ℕ) {σ : Equiv.Perm (Fin n)} (_hfix : ∀ j : Fin n, j.val < r → σ j = j) :
    rectNormalOrder
        ((∏ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ i.val),
            DeltaPoly (n := n) (R := R) (σ i) i) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r),
            DeltaPoly (n := n) (R := R) j j)) =
      rectNormalOrder
        (∏ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ i.val),
          DeltaPoly (n := n) (R := R) (σ i) i) *
        rectNormalOrder
          (∏ j ∈ Finset.univ.filter (fun j : Fin n => j.val < r),
            DeltaPoly (n := n) (R := R) j j) := by
  classical
  set P_hi := ∏ i ∈ Finset.univ.filter (fun i : Fin n => r ≤ i.val),
    DeltaPoly (n := n) (R := R) (σ i) i
  have hPhi_no : ∀ j : Fin n, j.val < r → NoInrRow j P_hi := by
    intro j hj
    have aux : ∀ S : Finset (Fin n), (∀ i ∈ S, r ≤ i.val) →
        NoInrRow j (∏ i ∈ S, DeltaPoly (n := n) (R := R) (σ i) i) := by
      intro S hS
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        exact noInrRow_one j
      | insert i s hi ih =>
        rw [Finset.prod_insert hi]
        have hir : r ≤ i.val := hS i (Finset.mem_insert_self i s)
        have hij : i ≠ j := Fin.ne_of_val_ne (ne_of_gt (lt_of_lt_of_le hj hir))
        exact noInrRow_mul (noInrRow_DeltaPoly hij)
          (ih fun k hk => hS k (Finset.mem_insert_of_mem hk))
    exact aux _ fun i hi => (Finset.mem_filter.mp hi).2
  have hPlo_no : ∀ (S : Finset (Fin n)) (j : Fin n), j ∉ S →
      NoInrRow j (∏ k ∈ S, DeltaPoly (n := n) (R := R) k k) := by
    intro S j hj_not
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact noInrRow_one j
    | insert k s hk ih =>
      rw [Finset.prod_insert hk]
      have hkj : k ≠ j := fun h => hj_not (h ▸ Finset.mem_insert_self k s)
      have hj_not_s : j ∉ s := fun h => hj_not (Finset.mem_insert_of_mem h)
      exact noInrRow_mul (noInrRow_DeltaPoly hkj) (ih hj_not_s)
  -- Induction on any subset `S` of `{j | j.val < r}` shows `rectNormalOrder (A * ∏_{j ∈ S} Δ_{jj})
  -- = rectNormalOrder A * rectNormalOrder (∏_{j ∈ S} Δ_{jj})` whenever `∀ j ∈ S, NoInrRow j A`:
  have hgen : ∀ (S : Finset (Fin n)) (A : RectBipoly n n R),
      (∀ j ∈ S, NoInrRow j A) →
      rectNormalOrder (A * ∏ j ∈ S, DeltaPoly (n := n) (R := R) j j) =
        rectNormalOrder A * rectNormalOrder (∏ j ∈ S, DeltaPoly (n := n) (R := R) j j) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro A _
      simp only [Finset.prod_empty, mul_one, rectNormalOrder_apply, normalOrder_one]
    | insert a s ha ih =>
      intro A hA
      rw [Finset.prod_insert ha, mul_comm (DeltaPoly a a), ← mul_assoc,
        rectNormalOrder_mul_DeltaPoly_of_noInrRow
          (noInrRow_mul (hA a (Finset.mem_insert_self a s)) (hPlo_no s a ha)),
        ih A (fun j hj => hA j (Finset.mem_insert_of_mem hj)), mul_assoc,
        ← rectNormalOrder_mul_DeltaPoly_of_noInrRow (hPlo_no s a ha),
        mul_comm _ (DeltaPoly a a)]
  exact hgen (Finset.univ.filter (fun j : Fin n => j.val < r)) P_hi
    fun j hj => hPhi_no j (Finset.mem_filter.mp hj).2

end Papers.arxiv_2006_10047
