module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Hua Sun, Mingyue Ji, Daniela
   Tuninetti, Giuseppe Caire, "Cache-aided General Linear Function Retrieval", arXiv:2012.14394
   (v1), https://arxiv.org/abs/2012.14394v1, DOI: https://doi.org/10.3390/e23010025. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14394.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.Basis.SumExtend

/-!
# Linear Elimination, Minrank Formulation, and Baseline Schemes

Formalizes the linear-algebraic elimination tools and baseline achievability remarks from Kai Wan,
Hua Sun, Mingyue Ji, Daniela Tuninetti, and Giuseppe Caire, *Cache-aided General Linear Function
Retrieval* (`arXiv:2012.14394v1`).

## Main declarations

- `Papers.arxiv_2012_14394.exists_matrix_factor_min`,
  `Papers.arxiv_2012_14394.matrix_factor_min`,
  `Papers.arxiv_2012_14394.exists_matrix_factor_of_min_le`,
  `Papers.arxiv_2012_14394.exists_matrix_factor_of_rank_le_fintype`,
  `Papers.arxiv_2012_14394.exists_matrix_factor_of_rank_le`: factorization of matrices through
  `Fin (min m n)` and through `Fin r` when `A.rank ≤ r`.
- `Papers.arxiv_2012_14394.exists_invertible_elim_left_block`,
  `Papers.arxiv_2012_14394.elim_left_block_sum_eq_right`: invertible row transformation `T`
  zeroing the bottom `L - n₁` rows of an `L × n₁` left block via rank-nullity and basis extension.
- `Papers.arxiv_2012_14394.minrankStackedMatrix`,
  `Papers.arxiv_2012_14394.minrank_scheme_achievable`: Remark 2 (linear minrank achievability).
- `Papers.arxiv_2012_14394.baseline_achievable_unicast`,
  `Papers.arxiv_2012_14394.baseline_achievable_all_symbols`,
  `Papers.arxiv_2012_14394.baseline_achievable`,
  `Papers.arxiv_2012_14394.normalized_baseline_achievable_rat`,
  `Papers.arxiv_2012_14394.normalized_baseline_achievable`: Remark 3 (uncoded baseline schemes).

## Source correspondence

- `arxiv_revised_manuscript_entropy_cachefunction_v5.tex`:
  Remark 2 (`rem:minrank`, equation `(16)`), Remark 3 (`rem:baseline`, equation `(17)`), and
  Appendix A (`eq:transformed demand of user k`–`eq:transformed user k`, lines 1358–1404).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_14394

section MatrixFactorization

/-- Any `m × n` matrix over a semiring factors as `(m × min m n) * (min m n × n)`. -/
theorem exists_matrix_factor_min {F : Type*} [Semiring F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    ∃ (C : Matrix (Fin m) (Fin (min m n)) F) (E : Matrix (Fin (min m n)) (Fin n) F),
      C * E = A := by
  by_cases hmn : m ≤ n
  · let e : Fin (min m n) ≃ Fin m := finCongr (Nat.min_eq_left hmn)
    refine ⟨Matrix.of fun i k ↦ if i = e k then 1 else 0,
      Matrix.of fun k j ↦ A (e k) j, ?_⟩
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm i)]
    · simp [e.apply_symm_apply]
    · intro k _ hk
      have hne : i ≠ e k := fun h ↦ hk (e.symm_apply_eq.mpr h).symm
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hnm : n ≤ m := Nat.le_of_not_ge hmn
    let e : Fin (min m n) ≃ Fin n := finCongr (Nat.min_eq_right hnm)
    refine ⟨Matrix.of fun i k ↦ A i (e k),
      Matrix.of fun k j ↦ if e k = j then 1 else 0, ?_⟩
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm j)]
    · simp [e.apply_symm_apply]
    · intro k _ hk
      have hne : e k ≠ j := fun h ↦ hk (e.symm_apply_eq.mpr h.symm).symm
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Factorization of `A.mulVec w` through `min m n` intermediate coordinates. -/
theorem matrix_factor_min {F : Type*} [Semiring F] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    ∃ (C : Matrix (Fin m) (Fin (min m n)) F) (E : Matrix (Fin (min m n)) (Fin n) F),
      C * E = A ∧ ∀ w : Fin n → F, A.mulVec w = C.mulVec (E.mulVec w) := by
  obtain ⟨C, E, hCE⟩ := exists_matrix_factor_min A
  refine ⟨C, E, hCE, fun w ↦ ?_⟩
  rw [Matrix.mulVec_mulVec, hCE]

/-- Padding a `min m n` factorization to any intermediate dimension `r ≥ min m n`. -/
theorem exists_matrix_factor_of_min_le {F : Type*} [Semiring F] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (hr : min m n ≤ r) :
    ∃ (C : Matrix (Fin m) (Fin r) F) (E : Matrix (Fin r) (Fin n) F),
      C * E = A := by
  obtain ⟨C₀, E₀, hCE⟩ := exists_matrix_factor_min A
  let C : Matrix (Fin m) (Fin r) F :=
    Matrix.of fun i k ↦ if hk : (k : ℕ) < min m n then C₀ i ⟨k, hk⟩ else 0
  let E : Matrix (Fin r) (Fin n) F :=
    Matrix.of fun k j ↦ if hk : (k : ℕ) < min m n then E₀ ⟨k, hk⟩ j else 0
  refine ⟨C, E, ?_⟩
  let e : Fin (min m n) ⊕ Fin (r - min m n) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  ext i j
  rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  rw [Fintype.sum_sum_type]
  have hleft : (∑ k : Fin (min m n), C i (e (Sum.inl k)) * E (e (Sum.inl k)) j) =
      ∑ k : Fin (min m n), C₀ i k * E₀ k j := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hval : (e (Sum.inl k) : ℕ) = (k : ℕ) := by simp [e]
    have hk_lt : (e (Sum.inl k) : ℕ) < min m n := hval ▸ k.isLt
    have hidx : (⟨(e (Sum.inl k) : ℕ), hk_lt⟩ : Fin (min m n)) = k := Fin.ext hval
    simp only [C, E, Matrix.of_apply, hk_lt, ↓reduceDIte, hidx]
  have hright : (∑ k : Fin (r - min m n), C i (e (Sum.inr k)) * E (e (Sum.inr k)) j) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hval : (e (Sum.inr k) : ℕ) = min m n + (k : ℕ) := by simp [e]
    have hk_ge : ¬ (e (Sum.inr k) : ℕ) < min m n := by omega
    simp only [C, E, Matrix.of_apply, hk_ge, ↓reduceDIte, zero_mul]
  rw [hleft, hright, add_zero, ← Matrix.mul_apply, hCE]

/-- Any matrix over a field with finite column index and `A.rank ≤ r` factors through `Fin r`. -/
theorem exists_matrix_factor_of_rank_le_fintype {F m n : Type*} [Field F]
    [Fintype n] {r : ℕ} (A : Matrix m n F) (hr : A.rank ≤ r) :
    ∃ (C : Matrix m (Fin r) F) (E : Matrix (Fin r) n F), C * E = A := by
  classical
  let V : Submodule F (m → F) := LinearMap.range A.toLin'
  have hV_finrank : Module.finrank F V = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_toLin']
  have hk : Module.finrank F V ≤ r := hV_finrank ▸ hr
  let k : ℕ := Module.finrank F V
  let b : Module.Basis (Fin k) F V := Module.finBasis F V
  let f₁ : (n → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun v i ↦
        if h : (i : ℕ) < k then
          b.repr ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩ ⟨i, h⟩
        else 0
      map_add' := fun u v ↦ by
        ext i
        have hsum : (⟨A.toLin' (u + v), LinearMap.mem_range_self A.toLin' (u + v)⟩ : V) =
            ⟨A.toLin' u, LinearMap.mem_range_self A.toLin' u⟩ +
              ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩ :=
          Subtype.ext (A.toLin'.map_add u v)
        simp only [Pi.add_apply]
        split_ifs with h
        · rw [hsum, map_add, Finsupp.coe_add, Pi.add_apply]
        · rw [add_zero]
      map_smul' := fun c v ↦ by
        ext i
        have hsmul : (⟨A.toLin' (c • v), LinearMap.mem_range_self A.toLin' (c • v)⟩ : V) =
            c • ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩ :=
          Subtype.ext (A.toLin'.map_smul c v)
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs with h
        · rw [hsmul, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        · rw [mul_zero] }
  let f₂ : (Fin r → F) →ₗ[F] (m → F) :=
    { toFun := fun y ↦ ∑ j : Fin k, y (Fin.castLE hk j) • (b j : m → F)
      map_add' := fun y z ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  have hcomp : f₂.comp f₁ = A.toLin' := by
    apply LinearMap.ext
    intro v
    apply funext
    intro s
    simp only [LinearMap.comp_apply, f₁, f₂, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ j : Fin k,
        (if h : ((Fin.castLE hk j : Fin r) : ℕ) < k then
          b.repr ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩ ⟨Fin.castLE hk j, h⟩
        else 0) • (b j : m → F) =
        b.repr ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩ j • (b j : m → F) := by
      intro j
      simp only [Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
    have hsum : (∑ j : Fin k,
        (if h : ((Fin.castLE hk j : Fin r) : ℕ) < k then
          b.repr ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩ ⟨Fin.castLE hk j, h⟩
        else 0) • (b j : m → F)) =
        ∑ j : Fin k,
          b.repr ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩ j • (b j : m → F) :=
      Finset.sum_congr rfl fun j _ ↦ hterm j
    rw [hsum]
    have hrepr :
        (∑ j : Fin k,
          b.repr ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩ j • b j : V) =
          ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩ :=
      b.sum_repr ⟨A.toLin' v, LinearMap.mem_range_self A.toLin' v⟩
    have hcoe := congrArg (fun x : V ↦ (x : m → F) s) hrepr
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.toLin'_apply] at hcoe ⊢
    exact hcoe
  refine ⟨LinearMap.toMatrix' f₂, LinearMap.toMatrix' f₁, ?_⟩
  rw [← LinearMap.toMatrix'_comp, hcomp, LinearMap.toMatrix'_toLin']

/-- Any `m × n` matrix over a field with `A.rank ≤ r` factors as `(m × r) * (r × n)`. -/
theorem exists_matrix_factor_of_rank_le {F : Type*} [Field F] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (hr : A.rank ≤ r) :
    ∃ (C : Matrix (Fin m) (Fin r) F) (E : Matrix (Fin r) (Fin n) F),
      C * E = A :=
  exists_matrix_factor_of_rank_le_fintype A hr

end MatrixFactorization

section LeftBlockElimination

/-- Left-multiplying `T.mulVec v` by `T⁻¹` recovers `v` whenever `IsUnit T.det`. -/
private lemma inv_mulVec_mulVec_of_isUnit_det {F : Type*} [CommRing F] {L : ℕ}
    {T : Matrix (Fin L) (Fin L) F} (hT : IsUnit T.det) (v : Fin L → F) :
    T⁻¹.mulVec (T.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul T hT, Matrix.one_mulVec]

/-- Existence of an invertible `L × L` row transformation `T` zeroing the bottom `L - n₁` rows
of `T * A₁` for any `A₁ : Matrix (Fin L) (Fin n₁) F` over a field `F`. -/
theorem exists_invertible_elim_left_block {F : Type*} [Field F] {L n₁ : ℕ}
    (A₁ : Matrix (Fin L) (Fin n₁) F) :
    ∃ T : Matrix (Fin L) (Fin L) F,
      IsUnit T.det ∧
      (∀ (i : Fin L), n₁ ≤ (i : ℕ) → ∀ (j : Fin n₁), (T * A₁) i j = 0) ∧
      (∀ (v : Fin L → F), T⁻¹.mulVec (T.mulVec v) = v) := by
  by_cases hn₁ : L ≤ n₁
  · have h1 : IsUnit (1 : Matrix (Fin L) (Fin L) F).det := by simp
    refine ⟨1, h1, ?_, fun v ↦ inv_mulVec_mulVec_of_isUnit_det h1 v⟩
    intro i hi
    exact absurd hi (by omega)
  · have hn₁_lt : n₁ ≤ L := Nat.le_of_not_ge hn₁
    let f : (Fin L → F) →ₗ[F] (Fin n₁ → F) := A₁.transpose.toLin'
    have hrank_null :
        Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f) = L := by
      have h := LinearMap.finrank_range_add_finrank_ker f
      rwa [Module.finrank_fin_fun] at h
    have hrange_le : Module.finrank F (LinearMap.range f) ≤ n₁ := by
      calc
        Module.finrank F (LinearMap.range f) ≤ Module.finrank F (Fin n₁ → F) :=
          Submodule.finrank_le _
        _ = n₁ := Module.finrank_fin_fun F
    have hker_ge : L - n₁ ≤ Module.finrank F (LinearMap.ker f) := by omega
    let K : Submodule F (Fin L → F) := LinearMap.ker f
    let bK : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
    let v : Fin (L - n₁) → (Fin L → F) := fun idx ↦ (bK (Fin.castLE hker_ge idx) : Fin L → F)
    have hv_indep : LinearIndependent F v := by
      have h1 : LinearIndependent F (fun idx : Fin (L - n₁) ↦ bK (Fin.castLE hker_ge idx)) :=
        bK.linearIndependent.comp (Fin.castLE hker_ge) (Fin.strictMono_castLE hker_ge).injective
      exact h1.map' K.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
    let B := Module.Basis.sumExtend hv_indep
    let extIdx := Module.Basis.sumExtendIndex hv_indep
    have hfin_sum : Finite (Fin (L - n₁) ⊕ extIdx) :=
      Module.Basis.finite_index_of_rank_lt_aleph0 B (Module.rank_lt_aleph0 F (Fin L → F))
    have hfin_ext : Finite extIdx :=
      Finite.of_injective (Sum.inr : extIdx → Fin (L - n₁) ⊕ extIdx) Sum.inr_injective
    let _ : Fintype extIdx := Fintype.ofFinite extIdx
    have hcard_sum : Fintype.card (Fin (L - n₁) ⊕ extIdx) = L := by
      have h := Module.finrank_eq_card_basis B
      rw [Module.finrank_fin_fun] at h
      exact h.symm
    have hcard_ext : Fintype.card extIdx = n₁ := by
      rw [Fintype.card_sum, Fintype.card_fin] at hcard_sum
      omega
    let eExt : Fin n₁ ≃ extIdx :=
      (finCongr hcard_ext.symm).trans (Fintype.equivFin extIdx).symm
    have hL : n₁ + (L - n₁) = L := Nat.add_sub_of_le hn₁_lt
    let σ : Fin L ≃ Fin (L - n₁) ⊕ extIdx :=
      (finCongr hL.symm).trans
        (finSumFinEquiv.symm.trans
          ((Equiv.sumComm (Fin n₁) (Fin (L - n₁))).trans
            (Equiv.sumCongr (Equiv.refl (Fin (L - n₁))) eExt)))
    let T : Matrix (Fin L) (Fin L) F := Matrix.of fun i j ↦ B (σ i) j
    have hT_row : T.row = ⇑(B.reindex σ.symm) := by
      ext i j
      simp [T, Matrix.row_apply]
    have hT_det : IsUnit T.det := by
      rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit, hT_row]
      exact (B.reindex σ.symm).linearIndependent
    refine ⟨T, hT_det, ?_, fun w ↦ inv_mulVec_mulVec_of_isUnit_det hT_det w⟩
    intro i hi j
    have hi_sub : (i : ℕ) - n₁ < L - n₁ := by omega
    have hcast : finCongr hL.symm i = Fin.natAdd n₁ ⟨(i : ℕ) - n₁, hi_sub⟩ := by
      ext
      simp only [finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      omega
    have hσ : σ i = Sum.inl ⟨(i : ℕ) - n₁, hi_sub⟩ := by
      simp only [σ, Equiv.trans_apply, hcast, finSumFinEquiv_symm_apply_natAdd,
        Equiv.sumComm_apply, Sum.swap_inr, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply]
    have hrow_eq : T.row i = v ⟨(i : ℕ) - n₁, hi_sub⟩ := by
      ext k
      simp only [T, Matrix.row_apply, Matrix.of_apply, hσ, B]
      change (Module.Basis.sumExtend hv_indep (Sum.inl ⟨(i : ℕ) - n₁, hi_sub⟩)) k = _
      rw [Module.Basis.sumExtend_apply_inl]
    have hmem : T.row i ∈ K := by
      rw [hrow_eq]
      exact (bK (Fin.castLE hker_ge ⟨(i : ℕ) - n₁, hi_sub⟩)).property
    have hf0 : f (T.row i) j = 0 := by
      have := LinearMap.mem_ker.mp hmem
      exact congr_fun this j
    calc
      (T * A₁) i j = ∑ k : Fin L, T i k * A₁ k j := Matrix.mul_apply ..
      _ = ∑ k : Fin L, A₁.transpose j k * T.row i k := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Matrix.transpose_apply, Matrix.row_apply, mul_comm]
      _ = (A₁.transpose.mulVec (T.row i)) j := rfl
      _ = f (T.row i) j := rfl
      _ = 0 := hf0

/-- On rows `i ≥ n₁` where `T * A₁` vanishes, `T.mulVec (A₁.mulVec v₁ + A₂.mulVec v₂)` depends
only on `(T * A₂).mulVec v₂`. -/
theorem elim_left_block_sum_eq_right {F : Type*} [CommRing F] {L n₁ n₂ : ℕ}
    {A₁ : Matrix (Fin L) (Fin n₁) F} {A₂ : Matrix (Fin L) (Fin n₂) F}
    {T : Matrix (Fin L) (Fin L) F}
    (hzero : ∀ (i : Fin L), n₁ ≤ (i : ℕ) → ∀ (j : Fin n₁), (T * A₁) i j = 0)
    (v₁ : Fin n₁ → F) (v₂ : Fin n₂ → F) {i : Fin L} (hi : n₁ ≤ (i : ℕ)) :
    (T.mulVec (A₁.mulVec v₁ + A₂.mulVec v₂)) i = ((T * A₂).mulVec v₂) i := by
  rw [Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have h1 : ((T * A₁).mulVec v₁) i = 0 := by
    change ∑ j : Fin n₁, (T * A₁) i j * v₁ j = 0
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hzero i hi j, zero_mul]
  rw [h1, zero_add]

end LeftBlockElimination

section MinrankScheme

/-- Stacked matrix `[D_1 + T_1 P_1; ...; D_K + T_K P_K]` appearing in the minrank bound
(Remark 2, eq. `(16)`). -/
@[expose] def minrankStackedMatrix {K F_len L M : ℕ} {F : Type*} [Semiring F]
    (P : Fin K → Matrix (Fin M) (Fin F_len) F)
    (T : (Fin K → Matrix (Fin L) (Fin F_len) F) → Fin K → Matrix (Fin L) (Fin M) F)
    (D : Fin K → Matrix (Fin L) (Fin F_len) F) :
    Matrix (Fin K × Fin L) (Fin F_len) F :=
  Matrix.of fun kl j ↦ (D kl.1 + (T D kl.1) * (P kl.1)) kl.2 j

/-- Definitional unfolding of `minrankStackedMatrix`. -/
lemma minrankStackedMatrix_def {K F_len L M : ℕ} {F : Type*} [Semiring F]
    (P : Fin K → Matrix (Fin M) (Fin F_len) F)
    (T : (Fin K → Matrix (Fin L) (Fin F_len) F) → Fin K → Matrix (Fin L) (Fin M) F)
    (D : Fin K → Matrix (Fin L) (Fin F_len) F) :
    minrankStackedMatrix P T D =
      Matrix.of fun kl j ↦ (D kl.1 + (T D kl.1) * (P kl.1)) kl.2 j :=
  rfl

/-- Entrywise evaluation of `minrankStackedMatrix`. -/
@[simp]
lemma minrankStackedMatrix_apply {K F_len L M : ℕ} {F : Type*} [Semiring F]
    (P : Fin K → Matrix (Fin M) (Fin F_len) F)
    (T : (Fin K → Matrix (Fin L) (Fin F_len) F) → Fin K → Matrix (Fin L) (Fin M) F)
    (D : Fin K → Matrix (Fin L) (Fin F_len) F) (kl : Fin K × Fin L) (j : Fin F_len) :
    minrankStackedMatrix P T D kl j = (D kl.1 + (T D kl.1) * (P kl.1)) kl.2 j :=
  rfl

/-- Remark 2 (Minrank achievability): if linear placement matrices `P_k` and linear combining
matrices `T_k(D)` satisfy `rank [D_k + T_k(D) P_k]_{k} ≤ R` for all demands `D`, then `(M, R)`
is achievable over `F`. -/
theorem minrank_scheme_achievable {K F_len L M R : ℕ} {F : Type*} [Field F]
    (P : Fin K → Matrix (Fin M) (Fin F_len) F)
    (T : (Fin K → Matrix (Fin L) (Fin F_len) F) → Fin K → Matrix (Fin L) (Fin M) F)
    (hrank : ∀ D, (minrankStackedMatrix P T D).rank ≤ R) :
    IsAchievable K F_len L M R F := by
  classical
  have hfac : ∀ D : Fin K → Matrix (Fin L) (Fin F_len) F,
      ∃ (C : Matrix (Fin K × Fin L) (Fin R) F) (E : Matrix (Fin R) (Fin F_len) F),
        C * E = minrankStackedMatrix P T D :=
    fun D ↦ exists_matrix_factor_of_rank_le_fintype (minrankStackedMatrix P T D) (hrank D)
  let C : (Fin K → Matrix (Fin L) (Fin F_len) F) → Matrix (Fin K × Fin L) (Fin R) F :=
    fun D ↦ (hfac D).choose
  let E : (Fin K → Matrix (Fin L) (Fin F_len) F) → Matrix (Fin R) (Fin F_len) F :=
    fun D ↦ (hfac D).choose_spec.choose
  have hCE : ∀ D, C D * E D = minrankStackedMatrix P T D :=
    fun D ↦ (hfac D).choose_spec.choose_spec
  refine ⟨{
    place := fun k w ↦ (P k).mulVec w
    encode := fun D w ↦ (E D).mulVec w
    decode := fun k D z x ↦ (fun l : Fin L ↦ ((C D).mulVec x) (k, l)) - (T D k).mulVec z
  }, ?_⟩
  intro D w k
  ext l
  simp only [Pi.sub_apply]
  have h1 : ((C D).mulVec ((E D).mulVec w)) (k, l) =
      ((minrankStackedMatrix P T D).mulVec w) (k, l) := by
    rw [Matrix.mulVec_mulVec, hCE D]
  have h2 : ((minrankStackedMatrix P T D).mulVec w) (k, l) =
      (D k).mulVec w l + ((T D k).mulVec ((P k).mulVec w)) l := by
    calc
      ((minrankStackedMatrix P T D).mulVec w) (k, l)
        = ∑ j : Fin F_len, minrankStackedMatrix P T D (k, l) j * w j := rfl
      _ = ∑ j : Fin F_len, (D k + T D k * P k) l j * w j := by simp
      _ = ((D k + T D k * P k).mulVec w) l := rfl
      _ = ((D k).mulVec w + (T D k * P k).mulVec w) l := by rw [Matrix.add_mulVec]
      _ = (D k).mulVec w l + ((T D k).mulVec ((P k).mulVec w)) l := by
            rw [Pi.add_apply, Matrix.mulVec_mulVec]
  rw [h1, h2, add_sub_cancel_right]

/-- Quantifier-switched minrank achievability matching `min_P max_D min_T` in eq. `(16)`. -/
theorem minrank_scheme_achievable_exists {K F_len L M R : ℕ} {F : Type*} [Field F]
    (P : Fin K → Matrix (Fin M) (Fin F_len) F)
    (hrank : ∀ D : Fin K → Matrix (Fin L) (Fin F_len) F,
      ∃ T_D : Fin K → Matrix (Fin L) (Fin M) F,
        (minrankStackedMatrix P (fun _ ↦ T_D) D).rank ≤ R) :
    IsAchievable K F_len L M R F := by
  classical
  let T : (Fin K → Matrix (Fin L) (Fin F_len) F) → Fin K → Matrix (Fin L) (Fin M) F :=
    fun D ↦ (hrank D).choose
  refine minrank_scheme_achievable P T fun D ↦ ?_
  have heq : minrankStackedMatrix P T D = minrankStackedMatrix P (fun _ ↦ (hrank D).choose) D := by
    ext kl j
    simp [T]
  rw [heq]
  exact (hrank D).choose_spec

end MinrankScheme

section BaselineScheme

/-- Monotonicity of uncoded achievability in the downlink load `R`. -/
theorem isUncodedAchievable_mono_load {K F_len L M R R' : ℕ} {F : Type*} [Semiring F]
    (hR : R ≤ R') (h : IsUncodedAchievable K F_len L M R F) :
    IsUncodedAchievable K F_len L M R' F := by
  rcases h with ⟨c, ⟨idx, hunc⟩, hdec⟩
  refine ⟨{
    place := c.place
    encode := fun D w r' ↦ if hr : (r' : ℕ) < R then c.encode D w ⟨r', hr⟩ else 0
    decode := fun k D z x' ↦ c.decode k D z (fun r ↦ x' (Fin.castLE hR r))
  }, ⟨idx, hunc⟩, ?_⟩
  intro D w k
  have hx : (fun r : Fin R ↦
      if hr : ((Fin.castLE hR r : Fin R') : ℕ) < R then
        c.encode D w ⟨Fin.castLE hR r, hr⟩
      else 0) = c.encode D w := by
    ext r
    simp [r.isLt]
  simpa [hx] using hdec D w k

/-- Coded unicast delivery achieves load `K * L` without any cache size restriction. -/
theorem baseline_achievable_unicast_coded (K F_len L M : ℕ) (F : Type*) [Semiring F] :
    IsAchievable K F_len L M (K * L) F := by
  refine ⟨{
    place := fun _ _ _ ↦ 0
    encode := fun D w idx ↦
      let p := finProdFinEquiv.symm idx
      (D p.1).mulVec w p.2
    decode := fun k _ _ x l ↦ x (finProdFinEquiv (k, l))
  }, ?_⟩
  intro D w k
  ext l
  simp

/-- Uncoded unicast delivery achieves `(M, K * L)` whenever `0 < F_len`. -/
theorem baseline_achievable_unicast_of_pos {K F_len L M : ℕ} {F : Type*} [Semiring F]
    (hF : 0 < F_len) :
    IsUncodedAchievable K F_len L M (K * L) F := by
  let idx : Fin K → Fin M → Fin F_len := fun _ _ ↦ ⟨0, hF⟩
  refine ⟨{
    place := fun k w m ↦ w (idx k m)
    encode := fun D w r ↦
      let p := finProdFinEquiv.symm r
      (D p.1).mulVec w p.2
    decode := fun k _ _ x l ↦ x (finProdFinEquiv (k, l))
  }, ⟨idx, fun _ _ _ ↦ rfl⟩, ?_⟩
  intro D w k
  ext l
  simp

/-- Remark 3 (first bullet): uncoded unicast achieves `(M, K * L)` for `M ≤ F_len`. -/
theorem baseline_achievable_unicast {K F_len L M : ℕ} {F : Type*} [Semiring F]
    (hM : M ≤ F_len) :
    IsUncodedAchievable K F_len L M (K * L) F := by
  let idx : Fin K → Fin M → Fin F_len := fun _ m ↦ Fin.castLE hM m
  refine ⟨{
    place := fun k w m ↦ w (idx k m)
    encode := fun D w r ↦
      let p := finProdFinEquiv.symm r
      (D p.1).mulVec w p.2
    decode := fun k _ _ x l ↦ x (finProdFinEquiv (k, l))
  }, ⟨idx, fun _ _ _ ↦ rfl⟩, ?_⟩
  intro D w k
  ext l
  simp

/-- Remark 3 (second bullet): caching the first `M` symbols and transmitting the remaining
`F_len - M` symbols achieves `(M, F_len - M)` whenever `M ≤ F_len`. -/
theorem baseline_achievable_all_symbols {K F_len L M : ℕ} {F : Type*} [Semiring F]
    (hM : M ≤ F_len) :
    IsUncodedAchievable K F_len L M (F_len - M) F := by
  let idx : Fin K → Fin M → Fin F_len := fun _ m ↦ Fin.castLE hM m
  refine ⟨{
    place := fun k w m ↦ w (idx k m)
    encode := fun _ w r ↦ w ⟨M + (r : ℕ), by omega⟩
    decode := fun k D z x ↦
      (D k).mulVec fun j : Fin F_len ↦
        if hj : (j : ℕ) < M then z ⟨j, hj⟩ else x ⟨(j : ℕ) - M, by omega⟩
  }, ⟨idx, fun _ _ _ ↦ rfl⟩, ?_⟩
  intro D w k
  have hw : (fun j : Fin F_len ↦
      if hj : (j : ℕ) < M then w (idx k ⟨j, hj⟩) else w ⟨M + ((j : ℕ) - M), by omega⟩) = w := by
    ext j
    split_ifs with hj
    · congr 1
    · congr 1
      ext
      dsimp only
      omega
  dsimp only
  rw [hw]

/-- Remark 3 (finite-length baseline): `baselineLoad K F_len L M = min (K * L) (F_len - M)` is
uncoded-achievable whenever `M ≤ F_len`. -/
theorem baseline_achievable {K F_len L M : ℕ} {F : Type*} [Semiring F]
    (hM : M ≤ F_len) :
    IsUncodedAchievable K F_len L M (baselineLoad K F_len L M) F := by
  rw [baselineLoad_def]
  rcases le_total (K * L) (F_len - M) with h | h
  · rw [min_eq_left h]
    exact baseline_achievable_unicast hM
  · rw [min_eq_right h]
    exact baseline_achievable_all_symbols hM

/-- Remark 3 (rational exact normalized baseline): for rational `(μ, λ)` with `0 ≤ μ ≤ 1` and
`0 ≤ λ`, `normalizedBaselineLoad K μ λ = min (K * λ) (1 - μ)` is normalized-achievable. -/
theorem normalized_baseline_achievable_rat {K : ℕ} {μ lam : ℚ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlam : 0 ≤ lam)
    {F : Type*} [Semiring F] :
    IsNormalizedAchievable K (μ : ℝ) (lam : ℝ)
      (normalizedBaselineLoad K (μ : ℝ) (lam : ℝ)) F := by
  let μ' : ℚ≥0 := ⟨μ, hμ0⟩
  let lam' : ℚ≥0 := ⟨lam, hlam⟩
  let F_len : ℕ := μ'.den * lam'.den
  have hμ'_pos : 0 < μ'.den := μ'.den_pos
  have hlam'_pos : 0 < lam'.den := lam'.den_pos
  have hF_pos : 0 < F_len := Nat.mul_pos hμ'_pos hlam'_pos
  let M : ℕ := μ'.num * lam'.den
  let L : ℕ := lam'.num * μ'.den
  have hM_rat : (M : ℚ) = μ * (F_len : ℚ) := by
    have h1 : (μ' : ℚ≥0) * (μ'.den : ℚ≥0) = (μ'.num : ℚ≥0) := NNRat.mul_den_eq_num μ'
    have h2 : ((μ' : ℚ≥0) : ℚ) * (μ'.den : ℚ) = (μ'.num : ℚ) := by exact_mod_cast h1
    have h2' : μ * (μ'.den : ℚ) = (μ'.num : ℚ) := by simpa [μ'] using h2
    dsimp [M, F_len]
    push_cast
    calc
      (μ'.num : ℚ) * (lam'.den : ℚ) = (μ * (μ'.den : ℚ)) * (lam'.den : ℚ) := by rw [h2']
      _ = μ * ((μ'.den : ℚ) * (lam'.den : ℚ)) := by ring
  have hL_rat : (L : ℚ) = lam * (F_len : ℚ) := by
    have h1 : (lam' : ℚ≥0) * (lam'.den : ℚ≥0) = (lam'.num : ℚ≥0) := NNRat.mul_den_eq_num lam'
    have h2 : ((lam' : ℚ≥0) : ℚ) * (lam'.den : ℚ) = (lam'.num : ℚ) := by exact_mod_cast h1
    have h2' : lam * (lam'.den : ℚ) = (lam'.num : ℚ) := by simpa [lam'] using h2
    dsimp [L, F_len]
    push_cast
    calc
      (lam'.num : ℚ) * (μ'.den : ℚ) = (lam * (lam'.den : ℚ)) * (μ'.den : ℚ) := by rw [h2']
      _ = lam * ((μ'.den : ℚ) * (lam'.den : ℚ)) := by ring
  have hM_real : (M : ℝ) = (μ : ℝ) * (F_len : ℝ) := by exact_mod_cast hM_rat
  have hL_real : (L : ℝ) = (lam : ℝ) * (F_len : ℝ) := by exact_mod_cast hL_rat
  have hM_le : M ≤ F_len := by
    have hMq : (M : ℚ) ≤ (F_len : ℚ) := by
      rw [hM_rat]
      nlinarith [show (0 : ℚ) ≤ (F_len : ℚ) from Nat.cast_nonneg F_len]
    exact_mod_cast hMq
  let R : ℕ := baselineLoad K F_len L M
  have hR_real : (R : ℝ) = normalizedBaselineLoad K (μ : ℝ) (lam : ℝ) * (F_len : ℝ) := by
    dsimp [R]
    rw [baselineLoad_def, normalizedBaselineLoad_def]
    have hF_nonneg : (0 : ℝ) ≤ (F_len : ℝ) := Nat.cast_nonneg F_len
    rw [min_mul_of_nonneg ((K : ℝ) * (lam : ℝ)) (1 - (μ : ℝ)) hF_nonneg]
    have hsub : ((F_len - M : ℕ) : ℝ) = (1 - (μ : ℝ)) * (F_len : ℝ) := by
      rw [Nat.cast_sub hM_le, hM_real]
      ring
    have hmul : ((K * L : ℕ) : ℝ) = (K : ℝ) * (lam : ℝ) * (F_len : ℝ) := by
      push_cast
      rw [hL_real]
      ring
    rw [Nat.cast_min, hmul, hsub]
  exact ⟨F_len, M, L, R, hF_pos, hM_real, hL_real, hR_real, baseline_achievable hM_le⟩

/-- Remark 3 (asymptotic real normalized baseline): for any real `(μ, λ)` with `0 ≤ μ ≤ 1` and
`0 ≤ λ`, `normalizedBaselineLoad K μ λ = min (K * λ) (1 - μ)` is asymptotically
normalized-achievable over any semiring `F`. -/
theorem normalized_baseline_achievable {K : ℕ} {μ lam : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hlam : 0 ≤ lam)
    {F : Type*} [Semiring F] :
    IsAsymptoticNormalizedAchievable K μ lam (normalizedBaselineLoad K μ lam) F := by
  intro ε hε
  obtain ⟨F_len, hF_gt⟩ := exists_nat_gt ((max (1 : ℝ) (K : ℝ)) / ε)
  have hmax_pos : (0 : ℝ) < max (1 : ℝ) (K : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiv_pos : (0 : ℝ) < (max (1 : ℝ) (K : ℝ)) / ε := div_pos hmax_pos hε
  have hF_real_pos : (0 : ℝ) < (F_len : ℝ) := lt_trans hdiv_pos hF_gt
  have hF_pos : 0 < F_len := Nat.cast_pos.mp hF_real_pos
  have hF_nonneg : (0 : ℝ) ≤ (F_len : ℝ) := le_of_lt hF_real_pos
  have h_epsF : max (1 : ℝ) (K : ℝ) ≤ ε * (F_len : ℝ) := by
    have h := (div_lt_iff₀ hε).mp hF_gt
    rw [mul_comm] at h
    exact le_of_lt h
  have h_one_epsF : (1 : ℝ) ≤ ε * (F_len : ℝ) := le_trans (le_max_left _ _) h_epsF
  have h_K_epsF : (K : ℝ) ≤ ε * (F_len : ℝ) := le_trans (le_max_right _ _) h_epsF
  let M : ℕ := Nat.floor (μ * (F_len : ℝ))
  let L : ℕ := Nat.ceil (lam * (F_len : ℝ))
  let R : ℕ := baselineLoad K F_len L M
  have hM_le_real : (M : ℝ) ≤ μ * (F_len : ℝ) :=
    Nat.floor_le (mul_nonneg hμ0 hF_nonneg)
  have hM_gt_real : μ * (F_len : ℝ) < (M : ℝ) + 1 :=
    Nat.lt_floor_add_one (μ * (F_len : ℝ))
  have hM_le : M ≤ F_len := by
    have h1 : (M : ℝ) ≤ (F_len : ℝ) := by nlinarith
    exact_mod_cast h1
  have hL_ge_real : lam * (F_len : ℝ) ≤ (L : ℝ) :=
    Nat.le_ceil (lam * (F_len : ℝ))
  have hL_lt_real : (L : ℝ) < lam * (F_len : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hlam hF_nonneg)
  have hKL_bound : ((K * L : ℕ) : ℝ) ≤ ((K : ℝ) * lam + ε) * (F_len : ℝ) := by
    push_cast
    have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have h1 : (K : ℝ) * (L : ℝ) ≤ (K : ℝ) * (lam * (F_len : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (le_of_lt hL_lt_real) hK_nonneg
    nlinarith
  have hFM_bound : ((F_len - M : ℕ) : ℝ) ≤ (1 - μ + ε) * (F_len : ℝ) := by
    rw [Nat.cast_sub hM_le]
    nlinarith
  have hR_bound : (R : ℝ) ≤ (normalizedBaselineLoad K μ lam + ε) * (F_len : ℝ) := by
    dsimp [R]
    rw [baselineLoad_def, normalizedBaselineLoad_def, Nat.cast_min]
    have hmin_bound : min ((K * L : ℕ) : ℝ) ((F_len - M : ℕ) : ℝ) ≤
        min (((K : ℝ) * lam + ε) * (F_len : ℝ)) ((1 - μ + ε) * (F_len : ℝ)) :=
      min_le_min hKL_bound hFM_bound
    have hmin_eq : min (((K : ℝ) * lam + ε) * (F_len : ℝ)) ((1 - μ + ε) * (F_len : ℝ)) =
        (min ((K : ℝ) * lam) (1 - μ) + ε) * (F_len : ℝ) := by
      rw [← min_mul_of_nonneg ((K : ℝ) * lam + ε) (1 - μ + ε) hF_nonneg]
      rw [min_add_add_right]
    exact hmin_bound.trans_eq hmin_eq
  exact ⟨F_len, M, L, R, hF_pos, hM_le_real, hL_ge_real, hR_bound, baseline_achievable hM_le⟩

end BaselineScheme

end Papers.arxiv_2012_14394
