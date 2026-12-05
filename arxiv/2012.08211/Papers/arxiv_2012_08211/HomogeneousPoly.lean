module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Wright, "The H and J functionals in
   the theory of complete exponential sums", arXiv:2012.08211v1, https://arxiv.org/abs/2012.08211v1.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.MvPolynomial.HasseDeriv.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.PadicValNat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.MvPolynomial.Homogeneous
/-! # Homogeneous Polynomial Bases, Directional Hasse Derivatives, and `SL_n(ℤ)` Slices
Formalizes Section 3 (Lemma 3.1, eq. (12)) and Section 9 (matrix $M$ and universal coefficient
bounds) of `arXiv:2012.08211v1` under standard Lean axioms. -/
public section
noncomputable section
namespace Papers.arxiv_2012_08211
open scoped Polynomial
open MvPolynomial

/-! ### Multi-indices of fixed degree and directional power polynomials -/
section DirPowPoly
/-- The finite set of multi-indices `α : Fin n →₀ ℕ` of total degree `k`. -/
def degFinset (n k : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Finset.piAntidiag Finset.univ k).map Finsupp.equivFunOnFinite.symm.toEmbedding
theorem degFinset_def (n k : ℕ) : degFinset n k =
    (Finset.piAntidiag Finset.univ k).map Finsupp.equivFunOnFinite.symm.toEmbedding := by rfl
@[simp, grind =]
theorem mem_degFinset {n k : ℕ} {α : Fin n →₀ ℕ} :
    α ∈ degFinset n k ↔ α.sum (fun _ e ↦ e) = k := by
  rw [degFinset_def, Finset.mem_map]
  exact ⟨fun ⟨_, hf, h⟩ ↦ h ▸ by
      simpa [Finsupp.equivFunOnFinite_symm_sum] using (Finset.mem_piAntidiag.mp hf).1,
    fun h ↦ ⟨Finsupp.equivFunOnFinite α, Finset.mem_piAntidiag.mpr
      ⟨by simpa [Finsupp.sum_fintype] using h, fun _ _ ↦ Finset.mem_univ _⟩,
      Finsupp.equivFunOnFinite.symm_apply_apply α⟩⟩
/-- The directional power polynomial $(\sum_i u_i X_i)^k \in K[X_0, \dots, X_{n-1}]$. -/
def dirPowPoly (K : Type*) [CommSemiring K] {n : ℕ} (u : Fin n → K) (k : ℕ) :
    MvPolynomial (Fin n) K := (∑ i : Fin n, C (u i) * X i) ^ k
theorem dirPowPoly_def (K : Type*) [CommSemiring K] {n : ℕ} (u : Fin n → K) (k : ℕ) :
    dirPowPoly K u k = (∑ i : Fin n, C (u i) * X i) ^ k := by rfl
@[simp, grind =]
theorem eval_dirPowPoly {K : Type*} [CommSemiring K] {n : ℕ} (u z : Fin n → K) (k : ℕ) :
    (dirPowPoly K u k).eval z = (∑ i : Fin n, u i * z i) ^ k := by simp [dirPowPoly_def]
theorem dirPowPoly_map {K S : Type*} [CommSemiring K] [CommSemiring S] (f : K →+* S) {n : ℕ}
    (u : Fin n → K) (k : ℕ) : map f (dirPowPoly K u k) = dirPowPoly S (fun i ↦ f (u i)) k := by
  simp [dirPowPoly_def, map_pow, map_sum, map_mul]
theorem dirPowPoly_isHomogeneous (K : Type*) [CommSemiring K] {n : ℕ} (u : Fin n → K) (k : ℕ) :
    (dirPowPoly K u k).IsHomogeneous k := by
  rw [dirPowPoly_def]
  simpa using (IsHomogeneous.sum Finset.univ _ 1 fun i _ ↦ isHomogeneous_C_mul_X (u i) i).pow k
theorem dirPowPoly_mem_homogeneousSubmodule (K : Type*) [CommSemiring K] {n : ℕ}
    (u : Fin n → K) (k : ℕ) : dirPowPoly K u k ∈ homogeneousSubmodule (Fin n) K k :=
  (mem_homogeneousSubmodule _ _).mpr (dirPowPoly_isHomogeneous K u k)
private def dirPowSub (K : Type*) [CommSemiring K] {n : ℕ} (u : Fin n → K) (k : ℕ) :
    homogeneousSubmodule (Fin n) K k := ⟨dirPowPoly K u k, dirPowPoly_mem_homogeneousSubmodule ..⟩
private lemma sub_val_sum {K ι : Type*} [CommSemiring K] {n k : ℕ} (s : Finset ι)
    (f : ι → homogeneousSubmodule (Fin n) K k) : (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 :=
  map_sum (Submodule.subtype _) f s
private lemma multinomial_pos' {n : ℕ} (α : Fin n →₀ ℕ) : 0 < α.multinomial := by
  rw [Finsupp.multinomial_eq]; exact Nat.multinomial_pos _ _
private lemma aeval_comp_algHom {R S T σ : Type*} [CommSemiring R] [CommSemiring S]
    [CommSemiring T] [Algebra R S] [Algebra R T] (φ : S →ₐ[R] T) (f : σ → S)
    (P : MvPolynomial σ R) : φ (aeval f P) = aeval (fun i ↦ φ (f i)) P :=
  DFunLike.congr_fun
    (MvPolynomial.algHom_ext (f := φ.comp (aeval f)) (g := aeval (fun i ↦ φ (f i)))
      fun _ ↦ by simp) P
private lemma dirPowPoly_eq_sum_monomial (K : Type*) [CommSemiring K] {n : ℕ}
    (u : Fin n → K) (k : ℕ) : dirPowPoly K u k = ∑ α ∈ degFinset n k,
      monomial α ((α.multinomial : K) * ∏ i : Fin n, u i ^ α i) := by
  rw [dirPowPoly_def, Finset.sum_pow_eq_sum_piAntidiag, degFinset_def, Finset.sum_map]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; dsimp only [Equiv.coe_toEmbedding]
  set α := Finsupp.equivFunOnFinite.symm f
  rw [show (Nat.multinomial Finset.univ f : MvPolynomial (Fin n) K) = C (α.multinomial : K) by
      rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _), map_natCast,
        Nat.multinomial_congr fun i _ ↦ (Finsupp.coe_equivFunOnFinite_symm f ▸ rfl : f i = α i)],
    show ∏ i : Fin n, (C (u i) * X i) ^ f i = monomial α (∏ i : Fin n, u i ^ α i) by
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by simp [α, mul_pow, map_pow], C_mul_monomial]
private def monHom (K : Type*) [CommSemiring K] {n k : ℕ} (α : degFinset n k) :
    homogeneousSubmodule (Fin n) K k :=
  ⟨monomial α.1 1, (mem_homogeneousSubmodule _ _).mpr
    (isHomogeneous_monomial 1 ((Finsupp.degree_apply _).trans (mem_degFinset.mp α.2)))⟩
private def monomialHomBasis (K : Type*) [Field K] (n k : ℕ) :
    Module.Basis (degFinset n k) K (homogeneousSubmodule (Fin n) K k) :=
  Module.Basis.mk (v := monHom K)
    (Fintype.linearIndependent_iff.mpr fun c hc α ↦ by
      have h0 := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff α.1)
        (by simpa [sub_val_sum, monHom] using congrArg Subtype.val hc)
      simpa [coeff_sum, coeff_smul, coeff_monomial] using h0)
    (fun ⟨P, hP⟩ _ ↦ by
      have hsub : P.support ⊆ degFinset n k := fun α hα ↦ mem_degFinset.mpr <| by_contra fun hne ↦
        (mem_support_iff.mp hα) (((mem_homogeneousSubmodule _ _).mp hP).coeff_eq_zero hne)
      rw [show (⟨P, hP⟩ : homogeneousSubmodule (Fin n) K k) =
          ∑ α : degFinset n k, P.coeff α.1 • monHom K α by
        apply Subtype.ext; rw [sub_val_sum]; dsimp only; conv_lhs => rw [P.as_sum]
        rw [Finset.sum_subset hsub (fun _ _ h ↦ by simp [notMem_support_iff.mp h]),
          ← Finset.sum_attach (degFinset n k)]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [monHom, smul_monomial]]
      exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))
private lemma eq_zero_of_isHomogeneous_eval_int_first_one {n k : ℕ} (hn : 0 < n)
    {P : MvPolynomial (Fin n) ℚ} (hP : P.IsHomogeneous k)
    (heval : ∀ u : Fin n → ℤ, u ⟨0, hn⟩ = 1 → P.eval (fun i ↦ (u i : ℚ)) = 0) : P = 0 := by
  let ι := {i : Fin n // i ≠ ⟨0, hn⟩}
  let e : Fin n → MvPolynomial ι ℚ := fun i ↦ if h : i = ⟨0, hn⟩ then 1 else X ⟨i, h⟩
  have hQ0 : aeval e P = 0 := funext_set (fun _ : ι ↦ Set.range ((↑) : ℤ → ℚ))
    (fun _ ↦ Set.infinite_range_of_injective Int.cast_injective) fun y hy ↦ by
    choose m hm using fun j : ι ↦ hy j (Set.mem_univ j)
    let u : Fin n → ℤ := fun i ↦ if h : i = ⟨0, hn⟩ then 1 else m ⟨i, h⟩
    rw [← aeval_eq_eval, aeval_comp_algHom, aeval_eq_eval, map_zero,
      show (fun i ↦ aeval y (e i)) = fun i ↦ (u i : ℚ) from
        funext fun i ↦ by by_cases hi : i = ⟨0, hn⟩ <;> simp [e, u, hi, hm]]
    exact heval u (by simp [u])
  refine funext_set (fun i : Fin n ↦ if i = ⟨0, hn⟩ then Set.univ \ {0} else Set.univ)
    (fun _ ↦ by split_ifs <;> [exact Set.infinite_univ.sdiff (Set.finite_singleton 0);
      exact Set.infinite_univ]) fun v hv ↦ ?_
  have hv0 : v ⟨0, hn⟩ ≠ 0 := by simpa using hv ⟨0, hn⟩ (Set.mem_univ _)
  let w : ι → ℚ := fun j ↦ (v ⟨0, hn⟩)⁻¹ * v j.1
  have h1 : P.eval (fun i ↦ (v ⟨0, hn⟩)⁻¹ * v i) = 0 := by
    have h0 := congrArg (aeval w) hQ0
    rwa [aeval_comp_algHom, aeval_eq_eval, map_zero, show (fun i ↦ aeval w (e i)) =
      fun i ↦ (v ⟨0, hn⟩)⁻¹ * v i from funext fun i ↦ by
        by_cases hi : i = ⟨0, hn⟩ <;> simp [e, w, hi, inv_mul_cancel₀ hv0]] at h0
  rw [show v = v ⟨0, hn⟩ • fun i ↦ (v ⟨0, hn⟩)⁻¹ * v i from
    funext fun i ↦ (mul_inv_cancel_left₀ hv0 (v i)).symm, hP.eval_smul, h1, mul_zero, map_zero]
private lemma span_int_unit_dirPow_eq_top {n k : ℕ} (hn : 0 < n) :
    Submodule.span ℚ (Set.range fun u : {u : Fin n → ℤ // u ⟨0, hn⟩ = 1} ↦
      dirPowSub ℚ (fun i ↦ (u.1 i : ℚ)) k) = ⊤ := by
  by_contra hne
  obtain ⟨Λ, hΛ_ne, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
  let c : (Fin n →₀ ℕ) → ℚ := fun α ↦ if h : α ∈ degFinset n k then Λ (monHom ℚ ⟨α, h⟩) else 0
  let P : MvPolynomial (Fin n) ℚ :=
    ∑ α ∈ degFinset n k, monomial α ((α.multinomial : ℚ) * c α)
  have hP0 : P = 0 := eq_zero_of_isHomogeneous_eval_int_first_one hn
    (IsHomogeneous.sum _ _ k fun _ hα ↦ isHomogeneous_monomial _
      ((Finsupp.degree_apply _).trans (mem_degFinset.mp hα))) fun u hu0 ↦ by
    have hmem : Λ (dirPowSub ℚ (fun i ↦ (u i : ℚ)) k) = 0 :=
      LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨⟨u, hu0⟩, rfl⟩))
    rw [show dirPowSub ℚ (fun i ↦ (u i : ℚ)) k = ∑ α : degFinset n k,
        ((α.1.multinomial : ℚ) * ∏ i : Fin n, (u i : ℚ) ^ α.1 i) • monHom ℚ α by
      apply Subtype.ext; rw [sub_val_sum]; dsimp only [dirPowSub]
      rw [dirPowPoly_eq_sum_monomial, ← Finset.sum_attach (degFinset n k)]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [monHom, smul_monomial], map_sum] at hmem
    rw [show P.eval (fun i ↦ (u i : ℚ)) = ∑ α : degFinset n k,
        ((α.1.multinomial : ℚ) * ∏ i : Fin n, (u i : ℚ) ^ α.1 i) * c α.1 by
      simp only [P, map_sum, eval_monomial, ← Finset.sum_attach (degFinset n k)]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]; ring, ← hmem]
    exact Finset.sum_congr rfl fun α _ ↦ by simp only [c, α.2, ↓reduceDIte, map_smul, smul_eq_mul]
  apply hΛ_ne; apply (monomialHomBasis ℚ n k).ext; intro α
  have h1 : (α.1.multinomial : ℚ) * c α.1 = 0 := by
    simpa [P, coeff_sum, coeff_monomial, α.2] using
      congrArg (fun p : MvPolynomial (Fin n) ℚ ↦ p.coeff α.1) hP0
  have hc0 := (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast (multinomial_pos' _).ne')
  simp only [c, α.2, ↓reduceDIte] at hc0; simpa [monomialHomBasis] using hc0
/-- Lemma 3.1 over `ℚ` with integer vectors having first coordinate `1`. -/
theorem exists_int_unit_dirPow_basis {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ u : Fin (Module.finrank ℚ (homogeneousSubmodule (Fin n) ℚ k)) → (Fin n → ℤ),
      (∀ j, u j ⟨0, hn⟩ = 1) ∧
      LinearIndependent ℚ (fun j ↦ (⟨dirPowPoly ℚ (fun i ↦ (u j i : ℚ)) k,
        dirPowPoly_mem_homogeneousSubmodule ℚ _ k⟩ : homogeneousSubmodule (Fin n) ℚ k)) ∧
      Submodule.span ℚ (Set.range fun j ↦ (⟨dirPowPoly ℚ (fun i ↦ (u j i : ℚ)) k,
        dirPowPoly_mem_homogeneousSubmodule ℚ _ k⟩ : homogeneousSubmodule (Fin n) ℚ k)) = ⊤ := by
  let v : {u : Fin n → ℤ // u ⟨0, hn⟩ = 1} → homogeneousSubmodule (Fin n) ℚ k :=
    fun u ↦ dirPowSub ℚ (fun i ↦ (u.1 i : ℚ)) k
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' ℚ v
  have htop : Submodule.span ℚ (Set.range (v ∘ a)) = ⊤ :=
    hspan.trans (span_int_unit_dirPow_eq_top hn)
  let b := Module.Basis.mk hli htop.ge; have := Module.Finite.of_basis (monomialHomBasis ℚ n k)
  have : Finite κ := Module.Finite.finite_basis b; let _ : Fintype κ := Fintype.ofFinite κ
  let e := (Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm).symm
  refine ⟨fun j ↦ (a (e j)).1, fun j ↦ (a (e j)).2, hli.comp e e.injective, ?_⟩
  change Submodule.span ℚ (Set.range ((v ∘ a) ∘ e)) = ⊤
  rw [e.surjective.range_comp (v ∘ a)]; exact htop
private lemma exists_int_basis_repr {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ (u : Fin (Module.finrank ℚ (homogeneousSubmodule (Fin n) ℚ k)) → (Fin n → ℤ))
      (r : (Fin n →₀ ℕ) → Fin _ → ℚ), (∀ j, u j ⟨0, hn⟩ = 1) ∧ Function.Injective u ∧
      ∀ α ∈ degFinset n k, (monomial α (1 : ℚ) : MvPolynomial (Fin n) ℚ) =
        ∑ j, r α j • dirPowPoly ℚ (fun i ↦ (u j i : ℚ)) k := by
  obtain ⟨u, hu1, hli, hsp⟩ := exists_int_unit_dirPow_basis hn k
  let b := Module.Basis.mk hli hsp.ge
  refine ⟨u, fun α j ↦ if h : α ∈ degFinset n k then b.repr (monHom ℚ ⟨α, h⟩) j else 0, hu1,
    fun _ _ h ↦ hli.injective (Subtype.ext (by simp [h])), fun α hα ↦ ?_⟩
  simpa [b, monHom, hα, sub_val_sum] using
    congrArg Subtype.val (b.sum_repr (monHom ℚ ⟨α, hα⟩)).symm
/-- Lemma 3.1 over `ℚ_[p]` with unit vectors `‖u_j‖ = 1`. -/
theorem exists_padic_unit_dirPow_basis (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (k : ℕ) :
    ∃ u : Fin (Module.finrank ℚ_[p] (homogeneousSubmodule (Fin n) ℚ_[p] k)) → (Fin n → ℚ_[p]),
      (∀ j, ‖u j‖ = 1) ∧
      LinearIndependent ℚ_[p] (fun j ↦ (⟨dirPowPoly ℚ_[p] (u j) k,
        dirPowPoly_mem_homogeneousSubmodule ℚ_[p] _ k⟩ : homogeneousSubmodule (Fin n) ℚ_[p] k)) ∧
      Submodule.span ℚ_[p] (Set.range fun j ↦ (⟨dirPowPoly ℚ_[p] (u j) k,
        dirPowPoly_mem_homogeneousSubmodule ℚ_[p] _ k⟩ :
          homogeneousSubmodule (Fin n) ℚ_[p] k)) = ⊤ := by
  obtain ⟨u₀, r, hu₀_one, _, hr⟩ := exists_int_basis_repr hn k
  have hdim : Module.finrank ℚ (homogeneousSubmodule (Fin n) ℚ k) =
      Module.finrank ℚ_[p] (homogeneousSubmodule (Fin n) ℚ_[p] k) := by
    simp [Module.finrank_eq_card_basis (monomialHomBasis ℚ n k),
      Module.finrank_eq_card_basis (monomialHomBasis ℚ_[p] n k)]
  let u : Fin _ → (Fin n → ℚ_[p]) := fun j i ↦ (u₀ (Fin.cast hdim.symm j) i : ℚ_[p])
  have hspan : Submodule.span ℚ_[p] (Set.range fun j ↦ dirPowSub ℚ_[p] (u j) k) = ⊤ := by
    rw [eq_top_iff, ← (monomialHomBasis ℚ_[p] n k).span_eq, Submodule.span_le]; rintro _ ⟨α, rfl⟩
    rw [show monomialHomBasis ℚ_[p] n k α =
        ∑ j, (r α.1 (Fin.cast hdim.symm j) : ℚ_[p]) • dirPowSub ℚ_[p] (u j) k by
      have hm := congrArg (map (Rat.castHom ℚ_[p])) (hr α.1 α.2)
      simp only [map_monomial, map_one, map_sum, smul_eq_C_mul, map_mul, map_C, dirPowPoly_map,
        Rat.coe_castHom, Rat.cast_intCast] at hm
      apply Subtype.ext; rw [sub_val_sum]
      simpa [monomialHomBasis, monHom, dirPowSub, smul_eq_C_mul, u] using
        hm.trans (Equiv.sum_comp (finCongr hdim.symm) fun j ↦
          C (r α.1 j : ℚ_[p]) * dirPowPoly ℚ_[p] (fun i ↦ (u₀ j i : ℚ_[p])) k).symm]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have := Module.Finite.of_basis (monomialHomBasis ℚ_[p] n k)
  exact ⟨u, fun j ↦ le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦
    Padic.norm_int_le_one (p := p) _) (by simpa [u, hu₀_one] using norm_le_pi_norm (u j) ⟨0, hn⟩),
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan.ge (Fintype.card_fin _), hspan⟩
end DirPowPoly
/-! ### Line restriction and universal directional Hasse-derivative decomposition -/
section LineRestrict
variable {R : Type*} [CommSemiring R] {n : ℕ}
private lemma natDegree_aeval_le_totalDegree (f : Fin n → R[X]) (hf : ∀ i, (f i).natDegree ≤ 1)
    (P : MvPolynomial (Fin n) R) : (aeval f P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα ↦ ?_
  rw [aeval_monomial, Polynomial.algebraMap_eq]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_; rw [Finsupp.prod]
  exact (Polynomial.natDegree_prod_le _ _).trans (le_trans (Finset.sum_le_sum fun i _ ↦ by
    simpa using Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (α i) (hf i)))
    (le_totalDegree hα))
/-- The univariate line restriction $t \mapsto P(\mathbf{z} + t \mathbf{u}) \in R[X]$. -/
def lineRestrict (P : MvPolynomial (Fin n) R) (z u : Fin n → R) : R[X] :=
  aeval (fun i ↦ Polynomial.C (z i) + Polynomial.C (u i) * Polynomial.X) P
theorem lineRestrict_def (P : MvPolynomial (Fin n) R) (z u : Fin n → R) : lineRestrict P z u =
    aeval (fun i ↦ Polynomial.C (z i) + Polynomial.C (u i) * Polynomial.X) P := by rfl
@[simp, grind =]
theorem eval_lineRestrict (P : MvPolynomial (Fin n) R) (z u : Fin n → R) (t : R) :
    (lineRestrict P z u).eval t = P.eval (fun i ↦ z i + u i * t) := by
  rw [lineRestrict_def, ← Polynomial.coe_aeval_eq_eval, aeval_comp_algHom, aeval_eq_eval]; simp
theorem natDegree_lineRestrict_le (P : MvPolynomial (Fin n) R) (z u : Fin n → R) :
    (lineRestrict P z u).natDegree ≤ P.totalDegree :=
  natDegree_aeval_le_totalDegree _ (fun i ↦ (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))) P
private lemma coeff_prod_poly {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R[X]) (k : ℕ) :
    (∏ i ∈ s, f i).coeff k = ∑ g ∈ Finset.piAntidiag s k, ∏ i ∈ s, (f i).coeff (g i) := by
  induction s using Finset.cons_induction generalizing k with
  | empty => by_cases hk : k = 0 <;> simp [hk, Polynomial.coeff_one]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Polynomial.coeff_mul, Finset.piAntidiag_cons ha, Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [ih p.2, Finset.mul_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hga : g a = 0 := by_contra fun hne ↦ ha ((Finset.mem_piAntidiag.mp hg).2 a hne)
    rw [Finset.prod_cons]
    simp only [addRightEmbedding_apply, Pi.add_apply, ite_true, hga, zero_add]
    congr 1; exact Finset.prod_congr rfl fun i hi ↦ by simp [show i ≠ a from fun h ↦ ha (h ▸ hi)]
/-- Directional Hasse-derivative identity at `0` for `lineRestrict P z u`. -/
theorem hasseDeriv_lineRestrict_eval_zero (P : MvPolynomial (Fin n) R) (z u : Fin n → R) (k : ℕ) :
    ((lineRestrict P z u).hasseDeriv k).eval 0 =
      ∑ α ∈ degFinset n k, (MvPolynomial.hasseDeriv α P).eval z * ∏ i : Fin n, u i ^ α i := by
  suffices h : (lineRestrict P z u).coeff k =
      ∑ α ∈ degFinset n k, (MvPolynomial.hasseDeriv α P).eval z * ∏ i : Fin n, u i ^ α i by
    rw [← Polynomial.taylor_coeff, Polynomial.taylor_zero]; exact h
  induction P using MvPolynomial.induction_on' with
  | add _ _ hp hq =>
    simp only [lineRestrict_def, map_add, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]
    rw [← lineRestrict_def, ← lineRestrict_def, hp, hq]
  | monomial β c =>
    rw [lineRestrict_def, aeval_monomial, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), coeff_prod_poly, Finset.mul_sum,
      degFinset_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun g _ ↦ ?_; dsimp only [Equiv.coe_toEmbedding]
    set α := Finsupp.equivFunOnFinite.symm g
    have haff : ∀ i, ((Polynomial.C (z i) + Polynomial.C (u i) * Polynomial.X) ^ β i).coeff
        (g i) = ((β i).choose (α i) : R) * z i ^ (β i - α i) * u i ^ α i := fun i ↦ by
      rw [show g i = α i by simp [α], add_comm, add_pow, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, mul_pow, ← map_pow, ← Polynomial.C_eq_natCast, show ∀ j,
          Polynomial.C (u i ^ j) * Polynomial.X ^ j * Polynomial.C (z i ^ (β i - j)) *
            Polynomial.C ((β i).choose j : R) =
          Polynomial.C (((β i).choose j : R) * z i ^ (β i - j) * u i ^ j) * Polynomial.X ^ j
        from fun _ ↦ by simp only [map_mul]; ring, Polynomial.coeff_C_mul_X_pow]
      by_cases h : α i < β i + 1 <;>
        [simp [h]; simp [h, Nat.choose_eq_zero_of_lt (by omega : β i < α i)]]
    simp_rw [haff]; rw [MvPolynomial.hasseDeriv_monomial, eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Nat.cast_prod]
    simp only [Finsupp.tsub_apply, Finset.prod_mul_distrib]; ring
private lemma norm_sum_mul_le_mul_sup' {p : ℕ} [Fact p.Prime] {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (a b : ι → ℚ_[p]) {A : ℝ} (hA : 0 ≤ A) (ha : ∀ i ∈ s, ‖a i‖ ≤ A) :
    ‖∑ i ∈ s, a i * b i‖ ≤ A * s.sup' hs (fun i ↦ ‖b i‖) := by
  suffices ∀ t : Finset ι, (∀ i ∈ t, ‖a i * b i‖ ≤ A * s.sup' hs (fun i ↦ ‖b i‖)) →
      ‖∑ i ∈ t, a i * b i‖ ≤ A * s.sup' hs (fun i ↦ ‖b i‖) from this s fun i hi ↦ by
    rw [norm_mul]
    exact mul_le_mul (ha i hi) (Finset.le_sup' (fun i ↦ ‖b i‖) hi) (norm_nonneg _) hA
  intro t; induction t using Finset.cons_induction with
  | empty =>
    intro _; simpa using mul_nonneg hA
      ((norm_nonneg (b hs.choose)).trans (Finset.le_sup' (fun i ↦ ‖b i‖) hs.choose_spec))
  | cons x t _ ih =>
    intro h; rw [Finset.sum_cons]; exact (Padic.nonarchimedean (p := p) _ _).trans <|
      max_le (h x (Finset.mem_cons_self x t)) (ih fun i hi ↦ h i (Finset.mem_cons_of_mem hi))
/-- Universal directional Hasse-derivative decomposition (eq. (12) and the universal coefficient
bound in Section 9) with `p`-independent directions `U k`, weights `c`, and bound `A ≥ 1`. -/
theorem exists_universal_dir_hasseDeriv_decomp (hn : 0 < n) (d : ℕ) :
    ∃ (U : ℕ → Finset (Fin n → ℤ)) (hU_ne : ∀ k, (U k).Nonempty)
      (c : (Fin n →₀ ℕ) → (Fin n → ℤ) → ℚ) (A : ℝ),
      (∀ k, ∀ u ∈ U k, u ⟨0, hn⟩ = 1) ∧ 1 ≤ A ∧
      ∀ (p : ℕ) [Fact p.Prime] (P : MvPolynomial (Fin n) ℚ_[p]) (z : Fin n → ℚ_[p])
        (α : Fin n →₀ ℕ), α.sum (fun _ e ↦ e) ≤ d →
        let k := α.sum (fun _ e ↦ e)
        ((MvPolynomial.hasseDeriv α P).eval z =
          ∑ u ∈ U k, (c α u : ℚ_[p]) *
            ((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0) ∧
        (∀ u ∈ U k, ‖(c α u : ℚ_[p])‖ ≤ A) ∧
        ‖(MvPolynomial.hasseDeriv α P).eval z‖ ≤ A * (U k).sup' (hU_ne k) (fun u ↦
          ‖((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0‖) := by
  choose uVec r hu_one hu_inj hr using fun k ↦ exists_int_basis_repr hn k
  let U (k : ℕ) : Finset (Fin n → ℤ) := Finset.univ.image (uVec k)
  have hU_ne : ∀ k, (U k).Nonempty := fun k ↦
    ⟨uVec k ⟨0, by rw [Module.finrank_eq_card_basis (monomialHomBasis ℚ n k), Fintype.card_coe,
      Finset.card_pos]; exact ⟨Finsupp.single ⟨0, hn⟩ k, mem_degFinset.mpr (by simp)⟩⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let c (α : Fin n →₀ ℕ) (u : Fin n → ℤ) : ℚ :=
    let k := α.sum fun _ e ↦ e
    if h : ∃ j, uVec k j = u then (α.multinomial : ℚ) * r k α h.choose else 0
  let fM (α : Fin n →₀ ℕ) := (U (α.sum fun _ e ↦ e)).sup fun u ↦ (c α u).den
  let M : ℕ := ((Finset.range (d + 1)).biUnion (degFinset n)).sup fM
  refine ⟨U, hU_ne, c, max 1 (M : ℝ), fun k _ hu ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact hu_one k j,
    le_max_left _ _, fun p _ P z α hαd ↦ ?_⟩
  set k := α.sum (fun _ e ↦ e)
  have hident : (MvPolynomial.hasseDeriv α P).eval z =
      ∑ u ∈ U k, (c α u : ℚ_[p]) *
        ((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0 := by
    simp_rw [hasseDeriv_lineRestrict_eval_zero, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun β hβ ↦ show
        ∑ u ∈ U k, (c α u : ℚ_[p]) *
          ((MvPolynomial.hasseDeriv β P).eval z * ∏ i : Fin n, (u i : ℚ_[p]) ^ β i) =
        (MvPolynomial.hasseDeriv β P).eval z * (if α = β then 1 else 0) by
      have horth : ∑ u ∈ U k, c α u * ∏ i : Fin n, (u i : ℚ) ^ β i = if α = β then 1 else 0 := by
        have h1 : (β.multinomial : ℚ) * ∑ j, r k α j * ∏ i : Fin n, (uVec k j i : ℚ) ^ β i =
            if α = β then 1 else 0 := by
          have hc := congrArg (fun p : MvPolynomial (Fin n) ℚ ↦ p.coeff β)
            (hr k α (mem_degFinset.mpr rfl))
          simp only [coeff_monomial, coeff_sum, coeff_smul, dirPowPoly_eq_sum_monomial,
            Finset.sum_ite_eq', hβ, ↓reduceIte, smul_eq_mul] at hc
          rw [Finset.mul_sum, hc]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [Finset.sum_image (fun _ _ _ _ h ↦ hu_inj k h),
          show (∑ j, c α (uVec k j) * ∏ i : Fin n, (uVec k j i : ℚ) ^ β i) = (α.multinomial : ℚ) *
              ∑ j, r k α j * ∏ i : Fin n, (uVec k j i : ℚ) ^ β i by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            have h : ∃ j', uVec k j' = uVec k j := ⟨j, rfl⟩
            simp only [c, k, h, ↓reduceDIte, hu_inj k h.choose_spec]; ring]
        by_cases hαβ : α = β
        · subst hαβ; simpa using h1
        · simp [hαβ, (by simpa [hαβ] using h1 : β.multinomial = 0 ∨ _).resolve_left
            (multinomial_pos' β).ne']
      have hcast := congrArg (Rat.castHom ℚ_[p]) horth
      rw [show (if α = β then (1 : ℚ_[p]) else 0) =
          ∑ u ∈ U k, (c α u : ℚ_[p]) * ∏ i : Fin n, (u i : ℚ_[p]) ^ β i by
        split_ifs at hcast ⊢ <;> simpa [map_sum, map_mul, map_prod, map_pow,
          Rat.coe_castHom, Rat.cast_intCast] using hcast.symm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      Finset.sum_eq_single α (fun _ _ hβα ↦ by simp [Ne.symm hβα]) (by simp [k])]; simp
  have hc_le : ∀ u ∈ U k, ‖(c α u : ℚ_[p])‖ ≤ max 1 (M : ℝ) := fun u hu ↦ by
    have hq : ‖(c α u : ℚ_[p])‖ ≤ ((c α u).den : ℝ) := by
      rw [Rat.cast_def, norm_div]
      refine (div_le_div₀ zero_le_one (Padic.norm_int_le_one (p := p) _)
        (inv_pos.mpr (Nat.cast_pos.mpr (c α u).pos)) ?_).trans_eq
        (by rw [div_inv_eq_mul, one_mul])
      rw [Padic.norm_natCast_eq_zpow (c α u).den_nz, zpow_neg, zpow_natCast]
      exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _) (by exact_mod_cast
        (Nat.le_of_dvd (c α u).pos ⟨Nat.divMaxPow _ p,
          by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩))
    exact hq.trans ((Nat.cast_le.mpr <| (Finset.le_sup (f := fun u ↦ (c α u).den) hu).trans <|
      Finset.le_sup (f := fM) <| Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hαd), mem_degFinset.mpr rfl⟩).trans
      (le_max_right _ _))
  exact ⟨hident, hc_le, hident ▸ norm_sum_mul_le_mul_sup' (hU_ne k) (fun u ↦ (c α u : ℚ_[p]))
    (fun u ↦ ((lineRestrict P z (fun i ↦ (u i : ℚ_[p]))).hasseDeriv k).eval 0)
    (le_trans zero_le_one (le_max_left _ _)) hc_le⟩
end LineRestrict
/-! ### Explicit `SL_n(ℤ)` change-of-variables matrix and coordinate slices -/
section ChangeOfVariables
variable {n : ℕ}
private def col0Mat (hn : 0 < n) (v : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if j = ⟨0, hn⟩ then v i else if i = j then 1 else 0
private lemma col0Mat_mul_eq_one (hn : 0 < n) {v w : Fin n → ℤ} (hv : v ⟨0, hn⟩ = 1)
    (hw : w ⟨0, hn⟩ = 1) (hsum : ∀ i ≠ ⟨0, hn⟩, v i + w i = 0) :
    col0Mat hn v * col0Mat hn w = 1 := by
  ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j = ⟨0, hn⟩
  · subst hj; by_cases hi : i = ⟨0, hn⟩
    · subst hi
      rw [Finset.sum_eq_single ⟨0, hn⟩ (fun _ _ hk ↦ by simp [col0Mat, hk, Ne.symm hk]) (by simp)]
      simp [col0Mat, hv, hw]
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩), Finset.sum_eq_single i
        (fun _ hk hki ↦ by simp [col0Mat, Finset.ne_of_mem_erase hk, Ne.symm hki]) (by simp [hi])]
      simp [col0Mat, hi, hw, hsum i hi]
  · rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [col0Mat, hj, hkj]) (by simp)]
    simp [col0Mat, hj]
private lemma det_col0Mat (hn : 0 < n) {v : Fin n → ℤ} (hv : v ⟨0, hn⟩ = 1) :
    (col0Mat hn v).det = 1 := by
  rw [← Matrix.det_transpose]
  refine Matrix.IsUpperUnitriangular.det_eq_one ((Matrix.isUpperUnitriangular_def _).mpr ⟨?_, ?_⟩)
  · intro i j hij
    have hi0 : i ≠ ⟨0, hn⟩ := fun h ↦ Nat.not_lt_zero j.1 (by simpa [h] using Fin.lt_def.mp hij)
    simp [col0Mat, hi0, (show j < i from hij).ne]
  · intro i; by_cases hi : i = ⟨0, hn⟩ <;> simp [col0Mat, hi, hv]

/-- Unimodular matrix $M^{-1}$ with first column `u` and remaining columns standard basis. -/
def unitVecMatInv (hn : 0 < n) (u : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ := col0Mat hn u
theorem unitVecMatInv_def (hn : 0 < n) (u : Fin n → ℤ) : unitVecMatInv hn u =
    Matrix.of fun i j ↦ if j = ⟨0, hn⟩ then u i else if i = j then 1 else 0 := by rfl
@[simp, grind =]
theorem unitVecMatInv_apply (hn : 0 < n) (u : Fin n → ℤ) (i j : Fin n) :
    unitVecMatInv hn u i j = if j = ⟨0, hn⟩ then u i else if i = j then 1 else 0 := by rfl
/-- Explicit $\mathrm{SL}_n(\mathbb{Z})$ matrix $M$ mapping `u` (with `u 0 = 1`) to `e_0`. -/
def unitVecMat (hn : 0 < n) (u : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  col0Mat hn fun i ↦ if i = ⟨0, hn⟩ then 1 else -u i
theorem unitVecMat_def (hn : 0 < n) (u : Fin n → ℤ) : unitVecMat hn u = Matrix.of fun i j ↦
    if j = ⟨0, hn⟩ then (if i = ⟨0, hn⟩ then 1 else -u i) else if i = j then 1 else 0 := by rfl
@[simp, grind =]
theorem unitVecMat_apply (hn : 0 < n) (u : Fin n → ℤ) (i j : Fin n) : unitVecMat hn u i j =
    if j = ⟨0, hn⟩ then (if i = ⟨0, hn⟩ then 1 else -u i) else if i = j then 1 else 0 := by rfl
theorem unitVecMat_mul_inv (hn : 0 < n) {u : Fin n → ℤ} (hu0 : u ⟨0, hn⟩ = 1) :
    unitVecMat hn u * unitVecMatInv hn u = 1 :=
  col0Mat_mul_eq_one hn (by simp) hu0 (fun _ hi ↦ by simp [hi])
theorem unitVecMatInv_mul (hn : 0 < n) {u : Fin n → ℤ} (hu0 : u ⟨0, hn⟩ = 1) :
    unitVecMatInv hn u * unitVecMat hn u = 1 :=
  col0Mat_mul_eq_one hn hu0 (by simp) (fun _ hi ↦ by simp [hi])
theorem det_unitVecMatInv (hn : 0 < n) {u : Fin n → ℤ} (hu0 : u ⟨0, hn⟩ = 1) :
    (unitVecMatInv hn u).det = 1 := det_col0Mat hn hu0
theorem det_unitVecMat (hn : 0 < n) (u : Fin n → ℤ) : (unitVecMat hn u).det = 1 :=
  det_col0Mat hn (by simp)
theorem unitVecMatInv_mulVec_e0 (hn : 0 < n) (u : Fin n → ℤ) :
    (unitVecMatInv hn u).mulVec (Pi.single ⟨0, hn⟩ 1) = u := funext fun _ ↦ by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single ⟨0, hn⟩ (fun _ _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]; simp
theorem unitVecMat_mulVec_u (hn : 0 < n) {u : Fin n → ℤ} (hu0 : u ⟨0, hn⟩ = 1) :
    (unitVecMat hn u).mulVec u = Pi.single ⟨0, hn⟩ 1 := by
  nth_rw 2 [← unitVecMatInv_mulVec_e0 hn u]
  rw [Matrix.mulVec_mulVec, unitVecMat_mul_inv hn hu0, Matrix.one_mulVec]

/-- Linear change of variables $P \circ A$ on `MvPolynomial (Fin n) R`. -/
def mvCompMat {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  aeval (fun i ↦ ∑ j : Fin n, C (A i j) * X j) P
theorem mvCompMat_def {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (P : MvPolynomial (Fin n) R) : mvCompMat A P =
    aeval (fun i ↦ ∑ j : Fin n, C (A i j) * X j) P := by rfl
@[simp, grind =]
theorem eval_mvCompMat {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (P : MvPolynomial (Fin n) R) (y : Fin n → R) :
    (mvCompMat A P).eval y = P.eval (A.mulVec y) := by
  rw [mvCompMat_def, ← aeval_eq_eval, aeval_comp_algHom, aeval_eq_eval]
  exact congrArg (P.eval ·) (funext fun _ ↦ by simp [Matrix.mulVec, dotProduct])
theorem totalDegree_mvCompMat_le {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R)
    (P : MvPolynomial (Fin n) R) : (mvCompMat A P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [mvCompMat_def, P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun α hα ↦ ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun i _ ↦ ?_)
    (le_totalDegree hα))
  simpa using (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (α i)
    (totalDegree_finsetSum_le fun j _ ↦ (isHomogeneous_C_mul_X (A i j) j).totalDegree_le))

/-- The univariate coordinate slice $t \mapsto Q(t, y_1, \dots, y_{n-1}) \in R[X]$. -/
def slice0 {R : Type*} [CommSemiring R] (hn : 0 < n) (Q : MvPolynomial (Fin n) R)
    (y : Fin n → R) : R[X] :=
  aeval (fun i ↦ if i = ⟨0, hn⟩ then Polynomial.X else Polynomial.C (y i)) Q
theorem slice0_def {R : Type*} [CommSemiring R] (hn : 0 < n) (Q : MvPolynomial (Fin n) R)
    (y : Fin n → R) : slice0 hn Q y =
    aeval (fun i ↦ if i = ⟨0, hn⟩ then Polynomial.X else Polynomial.C (y i)) Q := by rfl
@[simp, grind =]
theorem eval_slice0 {R : Type*} [CommSemiring R] (hn : 0 < n) (Q : MvPolynomial (Fin n) R)
    (y : Fin n → R) (t : R) :
    (slice0 hn Q y).eval t = Q.eval (Function.update y ⟨0, hn⟩ t) := by
  rw [slice0_def, ← Polynomial.coe_aeval_eq_eval, aeval_comp_algHom, aeval_eq_eval]
  exact congrArg (Q.eval ·) (funext fun i ↦ by by_cases hi : i = ⟨0, hn⟩ <;> simp [hi])
theorem natDegree_slice0_le {R : Type*} [CommSemiring R] (hn : 0 < n)
    (Q : MvPolynomial (Fin n) R) (y : Fin n → R) : (slice0 hn Q y).natDegree ≤ Q.totalDegree :=
  natDegree_aeval_le_totalDegree _
    (fun _ ↦ by split_ifs <;> [exact Polynomial.natDegree_X_le; simp]) Q
theorem natDegree_slice0_mvCompMat_unitVecMatInv_le {R : Type*} [CommRing R] (hn : 0 < n)
    (u : Fin n → ℤ) (P : MvPolynomial (Fin n) R) (y : Fin n → R) :
    (slice0 hn (mvCompMat ((unitVecMatInv hn u).map (Int.castRingHom R)) P) y).natDegree ≤
      P.totalDegree := (natDegree_slice0_le hn _ y).trans (totalDegree_mvCompMat_le _ P)
theorem eval_slice0_mvCompMat_unitVecMatInv {R : Type*} [CommRing R] (hn : 0 < n)
    (u : Fin n → ℤ) (P : MvPolynomial (Fin n) R) (y : Fin n → R) (t : R) :
    (slice0 hn (mvCompMat ((unitVecMatInv hn u).map (Int.castRingHom R)) P) y).eval t =
      P.eval (((unitVecMatInv hn u).map (Int.castRingHom R)).mulVec
        (Function.update y ⟨0, hn⟩ t)) := by rw [eval_slice0, eval_mvCompMat]

/-- Taylor shift of the coordinate slice of `P ∘ M⁻¹` equals the line restriction of `P`. -/
theorem taylor_slice0_mvCompMat_unitVecMatInv {R : Type*} [CommRing R] (hn : 0 < n)
    (u : Fin n → ℤ) (P : MvPolynomial (Fin n) R) (y : Fin n → R) :
    Polynomial.taylor (y ⟨0, hn⟩)
        (slice0 hn (mvCompMat ((unitVecMatInv hn u).map (Int.castRingHom R)) P) y) =
      lineRestrict P (((unitVecMatInv hn u).map (Int.castRingHom R)).mulVec y)
        (fun i ↦ (u i : R)) := by
  let M : Matrix (Fin n) (Fin n) R := (unitVecMatInv hn u).map (Int.castRingHom R)
  rw [slice0_def, mvCompMat_def, lineRestrict_def, ← Polynomial.taylorAlgHom_apply,
    aeval_comp_algHom, aeval_comp_algHom]
  refine congrArg (fun f ↦ aeval f P) (funext fun i ↦ ?_)
  simp only [map_sum, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq,
    Polynomial.taylorAlgHom_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ show Polynomial.C (M i j) *
      Polynomial.taylor (y ⟨0, hn⟩) (if j = ⟨0, hn⟩ then Polynomial.X else Polynomial.C (y j)) =
      Polynomial.C (M i j * y j) +
        (if j = ⟨0, hn⟩ then Polynomial.C (M i j) * Polynomial.X else 0) by
      by_cases hj : j = ⟨0, hn⟩
      · subst hj; simp only [ite_true, Polynomial.taylor_X, map_mul]; ring
      · simp [hj, Polynomial.taylor_C, map_mul],
    Finset.sum_add_distrib, Finset.sum_ite_eq', ← map_sum]
  simp [M, Matrix.mulVec, dotProduct]

/-- Univariate slice Hasse-derivative identity for `slice0 (P ∘ M⁻¹) y`. -/
theorem slice0_mvCompMat_unitVecMatInv {R : Type*} [CommRing R] (hn : 0 < n) (u : Fin n → ℤ)
    (P : MvPolynomial (Fin n) R) (y : Fin n → R) (k : ℕ) :
    ((slice0 hn (mvCompMat ((unitVecMatInv hn u).map (Int.castRingHom R)) P) y).hasseDeriv k).eval
        (y ⟨0, hn⟩) =
      ((lineRestrict P (((unitVecMatInv hn u).map (Int.castRingHom R)).mulVec y)
        (fun i ↦ (u i : R))).hasseDeriv k).eval 0 := by
  rw [← Polynomial.taylor_coeff, taylor_slice0_mvCompMat_unitVecMatInv,
    ← Polynomial.taylor_coeff, Polynomial.taylor_zero]
end ChangeOfVariables
end Papers.arxiv_2012_08211
end
