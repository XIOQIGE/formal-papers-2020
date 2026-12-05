module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gvozdevsky, "Commutator lengths in
   general linear group over a skew-field", arXiv:2008.11773 (v3),
   https://arxiv.org/abs/2008.11773, DOI: https://doi.org/10.1007/s10958-022-05975-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.CentralSimple.ReducedCharpoly
public import PaperLib.GroupTheory.Commutator.CommutatorLength
public import TauCeti.Algebra.Central.Quaternion

import Mathlib.RingTheory.SimpleRing.Field

/-!
# Division-Algebra Infinite Center, Central Rescaling, and Quaternion Commutator Width

This module establishes in Lean with standard Lean axioms the division-algebra center
regularity, central reduced-norm rescaling, and real Hamilton quaternion commutator-width
results underlying the upper-bound arguments of Pavel Gvozdevsky, *Commutator lengths in general
linear group over a skew-field* (`arXiv:2008.11773v3`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2008_11773`:

* **Wedderburn infinite-center and noncommutativity consequences**:
  * `isCentral_subringCenter`: every division ring `D` is central over `Subring.center D`.
  * `exists_commutator_units_ne_one_of_one_lt_finrank`,
    `one_le_commutatorWidth_units_of_one_lt_finrank`: nontriviality of `[Dˣ, Dˣ]` and
    `1 ≤ Group.commutatorWidth Dˣ` when `1 < Module.finrank K D`.
  * `infinite_center_of_one_lt_finrank`, `infinite_subring_center_of_one_lt_finrank`,
    `exists_ne_zero_and_ne_one_of_one_lt_finrank`: infinitude of the center `K` via Wedderburn's
    little theorem and existence of an element of `D` distinct from `0` and `1`.
* **Distinct reduced-norm central rescaling**:
  * `exists_central_rescaling_injective_reducedNorm`: central unit rescaling of a tuple
    `a : Fin n → Dˣ` (`2 ≤ n`) preserving `(List.ofFn ·).prod` and all commutators `⁅a i, b⁆`
    while making the reduced norms pairwise distinct.
* **Hamilton quaternions commutator-width benchmark**:
  * `isCentral_real_quaternion`, `finiteDimensional_real_quaternion`,
    `finrank_real_quaternion`, `one_lt_finrank_real_quaternion`: centrality, finite
    dimensionality, and dimension `4` of `ℍ[ℝ]` over `ℝ`.
  * `normSq_eq_one_of_mem_commutator_units`, `isCommutatorProduct_one_of_normSq_eq_one`,
    `mem_commutator_units_iff_normSq_eq_one`, `commutatorWidth_quaternion_real_units`: explicit
    proof that `[ℍ[ℝ]ˣ, ℍ[ℝ]ˣ]` consists strictly of single commutators of norm square `1` and
    `Group.commutatorWidth ℍ[ℝ]ˣ = 1`.

## Source correspondence

* Theorem 2 (`main.tex`, `arXiv:2008.11773v3`, line 507): infinite-center deduction
  from `1 < dim_K D < ∞` (`infinite_center_of_one_lt_finrank`,
  `exists_commutator_units_ne_one_of_one_lt_finrank`,
  `one_le_commutatorWidth_units_of_one_lt_finrank`).
* Lemma 11 (`main.tex`, `arXiv:2008.11773v3`, lines 558–566): central rescaling
  to pairwise distinct reduced norms (`exists_central_rescaling_injective_reducedNorm`).
-/

public section

namespace Papers.arxiv_2008_11773

open Polynomial
open scoped commutatorElement _root_.Quaternion

/-! ### 1. Wedderburn infinite-center and noncommutativity consequences -/

section FiniteDimensionalCenter

/-- Every division ring `D` is a central algebra over its own center `Subring.center D`. -/
theorem isCentral_subringCenter (D : Type*) [DivisionRing D] :
    Algebra.IsCentral (Subring.center D) D where
  out x hx := Algebra.mem_bot.mpr
    ⟨⟨x, Subring.mem_center_iff.mpr fun y ↦ Subalgebra.mem_center_iff.mp hx y⟩, rfl⟩

/-- In a central division `K`-algebra `D` with `1 < Module.finrank K D`, the unit group `Dˣ` is
noncommutative: there exist `x, y : Dˣ` with `⁅x, y⁆ ≠ 1`. -/
theorem exists_commutator_units_ne_one_of_one_lt_finrank {K D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    (hdim : 1 < Module.finrank K D) :
    ∃ x y : Dˣ, ⁅x, y⁆ ≠ 1 := by
  by_contra! hcomm
  have hmul_comm : ∀ a b : D, b * a = a * b := fun a b ↦ by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have hunit : Commute (Units.mk0 b hb) (Units.mk0 a ha) :=
      commutatorElement_eq_one_iff_commute.mp (hcomm _ _)
    exact congrArg Units.val hunit.eq
  have hsurj : Function.Surjective (Algebra.linearMap K D) := fun a ↦ by
    have ha : a ∈ Subalgebra.center K D := Subalgebra.mem_center_iff.mpr (hmul_comm a)
    rw [Algebra.IsCentral.center_eq_bot K D, Algebra.mem_bot] at ha
    exact ha
  let e : K ≃ₗ[K] D := LinearEquiv.ofBijective (Algebra.linearMap K D)
    ⟨RingHom.injective (algebraMap K D), hsurj⟩
  have hfin1 : Module.finrank K D = 1 := by
    rw [← e.finrank_eq, Module.finrank_self]
  omega

/-- For any central division `K`-algebra `D` with `1 < Module.finrank K D`, the unit group `Dˣ`
has commutator width at least `1`. -/
theorem one_le_commutatorWidth_units_of_one_lt_finrank {K D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    (hdim : 1 < Module.finrank K D) :
    1 ≤ Group.commutatorWidth Dˣ := by
  obtain ⟨x, y, hxy⟩ := exists_commutator_units_ne_one_of_one_lt_finrank hdim
  let g : ↥(_root_.commutator Dˣ) := ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator trivial trivial⟩
  have hnc : ¬ Commute x y := mt commutatorElement_eq_one_iff_commute.mpr hxy
  have hcl : Group.commutatorLength g = 1 :=
    (Group.commutatorLength_commutatorElement_eq_one_iff x y).mpr hnc
  simpa [hcl] using Group.le_commutatorWidth g

/-- By Wedderburn's little theorem, the center `K` of a finite-dimensional central division
`K`-algebra `D` with `1 < Module.finrank K D` is infinite. -/
theorem infinite_center_of_one_lt_finrank {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hdim : 1 < Module.finrank K D) :
    Infinite K := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  let b := Module.finBasis K D
  have hfinD : Finite D := Finite.of_equiv _ b.equivFun.symm.toEquiv
  let F : Field D := littleWedderburn D
  obtain ⟨x, y, hxy⟩ := exists_commutator_units_ne_one_of_one_lt_finrank hdim
  exact hxy (commutatorElement_eq_one_iff_commute.mpr (Units.ext (F.mul_comm x y)))

/-- Specialization of `infinite_center_of_one_lt_finrank` to `Subring.center D`. -/
theorem infinite_subring_center_of_one_lt_finrank {D : Type*} [DivisionRing D]
    [FiniteDimensional (Subring.center D) D]
    (hdim : 1 < Module.finrank (Subring.center D) D) :
    Infinite (Subring.center D) := by
  let _ : Algebra.IsCentral (Subring.center D) D := isCentral_subringCenter D
  exact infinite_center_of_one_lt_finrank hdim

/-- Every finite-dimensional central division `K`-algebra `D` with `1 < Module.finrank K D`
contains an element distinct from both `0` and `1`. -/
theorem exists_ne_zero_and_ne_one_of_one_lt_finrank {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hdim : 1 < Module.finrank K D) :
    ∃ a : D, a ≠ 0 ∧ a ≠ 1 := by
  classical
  have : Infinite K := infinite_center_of_one_lt_finrank hdim
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  refine ⟨algebraMap K D k, ?_, ?_⟩
  · exact (map_ne_zero_iff (algebraMap K D) (RingHom.injective _)).mpr hk.1
  · intro h1
    apply hk.2
    exact RingHom.injective (algebraMap K D) (by simpa using h1)

end FiniteDimensionalCenter

/-! ### 2. Distinct reduced-norm central rescaling -/

section CentralRescaling

private lemma infinite_pow_range_units {K : Type*} [Field K] [Infinite K] {d : ℕ} (hd : 0 < d) :
    (Set.range fun x : Kˣ ↦ x ^ d).Infinite := by
  classical
  have hKunits : Infinite Kˣ := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have huniv : (Set.univ : Set K) = {0} ∪ Set.range (Units.val : Kˣ → K) := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_singleton_iff, Set.mem_range, true_iff]
      rcases eq_or_ne x 0 with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr ⟨Units.mk0 x hx, rfl⟩
    have hfinK : (Set.univ : Set K).Finite := by
      rw [huniv]
      exact (Set.finite_singleton 0).union (Set.finite_range _)
    exact Set.infinite_univ hfinK
  intro hfinS
  have hfiber : ∀ y : Kˣ, {x : Kˣ | x ^ d = y}.Finite := fun y ↦ by
    let P : K[X] := X ^ d - C (y : K)
    have hP_ne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : K[X] ↦ q.coeff d) h0
      simp only [P, coeff_sub, coeff_X_pow_self, coeff_C_of_ne_zero hd.ne', sub_zero,
        coeff_zero] at hc
      exact one_ne_zero hc
    have hsub : {x : Kˣ | x ^ d = y} ⊆ Units.val ⁻¹' (↑P.roots.toFinset : Set K) := by
      intro x hx
      simp only [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP_ne,
        IsRoot.def, P, eval_sub, eval_pow, eval_X, eval_C]
      have hval : ((x ^ d : Kˣ) : K) = (y : K) := congrArg Units.val hx
      rw [Units.val_pow_eq_pow_val] at hval
      exact sub_eq_zero.mpr hval
    exact (P.roots.toFinset.finite_toSet.preimage Units.val_injective.injOn).subset hsub
  have huniv :
      (Set.univ : Set Kˣ) = ⋃ y ∈ Set.range (fun x : Kˣ ↦ x ^ d), {x : Kˣ | x ^ d = y} := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq, exists_prop,
      exists_exists_eq_and, true_iff]
    exact ⟨x, rfl⟩
  have hfinU : (Set.univ : Set Kˣ).Finite := by
    rw [huniv]
    exact hfinS.biUnion fun y _ ↦ hfiber y
  exact Set.infinite_univ hfinU

private lemma exists_units_pow_mul_injective {K : Type*} [Field K] {d : ℕ}
    (hS : (Set.range fun x : Kˣ ↦ x ^ d).Infinite) :
    ∀ (m : ℕ) (β : Fin m → Kˣ), ∃ u : Fin m → Kˣ, Function.Injective (fun k ↦ (u k) ^ d * β k)
  | 0, _ => ⟨fun k ↦ k.elim0, fun k ↦ k.elim0⟩
  | m + 1, β => by
    obtain ⟨u₀, hu₀⟩ := exists_units_pow_mul_injective hS m (fun k ↦ β k.castSucc)
    let bad : Set Kˣ :=
      Set.range fun k : Fin m ↦ (u₀ k) ^ d * β k.castSucc * (β (Fin.last m))⁻¹
    have hbad_fin : bad.Finite := Set.finite_range _
    obtain ⟨s, hsS, hs_not_bad⟩ := (hS.sdiff hbad_fin).nonempty
    obtain ⟨w, rfl⟩ := hsS
    refine ⟨Fin.snoc u₀ w, ?_⟩
    intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast k =>
        exfalso
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact hs_not_bad ⟨k, by dsimp only; rw [← hij, mul_inv_cancel_right]⟩
    | cast k₁ =>
      induction j using Fin.lastCases with
      | last =>
        exfalso
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact hs_not_bad ⟨k₁, by dsimp only; rw [hij, mul_inv_cancel_right]⟩
      | cast k₂ =>
        simp only [Fin.snoc_castSucc] at hij
        exact congrArg Fin.castSucc (hu₀ hij)

private lemma central_unit_commute {K D : Type*} [CommSemiring K] [Ring D] [Algebra K D]
    (t : Kˣ) (x : Dˣ) :
    Commute (Units.map (algebraMap K D).toMonoidHom t) x :=
  Units.ext (Algebra.commutes (t : K) (x : D))

private lemma commutator_central_unit_mul {K D : Type*} [CommSemiring K] [Ring D] [Algebra K D]
    (t : Kˣ) (a b : Dˣ) :
    ⁅Units.map (algebraMap K D).toMonoidHom t * a, b⁆ = ⁅a, b⁆ := by
  let z := Units.map (algebraMap K D).toMonoidHom t
  have hza : z * a = a * z := (central_unit_commute t a).eq
  have hzb : z * b = b * z := (central_unit_commute t b).eq
  have hzai : z * a⁻¹ = a⁻¹ * z := (central_unit_commute t a⁻¹).eq
  calc
    ⁅z * a, b⁆ = z * a * b * (a⁻¹ * z⁻¹) * b⁻¹ := by
      rw [commutatorElement_def, _root_.mul_inv_rev, mul_assoc]
    _ = a * b * (z * a⁻¹ * z⁻¹) * b⁻¹ := by
      rw [hza, mul_assoc a z b, hzb]; group
    _ = ⁅a, b⁆ := by
      rw [hzai, mul_inv_cancel_right, commutatorElement_def]

private lemma list_ofFn_prod_central_mul {K D : Type*} [CommSemiring K] [Ring D] [Algebra K D] :
    ∀ {n : ℕ} (t : Fin n → Kˣ) (a : Fin n → Dˣ),
      (List.ofFn fun i ↦ Units.map (algebraMap K D).toMonoidHom (t i) * a i).prod =
        Units.map (algebraMap K D).toMonoidHom (List.ofFn t).prod * (List.ofFn a).prod
  | 0, _, _ => by simp
  | n + 1, t, a => by
    let φ := Units.map (algebraMap K D).toMonoidHom
    have ih := list_ofFn_prod_central_mul (t ∘ Fin.succ) (a ∘ Fin.succ)
    simp only [Function.comp_apply] at ih
    rw [List.ofFn_succ, List.prod_cons, ih, List.ofFn_succ, List.prod_cons, List.ofFn_succ,
      List.prod_cons, map_mul]
    have hcomm : Commute (φ (List.ofFn (t ∘ Fin.succ)).prod) (a 0) :=
      central_unit_commute _ (a 0)
    calc
      (φ (t 0) * a 0) * (φ (List.ofFn (t ∘ Fin.succ)).prod * (List.ofFn (a ∘ Fin.succ)).prod)
        = φ (t 0) * (a 0 * φ (List.ofFn (t ∘ Fin.succ)).prod) *
            (List.ofFn (a ∘ Fin.succ)).prod := by group
      _ = φ (t 0) * (φ (List.ofFn (t ∘ Fin.succ)).prod * a 0) *
            (List.ofFn (a ∘ Fin.succ)).prod := by rw [hcomm.symm.eq]
      _ = (φ (t 0) * φ (List.ofFn (t ∘ Fin.succ)).prod) *
            (a 0 * (List.ofFn (a ∘ Fin.succ)).prod) := by group

/-- **Central rescaling to pairwise distinct reduced norms.**
Given a finite-dimensional central division `K`-algebra `D` with `1 < Module.finrank K D`,
`2 ≤ n`, and `a : Fin n → Dˣ`, there exist central scalars `t : Fin n → Kˣ` with unit product
(`t 0 = (∏_{i ≠ 0} t i)⁻¹` and `(List.ofFn t).prod = 1`) such that rescaling `a` to
`a' i = algebraMap K D (t i) * a i` preserves all commutators `⁅a' i, b⁆ = ⁅a i, b⁆` and the
ordered product `(List.ofFn a').prod = (List.ofFn a).prod`, while making the reduced norms
`TauCeti.Algebra.reducedNorm K D (a' i : D)` pairwise distinct. -/
theorem exists_central_rescaling_injective_reducedNorm {K D : Type*} [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    (hdim : 1 < Module.finrank K D) {n : ℕ} (hn : 2 ≤ n) (a : Fin n → Dˣ) :
    ∃ t : Fin n → Kˣ,
      t ⟨0, by omega⟩ = (∏ i ∈ Finset.univ.erase ⟨0, by omega⟩, t i)⁻¹ ∧
      (List.ofFn t).prod = 1 ∧
      let a' : Fin n → Dˣ := fun i ↦ Units.map (algebraMap K D).toMonoidHom (t i) * a i
      (∀ (i : Fin n) (b : Dˣ), ⁅a' i, b⁆ = ⁅a i, b⁆) ∧
      (List.ofFn a').prod = (List.ofFn a).prod ∧
      Function.Injective (fun i : Fin n ↦ TauCeti.Algebra.reducedNorm K D (a' i : D)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hInfK : Infinite K := infinite_center_of_one_lt_finrank hdim
  let d : ℕ := TauCeti.Algebra.deg K D
  have hd : 0 < d := TauCeti.Algebra.deg_pos K D
  have hS : (Set.range fun x : Kˣ ↦ x ^ d).Infinite := infinite_pow_range_units hd
  let α : Fin (m + 2) → Kˣ := fun i ↦ TauCeti.Algebra.reducedNormUnits K D (a i)
  obtain ⟨u, hu⟩ := exists_units_pow_mul_injective hS m (fun k ↦ α k.castSucc.succ)
  let γ : Fin m → Kˣ := fun k ↦ (u k) ^ d * α k.castSucc.succ
  let U : Kˣ := ∏ k : Fin m, u k
  let αL : Kˣ := α (Fin.last m).succ
  let c : Kˣ := (U ^ d)⁻¹ * α 0 * αL⁻¹
  have hsq_fin : {s : Kˣ | s ^ 2 = c}.Finite := by
    by_cases hc : ∃ s₀ : Kˣ, s₀ ^ 2 = c
    · obtain ⟨s₀, hs₀⟩ := hc
      refine ({s₀, -s₀} : Set Kˣ).toFinite.subset fun s hs ↦ ?_
      have hval : (s : K) ^ 2 = (s₀ : K) ^ 2 := by
        have hss : s ^ 2 = s₀ ^ 2 := hs.trans hs₀.symm
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hss
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hval with h1 | h2
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext (by simpa using h2))
    · have hempty : {s : Kˣ | s ^ 2 = c} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦
        hc ⟨s, hs⟩
      rw [hempty]
      exact Set.finite_empty
  let bad : Set Kˣ :=
    (Set.range fun k : Fin m ↦ γ k * αL⁻¹) ∪
      (Set.range fun k : Fin m ↦ (U ^ d)⁻¹ * α 0 * (γ k)⁻¹) ∪
      {s : Kˣ | s ^ 2 = c}
  have hbad_fin : bad.Finite := ((Set.finite_range _).union (Set.finite_range _)).union hsq_fin
  obtain ⟨s, ⟨w, rfl⟩, hs_not_bad⟩ := (hS.sdiff hbad_fin).nonempty
  simp only [bad, Set.mem_union, Set.mem_range, Set.mem_ofPred_eq, not_or,
    not_exists] at hs_not_bad
  rcases hs_not_bad with ⟨⟨hnot1, hnot2⟩, hnot3⟩
  let tail : Fin (m + 1) → Kˣ := Fin.snoc u w
  let t : Fin (m + 2) → Kˣ := Fin.cons (U * w)⁻¹ tail
  have htail_prod : ∏ j : Fin (m + 1), tail j = U * w := by
    rw [Fin.prod_univ_castSucc]
    simp [tail, U]
  have ht0_eq : (⟨0, by omega⟩ : Fin (m + 2)) = 0 := rfl
  have herase : ∏ i ∈ Finset.univ.erase (0 : Fin (m + 2)), t i = U * w := by
    have hprod_all : ∏ i : Fin (m + 2), t i = t 0 * ∏ j : Fin (m + 1), t j.succ :=
      Fin.prod_univ_succ t
    have hinsert :
        t 0 * ∏ i ∈ Finset.univ.erase (0 : Fin (m + 2)), t i = ∏ i : Fin (m + 2), t i :=
      Finset.mul_prod_erase Finset.univ t (Finset.mem_univ 0)
    exact mul_left_cancel (hinsert.trans hprod_all) |>.trans htail_prod
  have ht_prod : (List.ofFn t).prod = 1 := by
    rw [List.prod_ofFn, Fin.prod_univ_succ]
    change (U * w)⁻¹ * ∏ j : Fin (m + 1), tail j = 1
    rw [htail_prod, inv_mul_cancel]
  refine ⟨t, ?_, ht_prod, fun i b ↦ commutator_central_unit_mul (t i) (a i) b, ?_, ?_⟩
  · rw [ht0_eq, herase]
    rfl
  · rw [list_ofFn_prod_central_mul, ht_prod, map_one, one_mul]
  · have hnrd : ∀ i : Fin (m + 2),
        TauCeti.Algebra.reducedNorm K D
            ((Units.map (algebraMap K D).toMonoidHom (t i) * a i : Dˣ) : D) =
          (((t i) ^ d * α i : Kˣ) : K) := fun i ↦ by
      have hsmul : ((Units.map (algebraMap K D).toMonoidHom (t i) * a i : Dˣ) : D) =
          (t i : K) • (a i : D) := by
        rw [Units.val_mul, Units.coe_map]
        exact Algebra.smul_def (t i : K) (a i : D) |>.symm
      rw [hsmul, TauCeti.Algebra.reducedNorm_smul, Units.val_mul, Units.val_pow_eq_pow_val,
        TauCeti.Algebra.val_reducedNormUnits]
    intro i j hij
    dsimp only at hij
    rw [hnrd i, hnrd j] at hij
    have heq : (t i) ^ d * α i = (t j) ^ d * α j := Units.ext hij
    have hv0 : (t 0) ^ d * α 0 = (U ^ d)⁻¹ * (w ^ d)⁻¹ * α 0 := by
      change ((U * w)⁻¹) ^ d * α 0 = _
      rw [inv_pow, mul_pow, mul_inv]
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j' =>
        exfalso
        rw [hv0] at heq
        induction j' using Fin.lastCases with
        | last =>
          apply hnot3
          have hw_eq : w ^ d * αL = (U ^ d)⁻¹ * (w ^ d)⁻¹ * α 0 := by
            simpa [t, tail, αL] using heq.symm
          have h1 : (w ^ d) ^ 2 * αL = (U ^ d)⁻¹ * α 0 := by
            calc
              (w ^ d) ^ 2 * αL = w ^ d * (w ^ d * αL) := by rw [sq, mul_assoc]
              _ = w ^ d * ((U ^ d)⁻¹ * (w ^ d)⁻¹ * α 0) := by rw [hw_eq]
              _ = (w ^ d * (w ^ d)⁻¹) * ((U ^ d)⁻¹ * α 0) := by
                simp only [mul_assoc, mul_left_comm]
              _ = (U ^ d)⁻¹ * α 0 := by rw [mul_inv_cancel, one_mul]
          exact eq_mul_inv_of_mul_eq h1
        | cast k =>
          have hj' : (t k.castSucc.succ) ^ d * α k.castSucc.succ = γ k := by
            simp [t, tail, γ]
          rw [hj'] at heq
          apply hnot2 k
          have h1 : (U ^ d)⁻¹ * α 0 = w ^ d * γ k := by
            calc
              (U ^ d)⁻¹ * α 0 = (w ^ d * (w ^ d)⁻¹) * ((U ^ d)⁻¹ * α 0) := by
                rw [mul_inv_cancel, one_mul]
              _ = w ^ d * ((U ^ d)⁻¹ * (w ^ d)⁻¹ * α 0) := by
                simp only [mul_assoc, mul_left_comm]
              _ = w ^ d * γ k := by rw [heq]
          exact mul_inv_eq_of_eq_mul h1
    | succ i' =>
      induction j using Fin.cases with
      | zero =>
        exfalso
        rw [hv0] at heq
        induction i' using Fin.lastCases with
        | last =>
          apply hnot3
          have hw_eq : w ^ d * αL = (U ^ d)⁻¹ * (w ^ d)⁻¹ * α 0 := by
            simpa [t, tail, αL] using heq
          have h1 : (w ^ d) ^ 2 * αL = (U ^ d)⁻¹ * α 0 := by
            calc
              (w ^ d) ^ 2 * αL = w ^ d * (w ^ d * αL) := by rw [sq, mul_assoc]
              _ = w ^ d * ((U ^ d)⁻¹ * (w ^ d)⁻¹ * α 0) := by rw [hw_eq]
              _ = (w ^ d * (w ^ d)⁻¹) * ((U ^ d)⁻¹ * α 0) := by
                simp only [mul_assoc, mul_left_comm]
              _ = (U ^ d)⁻¹ * α 0 := by rw [mul_inv_cancel, one_mul]
          exact eq_mul_inv_of_mul_eq h1
        | cast k =>
          have hi' : (t k.castSucc.succ) ^ d * α k.castSucc.succ = γ k := by
            simp [t, tail, γ]
          rw [hi'] at heq
          apply hnot2 k
          have h1 : (U ^ d)⁻¹ * α 0 = w ^ d * γ k := by
            calc
              (U ^ d)⁻¹ * α 0 = (w ^ d * (w ^ d)⁻¹) * ((U ^ d)⁻¹ * α 0) := by
                rw [mul_inv_cancel, one_mul]
              _ = w ^ d * ((U ^ d)⁻¹ * (w ^ d)⁻¹ * α 0) := by
                simp only [mul_assoc, mul_left_comm]
              _ = w ^ d * γ k := by rw [← heq]
          exact mul_inv_eq_of_eq_mul h1
      | succ j' =>
        congr 1
        induction i' using Fin.lastCases with
        | last =>
          induction j' using Fin.lastCases with
          | last => rfl
          | cast k =>
            exfalso
            simp only [t, Fin.cons_succ, tail, Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact hnot1 k (by dsimp only [γ, αL]; rw [← heq]; group)
        | cast k₁ =>
          induction j' using Fin.lastCases with
          | last =>
            exfalso
            simp only [t, Fin.cons_succ, tail, Fin.snoc_last, Fin.snoc_castSucc] at heq
            exact hnot1 k₁ (by dsimp only [γ, αL]; rw [heq]; group)
          | cast k₂ =>
            simp only [t, Fin.cons_succ, tail, Fin.snoc_castSucc] at heq
            exact congrArg Fin.castSucc (hu heq)

end CentralRescaling

/-! ### 3. Hamilton quaternions `ℍ[ℝ]` commutator-width benchmark -/

section QuaternionBenchmark

/-- The real Hamilton quaternion algebra `ℍ[ℝ]` is central over `ℝ`. -/
theorem isCentral_real_quaternion : Algebra.IsCentral ℝ ℍ[ℝ] :=
  inferInstance

/-- The real Hamilton quaternion algebra `ℍ[ℝ]` is finite-dimensional over `ℝ`. -/
theorem finiteDimensional_real_quaternion : FiniteDimensional ℝ ℍ[ℝ] :=
  Module.Finite.of_basis (QuaternionAlgebra.basisOneIJK (-1) 0 (-1))

/-- The real Hamilton quaternion algebra `ℍ[ℝ]` has dimension `4` over `ℝ`. -/
theorem finrank_real_quaternion : Module.finrank ℝ ℍ[ℝ] = 4 :=
  Quaternion.finrank_eq_four

/-- The real Hamilton quaternion algebra `ℍ[ℝ]` has dimension strictly greater than `1` over `ℝ`.
-/
theorem one_lt_finrank_real_quaternion : 1 < Module.finrank ℝ ℍ[ℝ] := by
  rw [finrank_real_quaternion]
  omega

/-- Every element of the commutator subgroup `_root_.commutator ℍ[ℝ]ˣ` has quaternion norm square
equal to `1`. -/
theorem normSq_eq_one_of_mem_commutator_units {q : ℍ[ℝ]ˣ} (hq : q ∈ _root_.commutator ℍ[ℝ]ˣ) :
    Quaternion.normSq (q : ℍ[ℝ]) = 1 := by
  rw [commutator_eq_closure] at hq
  induction hq using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨x, y, rfl⟩
    let N : ℍ[ℝ]ˣ →* ℝˣ := Units.map Quaternion.normSq.toMonoidHom
    have hN : N ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement]
      exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
    exact congrArg Units.val hN
  | one => simp
  | mul x y _ _ hx hy => rw [Units.val_mul, map_mul, hx, hy, mul_one]
  | inv x _ hx => rw [Units.val_inv_eq_inv_val, Quaternion.normSq_inv, hx, inv_one]

/-- Every unit real quaternion `q : ℍ[ℝ]ˣ` with `Quaternion.normSq (q : ℍ[ℝ]) = 1` is a single
commutator in `ℍ[ℝ]ˣ`. -/
theorem isCommutatorProduct_one_of_normSq_eq_one {q : ℍ[ℝ]ˣ}
    (hq : Quaternion.normSq (q : ℍ[ℝ]) = 1) :
    Group.IsCommutatorProduct 1 q := by
  rw [Group.isCommutatorProduct_one_iff_mem_commutatorSet]
  have hcomm_iff : ∀ a b : ℍ[ℝ]ˣ, ⁅a, b⁆ = q ↔ (a : ℍ[ℝ]) * (b : ℍ[ℝ]) =
      (q : ℍ[ℝ]) * (b : ℍ[ℝ]) * (a : ℍ[ℝ]) := fun a b ↦ by
    constructor
    · intro h
      have hu : a * b = q * b * a := by rw [← h, commutatorElement_def]; group
      simpa [Units.val_mul, mul_assoc] using congrArg Units.val hu
    · intro h
      have hu : a * b = q * b * a := Units.ext (by simpa [Units.val_mul, mul_assoc] using h)
      rw [commutatorElement_def, hu]
      group
  by_cases hneg : (q : ℍ[ℝ]) = -1
  · let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
    let qj : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
    have hi0 : qi ≠ 0 := fun h ↦ one_ne_zero (congrArg QuaternionAlgebra.imI h)
    have hj0 : qj ≠ 0 := fun h ↦ one_ne_zero (congrArg QuaternionAlgebra.imJ h)
    refine ⟨Units.mk0 qi hi0, Units.mk0 qj hj0, (hcomm_iff _ _).mpr ?_⟩
    rw [hneg]
    ext <;> simp [qi, qj]
  · let w : ℍ[ℝ] := 1 + (q : ℍ[ℝ])
    have hw0 : w ≠ 0 := fun hw ↦ hneg (eq_neg_of_add_eq_zero_right hw)
    let v : ℍ[ℝ] :=
      if (q : ℍ[ℝ]).imI = 0 ∧ (q : ℍ[ℝ]).imJ = 0 then ⟨0, 1, 0, 0⟩
      else ⟨0, (q : ℍ[ℝ]).imJ, -(q : ℍ[ℝ]).imI, 0⟩
    have hv0 : v ≠ 0 := by
      dsimp only [v]
      split_ifs with h
      · exact fun hv ↦ one_ne_zero (congrArg QuaternionAlgebra.imI hv)
      · intro hv
        have hJ : (q : ℍ[ℝ]).imJ = 0 := congrArg QuaternionAlgebra.imI hv
        have hI : (q : ℍ[ℝ]).imI = 0 := neg_eq_zero.mp (congrArg QuaternionAlgebra.imJ hv)
        exact h ⟨hI, hJ⟩
    have hvq : v * (q : ℍ[ℝ]) = star (q : ℍ[ℝ]) * v := by
      dsimp only [v]
      split_ifs with h
      · ext <;> simp [h.1, h.2]
      · ext <;> simp <;> ring
    have hmul_star : (q : ℍ[ℝ]) * star (q : ℍ[ℝ]) = 1 := by
      rw [Quaternion.self_mul_star, hq, Quaternion.coe_one]
    refine ⟨Units.mk0 w hw0, Units.mk0 v hv0, (hcomm_iff _ _).mpr ?_⟩
    simp only [Units.val_mk0]
    calc
      w * v = 1 * v + (q : ℍ[ℝ]) * v := by rw [add_mul]
      _ = ((q : ℍ[ℝ]) * star (q : ℍ[ℝ])) * v + (q : ℍ[ℝ]) * v := by rw [hmul_star]
      _ = (q : ℍ[ℝ]) * (star (q : ℍ[ℝ]) * v) + (q : ℍ[ℝ]) * v := by rw [mul_assoc]
      _ = (q : ℍ[ℝ]) * (v * (q : ℍ[ℝ])) + (q : ℍ[ℝ]) * v := by rw [← hvq]
      _ = (q : ℍ[ℝ]) * v * w := by dsimp only [w]; rw [mul_add, mul_one, mul_assoc, add_comm]

/-- A unit real quaternion lies in `_root_.commutator ℍ[ℝ]ˣ` if and only if its quaternion norm
square equals `1`. -/
theorem mem_commutator_units_iff_normSq_eq_one {q : ℍ[ℝ]ˣ} :
    q ∈ _root_.commutator ℍ[ℝ]ˣ ↔ Quaternion.normSq (q : ℍ[ℝ]) = 1 :=
  ⟨normSq_eq_one_of_mem_commutator_units,
    fun hq ↦ (isCommutatorProduct_one_of_normSq_eq_one hq).mem_commutator⟩

/-- The multiplicative group `ℍ[ℝ]ˣ` of real Hamilton quaternions has commutator width `1`. -/
theorem commutatorWidth_quaternion_real_units : Group.commutatorWidth ℍ[ℝ]ˣ = 1 := by
  refine le_antisymm ?_
    (one_le_commutatorWidth_units_of_one_lt_finrank one_lt_finrank_real_quaternion)
  rw [Group.commutatorWidth_le_iff]
  intro g
  have hnorm : Quaternion.normSq ((g : ℍ[ℝ]ˣ) : ℍ[ℝ]) = 1 :=
    normSq_eq_one_of_mem_commutator_units g.2
  have hle : Group.commutatorLength g ≤ 1 :=
    Group.commutatorLength_le_iff.mpr (isCommutatorProduct_one_of_normSq_eq_one hnorm)
  exact_mod_cast hle

end QuaternionBenchmark

end Papers.arxiv_2008_11773
