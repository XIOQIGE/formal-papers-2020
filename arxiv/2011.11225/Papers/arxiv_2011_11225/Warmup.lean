module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manik Dhar, Zeev Dvir, "Proof of the Kakeya
   set conjecture over rings of integers modulo square-free $N$", arXiv:2011.11225,
   https://arxiv.org/abs/2011.11225, DOI: https://doi.org/10.5070/c61055361. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_11225.Defs
public import PaperLib.LinearAlgebra.Matrix.PointHyperplaneIncidence
public import PaperLib.Combinatorics.Additive.FiniteFieldKakeya

import Papers.arxiv_2011_11225.Crank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Warm-Up Kakeya Lower Bounds over Prime Fields and Products of Two Primes

This module formalizes the warm-up lower bounds from `arXiv:2011.11225` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Action of the point–hyperplane incidence matrix on lines**: multiplying the indicator vector
   of an affine line in direction `b ≠ 0` by `Matrix.pointHyperplane (ZMod p) (ZMod p) n` over
   `ZMod p` produces the indicator vector of the hyperplane complement `{y | b ⬝ᵥ y ≠ 0}`.
2. **New proof of the prime-field Kakeya bound**: combining the line matrix, the rank of
   `Matrix.pointHyperplane`, and the mod-`p` hyperplane sum yields
   `(p + n - 2).choose (n - 1) ≤ S.card` for every Kakeya set `S ⊆ (Fin n → ZMod p)` (`1 ≤ n`).
3. **Warm-up bound for `N = p * q`**: factoring chosen lines via Chinese remainder decomposition,
   applying the Kronecker-product rank bound with the finite-field Kakeya lower bound in `ZMod q`,
   and amplifying via Cartesian powers `powSet` establishes `C_{n, ε} * (p * q) ^ (n - ε) ≤ |S|`
   with `C_{n, ε} > 0` depending only on `n` and `ε`.

## Main declarations

* `Papers.«arxiv-2011.11225».vecMul_pointHyperplane_lineIndicator`: action of `W_{p,n}` on an
  affine line indicator vector over `ZMod p`.
* `Papers.«arxiv-2011.11225».finrank_span_complHyperplaneIndicator_ge`: lower bound on the rank
  of hyperplane-complement indicator vectors over `ZMod p`.
* `Papers.«arxiv-2011.11225».card_ge_choose_of_isKakeyaSet_prime`: prime-field Kakeya bound
  `(p + n - 2).choose (n - 1) ≤ S.card`.
* `Papers.«arxiv-2011.11225».kroneckerVec_vecMul_kronecker`: Kronecker factorization of `vecMul`.
* `Papers.«arxiv-2011.11225».card_ge_choose_mul_pow_of_isRingKakeyaSet_mul_primes`:
  fixed-dimension Kakeya lower bound in `(Fin n → ZMod (p * q))`.
* `Papers.«arxiv-2011.11225».exists_const_card_ge_of_isRingKakeyaSet_mul_primes`: asymptotic
  warm-up bound `C * (p * q) ^ (n - ε) ≤ S.card` with `C` independent of distinct primes `p, q`.

## Source correspondence

* Section 2: Lemma 2.4 and Theorem 2.6.
* Section 3: Theorem 3.5 (two-prime Kakeya bound).
-/

namespace Papers.arxiv_2011_11225

open scoped Kronecker LinearAlgebra.Projectivization Matrix

public section

/-! ### 1. Action of the point–hyperplane incidence matrix on lines -/

/-- Multiplying the indicator vector of an affine line `Kakeya.affineLine a b` (`b ≠ 0`) on the
right by `Matrix.pointHyperplane (ZMod p) (ZMod p) n` over `ZMod p` yields the indicator vector of
the hyperplane complement `{y | b ⬝ᵥ y ≠ 0}`. -/
theorem vecMul_pointHyperplane_lineIndicator
    {p : ℕ} [Fact p.Prime] {n : ℕ} {a b : Fin n → ZMod p}
    {dec : DecidablePred (· ∈ Kakeya.affineLine a b)} (hb : b ≠ 0) :
    (fun x ↦ if x ∈ Kakeya.affineLine a b then (1 : ZMod p) else 0) ᵥ*
        Matrix.pointHyperplane (ZMod p) (ZMod p) n =
      fun y ↦ if b ⬝ᵥ y ≠ 0 then 1 else 0 := by
  let _ := dec
  ext y
  let L : Finset (Fin n → ZMod p) := Finset.univ.image fun t : ZMod p ↦ a + t • b
  have hmem : ∀ x, x ∈ Kakeya.affineLine a b ↔ x ∈ L := by
    intro x
    simp [L, Kakeya.mem_affineLine_iff]
  have hsum_L :
      ((fun x ↦ if x ∈ Kakeya.affineLine a b then (1 : ZMod p) else 0) ᵥ*
          Matrix.pointHyperplane (ZMod p) (ZMod p) n) y =
        ∑ t : ZMod p, if (a + t • b) ⬝ᵥ y = 0 then (1 : ZMod p) else 0 := by
    simp only [Matrix.vecMul, dotProduct]
    have hsplit :
        (∑ x : Fin n → ZMod p,
          (if x ∈ Kakeya.affineLine a b then (1 : ZMod p) else 0) *
            Matrix.pointHyperplane (ZMod p) (ZMod p) n x y) =
          ∑ x : Fin n → ZMod p,
            if x ∈ L then Matrix.pointHyperplane (ZMod p) (ZMod p) n x y else 0 := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hxL : x ∈ L
      · simp [hmem x, hxL]
      · simp [hmem x, hxL]
    rw [hsplit, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun x ↦ x ∈ L) = L := by
      ext x
      simp
    rw [hfilt, Finset.sum_image]
    · refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Matrix.pointHyperplane_apply]
      rfl
    · intro t₁ _ t₂ _ ht
      exact Kakeya.injOn_affineLine_of_ne_zero a hb ht
  rw [hsum_L]
  have hdot : ∀ t : ZMod p, (a + t • b) ⬝ᵥ y = a ⬝ᵥ y + t * (b ⬝ᵥ y) := by
    intro t
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  simp_rw [hdot]
  by_cases hby : b ⬝ᵥ y = 0
  · simp only [hby, mul_zero, add_zero, ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hay : a ⬝ᵥ y = 0
    · simp [hay]
    · simp [hay]
  · simp only [hby, ne_eq, not_false_eq_true, ↓reduceIte]
    let t₀ : ZMod p := -(a ⬝ᵥ y) * (b ⬝ᵥ y)⁻¹
    have hiff : ∀ t : ZMod p, a ⬝ᵥ y + t * (b ⬝ᵥ y) = 0 ↔ t = t₀ := by
      intro t
      constructor
      · intro ht
        have h1 : t * (b ⬝ᵥ y) = -(a ⬝ᵥ y) := eq_neg_of_add_eq_zero_right ht
        calc
          t = (t * (b ⬝ᵥ y)) * (b ⬝ᵥ y)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hby, mul_one]
          _ = t₀ := by rw [h1]
      · rintro rfl
        dsimp only [t₀]
        rw [mul_assoc, inv_mul_cancel₀ hby, mul_one, add_neg_cancel]
    have hsum_t₀ :
        (∑ t : ZMod p, if a ⬝ᵥ y + t * (b ⬝ᵥ y) = 0 then (1 : ZMod p) else 0) =
          ∑ t : ZMod p, if t = t₀ then (1 : ZMod p) else 0 :=
      Finset.sum_congr rfl fun t _ ↦ by simp only [hiff t]
    simp [hsum_t₀]

/-! ### 2. Prime-field Kakeya bound via `W_{p,n}` -/

private lemma card_projectivization_zmod_eq_one
    {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V] [Module (ZMod p) V]
    [Finite V] (hfin : 1 ≤ Module.finrank (ZMod p) V) :
    (Nat.card (ℙ (ZMod p) V) : ZMod p) = 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hcard := Projectivization.card' (k := ZMod p) (V := V)
  have hpow : Nat.card V = Nat.card (ZMod p) ^ Module.finrank (ZMod p) V :=
    Module.natCard_eq_pow_finrank
  rw [hpow, Nat.card_eq_fintype_card, ZMod.card] at hcard
  have hcast := congrArg (Nat.cast : ℕ → ZMod p) hcard
  have hd0 : Module.finrank (ZMod p) V ≠ 0 := by omega
  have hlhs : ((p ^ Module.finrank (ZMod p) V : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_pow, ZMod.natCast_self, zero_pow hd0]
  have hpm1 : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp1, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [hlhs, Nat.cast_add, Nat.cast_mul, hpm1, Nat.cast_one] at hcast
  linear_combination hcast

private lemma dotLeftLinear_finrank_ker
    {p : ℕ} [Fact p.Prime] {n : ℕ} {y : Fin n → ZMod p} (hy : y ≠ 0) :
    Module.finrank (ZMod p)
        (LinearMap.ker
          ({ toFun := fun v : Fin n → ZMod p ↦ v ⬝ᵥ y
             map_add' := fun u v ↦ add_dotProduct u v y
             map_smul' := fun c v ↦ smul_dotProduct c v y } :
            (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)) = n - 1 := by
  let φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun v ↦ v ⬝ᵥ y
      map_add' := fun u v ↦ add_dotProduct u v y
      map_smul' := fun c v ↦ smul_dotProduct c v y }
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have hval : φ (Pi.single i₀ 1) = y i₀ := by
    change (Pi.single i₀ (1 : ZMod p)) ⬝ᵥ y = y i₀
    rw [single_dotProduct, one_mul]
  have hne : LinearMap.range φ ≠ ⊥ := by
    intro hbot
    apply hi₀
    rw [← hval]
    have hmem : φ (Pi.single i₀ 1) ∈ (⊥ : Submodule (ZMod p) (ZMod p)) := by
      rw [← hbot]
      exact LinearMap.mem_range_self φ _
    exact (Submodule.mem_bot (ZMod p)).mp hmem
  have hpos : 0 < Module.finrank (ZMod p) (LinearMap.range φ) :=
    Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
  have hle : Module.finrank (ZMod p) (LinearMap.range φ) ≤ 1 := by
    calc
      Module.finrank (ZMod p) (LinearMap.range φ) ≤ Module.finrank (ZMod p) (ZMod p) :=
        Submodule.finrank_le _
      _ = 1 := Module.finrank_self (ZMod p)
  have hrng : Module.finrank (ZMod p) (LinearMap.range φ) = 1 := by omega
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [hrng, Module.finrank_pi, Fintype.card_fin] at hrn
  change 1 + Module.finrank (ZMod p) (LinearMap.ker φ) = n at hrn
  dsimp only [φ] at hrn
  have hn1 : 1 ≤ n := i₀.pos
  omega

private noncomputable def ringDirectionKerEquiv
    {p : ℕ} [Fact p.Prime] {n : ℕ} (y : Fin n → ZMod p) :
    { d : RingDirection p n // d.rep ⬝ᵥ y = 0 } ≃
      ℙ (ZMod p)
        (LinearMap.ker
          ({ toFun := fun v : Fin n → ZMod p ↦ v ⬝ᵥ y
             map_add' := fun u v ↦ add_dotProduct u v y
             map_smul' := fun c v ↦ smul_dotProduct c v y } :
            (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)) where
  toFun d :=
    Projectivization.mk (ZMod p) ⟨d.1.rep, d.2⟩
      fun h ↦ d.1.rep_ne_zero_of_prime (congrArg Subtype.val h)
  invFun :=
    Projectivization.lift
      (fun u ↦
        let hb : isRingDirectionVec p n u.1.1 :=
          isRingDirectionVec_of_ne_zero fun h ↦ u.2 (Subtype.ext h)
        let d := RingDirection.mk u.1.1 hb
        have hd : d.rep ⬝ᵥ y = 0 := by
          obtain ⟨c, hc⟩ := RingDirection.exists_smul_eq_rep u.1.1 hb
          have hu0 : u.1.1 ⬝ᵥ y = 0 := u.1.2
          rw [← hc, Units.smul_def, smul_dotProduct, smul_eq_mul, hu0, mul_zero]
        ⟨d, hd⟩)
      (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ t hab
        have ht : t ≠ 0 := by
          rintro rfl
          apply ha
          simpa using hab
        have hab_val : a.1 = t • b.1 := congrArg Subtype.val hab
        apply Subtype.ext
        dsimp only
        rw [RingDirection.mk_eq_mk_iff]
        refine ⟨(Units.mk0 t ht)⁻¹, ?_⟩
        rw [hab_val, show t • b.1 = (Units.mk0 t ht) • b.1 from rfl, inv_smul_smul])
  left_inv d := by
    rcases d with ⟨d, hd⟩
    dsimp only
    rw [Projectivization.lift_mk]
    exact Subtype.ext d.mk_rep
  right_inv w := by
    induction w using Projectivization.ind with | h u hu =>
    dsimp only
    rw [Projectivization.lift_mk, Projectivization.mk_eq_mk_iff]
    let hb := isRingDirectionVec_of_ne_zero fun h ↦ hu (Subtype.ext h)
    obtain ⟨c, hc⟩ := RingDirection.exists_smul_eq_rep u.1 hb
    refine ⟨c, ?_⟩
    exact Subtype.ext hc

private lemma sum_complHyperplaneIndicator_eq_one
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ZMod p) :
    (∑ d : RingDirection p n, if d.rep ⬝ᵥ y = 0 then (1 : ZMod p) else 0) = 1 := by
  have hsum_card :
      (∑ d : RingDirection p n, if d.rep ⬝ᵥ y = 0 then (1 : ZMod p) else 0) =
        ((Finset.univ.filter fun d : RingDirection p n ↦ d.rep ⬝ᵥ y = 0).card : ZMod p) := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const]
  rw [hsum_card]
  by_cases hy : y = 0
  · subst hy
    have hfilt :
        (Finset.univ.filter fun d : RingDirection p n ↦ d.rep ⬝ᵥ 0 = 0) = Finset.univ := by
      ext d
      simp
    rw [hfilt, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_congr (ringDirectionPrimeEquiv p n)]
    refine card_projectivization_zmod_eq_one ?_
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  · have hfilt_card :
        (Finset.univ.filter fun d : RingDirection p n ↦ d.rep ⬝ᵥ y = 0).card =
          Nat.card { d : RingDirection p n // d.rep ⬝ᵥ y = 0 } := by
      rw [← Fintype.card_subtype, Nat.card_eq_fintype_card]
    rw [hfilt_card, Nat.card_congr (ringDirectionKerEquiv y)]
    have hfin := dotLeftLinear_finrank_ker hy
    exact card_projectivization_zmod_eq_one (by omega)

/-- Over a prime field `ZMod p` with `1 ≤ n`, the hyperplane-complement indicator vectors
`fun y ↦ if d.rep ⬝ᵥ y ≠ 0 then (1 : ZMod p) else 0` (`d : RingDirection p n`) span a subspace of
dimension at least `(p + n - 2).choose (n - 1)`. -/
theorem finrank_span_complHyperplaneIndicator_ge
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n) :
    (p + n - 2).choose (n - 1) ≤
      Module.finrank (ZMod p)
        (Submodule.span (ZMod p)
          (Set.range fun d : RingDirection p n ↦
            fun y : Fin n → ZMod p ↦ if d.rep ⬝ᵥ y ≠ 0 then (1 : ZMod p) else 0)) := by
  classical
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · norm_num
    let e₀ : Fin 1 → ZMod p := fun _ ↦ 1
    have he₀ : isRingDirectionVec p 1 e₀ := isRingDirectionVec_of_ne_zero (by
      intro h0
      have := congrFun h0 0
      simp [e₀] at this)
    let d₀ := RingDirection.mk e₀ he₀
    let v₀ : (Fin 1 → ZMod p) → ZMod p := fun y ↦ if d₀.rep ⬝ᵥ y ≠ 0 then 1 else 0
    have hv₀_mem : v₀ ∈ Submodule.span (ZMod p) (Set.range fun d : RingDirection p 1 ↦
        fun y : Fin 1 → ZMod p ↦ if d.rep ⬝ᵥ y ≠ 0 then (1 : ZMod p) else 0) :=
      Submodule.subset_span ⟨d₀, rfl⟩
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hdot : d₀.rep ⬝ᵥ e₀ ≠ 0 := by
        have hne := RingDirection.rep_ne_zero_of_prime d₀
        have hrep0 : d₀.rep 0 ≠ 0 := by
          intro h
          apply hne
          ext i
          fin_cases i
          exact h
        simpa [dotProduct, e₀] using hrep0
      have := congrFun h0 e₀
      simp [v₀, hdot] at this
    refine ⟨d₀, fun h0 ↦ hv₀_ne ?_⟩
    ext y
    have := congrFun h0 y
    simpa [v₀] using this
  · let W := Matrix.pointHyperplane (ZMod p) (ZMod p) n
    let A : Matrix (RingDirection p n) (Fin n → ZMod p) (ZMod p) :=
      Matrix.of fun d y ↦ if d.rep ⬝ᵥ y ≠ 0 then 1 else 0
    let J : Matrix (RingDirection p n) (Fin n → ZMod p) (ZMod p) := Matrix.of fun _ _ ↦ 1
    let A' := J - A
    have hA'_row : ∀ d : RingDirection p n, A'.row d = W.row d.rep := by
      intro d
      ext y
      simp only [A', Matrix.row_apply, Matrix.sub_apply, J, A, Matrix.of_apply,
        W, Matrix.pointHyperplane_apply]
      by_cases hdy : d.rep ⬝ᵥ y = 0 <;> simp [hdy]
    have hW_mem : ∀ x : Fin n → ZMod p, W.row x ∈ Submodule.span (ZMod p) (Set.range A'.row) := by
      intro x
      by_cases hx : x = 0
      · subst hx
        have hsum : ∑ d : RingDirection p n, A'.row d = W.row 0 := by
          ext y
          simp only [Finset.sum_apply, hA'_row, Matrix.row_apply, W, Matrix.pointHyperplane_apply,
            zero_dotProduct, ↓reduceIte]
          exact sum_complHyperplaneIndicator_eq_one hn2 y
        rw [← hsum]
        exact Submodule.sum_mem _ fun d _ ↦ Submodule.subset_span ⟨d, rfl⟩
      · let hb := isRingDirectionVec_of_ne_zero hx
        let d := RingDirection.mk x hb
        obtain ⟨u, hu⟩ := RingDirection.exists_smul_eq_rep x hb
        have hrow : W.row x = A'.row d := by
          ext y
          rw [hA'_row d, Matrix.row_apply, Matrix.row_apply, ← hu]
          exact (Matrix.pointHyperplane_smul_row_of_isUnit u x y).symm
        rw [hrow]
        exact Submodule.subset_span ⟨d, rfl⟩
    have hW_le : W.rank ≤ A'.rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
      refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
      rintro _ ⟨x, rfl⟩
      exact hW_mem x
    have hJ_rank : J.rank ≤ 1 := by
      rw [Matrix.rank_eq_finrank_span_row]
      have hsub : Submodule.span (ZMod p) (Set.range J.row) ≤
          Submodule.span (ZMod p) ({fun _ : Fin n → ZMod p ↦ (1 : ZMod p)} :
            Set ((Fin n → ZMod p) → ZMod p)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨d, rfl⟩
        exact Submodule.subset_span (Set.mem_singleton_iff.mpr rfl)
      exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans (by simp))
    have hA'_le : A'.rank ≤ J.rank + A.rank := by
      rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
        Matrix.rank_eq_finrank_span_row]
      have hsub : Submodule.span (ZMod p) (Set.range A'.row) ≤
          Submodule.span (ZMod p) (Set.range J.row) ⊔
            Submodule.span (ZMod p) (Set.range A.row) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨d, rfl⟩
        have hrow : A'.row d = J.row d - A.row d := rfl
        rw [hrow]
        exact Submodule.sub_mem _
          (Submodule.mem_sup_left (Submodule.subset_span ⟨d, rfl⟩))
          (Submodule.mem_sup_right (Submodule.subset_span ⟨d, rfl⟩))
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.span (ZMod p) (Set.range J.row))
        (Submodule.span (ZMod p) (Set.range A.row))
      have hmono := Submodule.finrank_mono hsub
      omega
    have hW_eq : W.rank = (p + n - 2).choose (n - 1) + 1 :=
      Matrix.rank_pointHyperplane_zmod_prime p hn
    have hA_eq : A.rank = Module.finrank (ZMod p)
        (Submodule.span (ZMod p)
          (Set.range fun d : RingDirection p n ↦
            fun y : Fin n → ZMod p ↦ if d.rep ⬝ᵥ y ≠ 0 then (1 : ZMod p) else 0)) :=
      Matrix.rank_eq_finrank_span_row A
    omega

/-- Prime-field Kakeya lower bound: every Kakeya set `S ⊆ (Fin n → ZMod p)` (`p` prime, `1 ≤ n`)
has cardinality at least `(p + n - 2).choose (n - 1)`. -/
theorem card_ge_choose_of_isKakeyaSet_prime
    {p : ℕ} [Fact p.Prime] {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (Fin n → ZMod p)} (hS : Kakeya.IsKakeyaSet (S : Set (Fin n → ZMod p))) :
    (p + n - 2).choose (n - 1) ≤ S.card := by
  classical
  have hS' : IsRingKakeyaSet p n S := (isRingKakeyaSet_iff_prime S).mpr hS
  let M := lineMatrix (ZMod p) S hS'
  let W := Matrix.pointHyperplane (ZMod p) (ZMod p) n
  let A : Matrix (RingDirection p n) (Fin n → ZMod p) (ZMod p) :=
    Matrix.of fun d y ↦ if d.rep ⬝ᵥ y ≠ 0 then 1 else 0
  have hMW : M * W = A := by
    ext d y
    have hrow : M.row d = fun x ↦
        if x ∈ Kakeya.affineLine (chosenBasepoint S hS' d) d.rep then (1 : ZMod p) else 0 := by
      ext x
      simp only [M, Matrix.row_apply, lineMatrix_apply]
      by_cases hx : x ∈ chosenLine S hS' d
      · have hx' : x ∈ Kakeya.affineLine (chosenBasepoint S hS' d) d.rep :=
          (mem_chosenLine_iff S hS' d x).mp hx
        simp [hx, hx']
      · have hx' : x ∉ Kakeya.affineLine (chosenBasepoint S hS' d) d.rep := by
          intro h
          exact hx ((mem_chosenLine_iff S hS' d x).mpr h)
        simp [hx, hx']
    have hmul : (M * W) d y = (M.row d ᵥ* W) y := by
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [hmul, hrow, vecMul_pointHyperplane_lineIndicator (RingDirection.rep_ne_zero_of_prime d)]
    simp [A]
  have hA_eq : A.rank = Module.finrank (ZMod p)
      (Submodule.span (ZMod p)
        (Set.range fun d : RingDirection p n ↦
          fun y : Fin n → ZMod p ↦ if d.rep ⬝ᵥ y ≠ 0 then (1 : ZMod p) else 0)) :=
    Matrix.rank_eq_finrank_span_row A
  have hA_ge := finrank_span_complHyperplaneIndicator_ge (p := p) hn
  rw [← hA_eq, ← hMW] at hA_ge
  have hMW_le : (M * W).rank ≤ M.rank := Matrix.rank_mul_le_left M W
  have hM_le : M.rank ≤ S.card := card_ge_rank_lineMatrix S hS'
  omega

/-! ### 3. Warm-up Kakeya bound over `ZMod (p * q)` -/

/-- Multiplying a Kronecker product of two row vectors by a Kronecker product of two matrices
factors entrywise via `vecMul`. -/
theorem kroneckerVec_vecMul_kronecker
    {F m₁ m₂ n₁ n₂ : Type*} [CommSemiring F] [Fintype m₁] [Fintype m₂]
    (u : m₁ → F) (w : m₂ → F) (A : Matrix m₁ n₁ F) (B : Matrix m₂ n₂ F) :
    (fun x : m₁ × m₂ ↦ u x.1 * w x.2) ᵥ* (A ⊗ₖ B) =
      fun y : n₁ × n₂ ↦ (u ᵥ* A) y.1 * (w ᵥ* B) y.2 := by
  let U : Matrix Unit m₁ F := Matrix.of fun _ ↦ u
  let V : Matrix Unit m₂ F := Matrix.of fun _ ↦ w
  have h := congrArg (fun M : Matrix (Unit × Unit) (n₁ × n₂) F ↦ M ((), ()))
    (kronecker_mul_kronecker U V A B)
  ext y
  have hy := congrFun h y
  simpa [U, V, Matrix.mul_apply, Matrix.vecMul, dotProduct] using hy

private lemma rank_submatrix_equiv_right
    {F r c₁ c₂ : Type*} [Field F] [Finite r] [Fintype c₁] [Fintype c₂]
    (M : Matrix r c₁ F) (e : c₂ ≃ c₁) :
    (M.submatrix id e).rank = M.rank := by
  let T : (c₁ → F) ≃ₗ[F] (c₂ → F) :=
    { toFun := fun f c ↦ f (e c)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun g c ↦ g (e.symm c)
      left_inv := fun f ↦ by ext c; simp
      right_inv := fun g ↦ by ext c; simp }
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have himg :
      (Submodule.span F (Set.range M.row)).map T.toLinearMap =
        Submodule.span F (Set.range (M.submatrix id e).row) := by
    rw [Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨M.row i, ⟨i, rfl⟩, rfl⟩
  rw [← himg, T.finrank_map_eq]

/-- Fixed-dimension warm-up Kakeya lower bound over `ZMod (p * q)` for distinct primes `p ≠ q` and
`1 ≤ n`: every ring Kakeya set `S ⊆ (Fin n → ZMod (p * q))` satisfies
`((p + n - 2).choose (n - 1) : ℝ) * ((q : ℝ) ^ (n - 1) / (2 : ℝ) ^ n) ≤ (S.card : ℝ)`. -/
theorem card_ge_choose_mul_pow_of_isRingKakeyaSet_mul_primes
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n → ZMod (p * q))}
    (hS : IsRingKakeyaSet (p * q) n S) :
    ((p + n - 2).choose (n - 1) : ℝ) * ((q : ℝ) ^ (n - 1) / (2 : ℝ) ^ n) ≤ (S.card : ℝ) := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have hq0 : q ≠ 0 := hq_prime.ne_zero
  let _ : NeZero (p * q) := ⟨mul_ne_zero hp0 hq0⟩
  have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  let e : (Fin n → ZMod (p * q)) ≃ (Fin n → ZMod p) × (Fin n → ZMod q) :=
    (chineseRemainderVec n hcop).toEquiv
  let M := lineMatrix (ZMod p) S hS
  let M_crt : Matrix (RingDirection (p * q) n) ((Fin n → ZMod p) × (Fin n → ZMod q)) (ZMod p) :=
    M.submatrix id e.symm
  let W := Matrix.pointHyperplane (ZMod p) (ZMod p) n
  let Iq : Matrix (Fin n → ZMod q) (Fin n → ZMod q) (ZMod p) := 1
  let P := M_crt * (W ⊗ₖ Iq)
  let complInd : RingDirection p n → (Fin n → ZMod p) → ZMod p :=
    fun c y ↦ if c.rep ⬝ᵥ y ≠ 0 then 1 else 0
  let lineIndQ : RingDirection p n → RingDirection q n → (Fin n → ZMod q) → ZMod p :=
    fun c b_q y₂ ↦
      if y₂ ∈ chosenLineRight hp0 hq0 hcop S hS
          ((ringDirectionProdEquiv hp0 hq0 hcop).symm (c, b_q))
      then 1 else 0
  have hP_row : ∀ d : RingDirection (p * q) n,
      P.row d =
        let dpq := ringDirectionProdEquiv hp0 hq0 hcop d
        fun ij ↦ complInd dpq.1 ij.1 * lineIndQ dpq.1 dpq.2 ij.2 := by
    intro d
    let u_d : (Fin n → ZMod p) → ZMod p :=
      fun x₁ ↦ if x₁ ∈ chosenLineLeft hp0 hq0 hcop S hS d then 1 else 0
    let w_d : (Fin n → ZMod q) → ZMod p :=
      fun x₂ ↦ if x₂ ∈ chosenLineRight hp0 hq0 hcop S hS d then 1 else 0
    have hM_crt_row : M_crt.row d = fun x ↦ u_d x.1 * w_d x.2 := by
      ext ⟨x₁, x₂⟩
      let x := e.symm (x₁, x₂)
      have hex : chineseRemainderVec n hcop x = (x₁, x₂) := e.apply_symm_apply (x₁, x₂)
      have h1 : (chineseRemainderVec n hcop x).1 = x₁ := congrArg Prod.fst hex
      have h2 : (chineseRemainderVec n hcop x).2 = x₂ := congrArg Prod.snd hex
      simp only [M_crt, Matrix.row_apply, Matrix.submatrix_apply, id_eq, M, lineMatrix_apply]
      rw [chosenLine_indicator_chineseRemainder (ZMod p) hp0 hq0 hcop S hS d x]
      simp only [u_d, w_d, h1, h2]
    have hP_eq : P.row d = M_crt.row d ᵥ* (W ⊗ₖ Iq) := by
      ext ij
      simp [P, Matrix.mul_apply, Matrix.vecMul, dotProduct]
    rw [hP_eq, hM_crt_row, kroneckerVec_vecMul_kronecker]
    have hu_mul : u_d ᵥ* W = complInd (ringDirectionProdEquiv hp0 hq0 hcop d).1 := by
      obtain ⟨a₁, ha₁⟩ := chosenLineLeft_eq_affineLine hp0 hq0 hcop S hS d
      have hu_eq : u_d = fun x₁ ↦
          if x₁ ∈ Kakeya.affineLine a₁ (ringDirectionProdEquiv hp0 hq0 hcop d).1.rep
          then (1 : ZMod p) else 0 := by
        ext x₁
        have hmem : x₁ ∈ chosenLineLeft hp0 hq0 hcop S hS d ↔
            x₁ ∈ Kakeya.affineLine a₁ (ringDirectionProdEquiv hp0 hq0 hcop d).1.rep := by
          rw [← Finset.mem_coe, ha₁]
        by_cases h₁ : x₁ ∈ chosenLineLeft hp0 hq0 hcop S hS d
        · have h₂ := hmem.mp h₁
          simp only [u_d, h₁, h₂, ite_true]
        · have h₂ := mt hmem.mpr h₁
          simp only [u_d, h₁, h₂, ite_false]
      rw [hu_eq, vecMul_pointHyperplane_lineIndicator
        (RingDirection.rep_ne_zero_of_prime (ringDirectionProdEquiv hp0 hq0 hcop d).1)]
    have hw_mul : w_d ᵥ* Iq = lineIndQ (ringDirectionProdEquiv hp0 hq0 hcop d).1
        (ringDirectionProdEquiv hp0 hq0 hcop d).2 := by
      rw [Matrix.vecMul_one]
      ext y₂
      simp [w_d, lineIndQ]
    rw [hu_mul, hw_mul]
  let r₁ := (p + n - 2).choose (n - 1)
  have hr₁ : r₁ ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range complInd)) :=
    finrank_span_complHyperplaneIndicator_ge hn
  obtain ⟨f, hfmem, _, hfli⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq (ZMod p) (Set.range complInd)
  let v : Fin r₁ → (Fin n → ZMod p) → ZMod p := fun t ↦ f (Fin.castLE hr₁ t)
  have hvli : LinearIndependent (ZMod p) v := hfli.comp _ (Fin.castLE_injective hr₁)
  have hvmem : ∀ t : Fin r₁, ∃ c : RingDirection p n, complInd c = v t := fun t ↦ hfmem _
  choose c_idx hc_idx using hvmem
  let B : Fin r₁ → Set ((Fin n → ZMod q) → ZMod p) :=
    fun t ↦ Set.range (lineIndQ (c_idx t))
  let k := Nat.ceil ((q : ℝ) ^ (n - 1) / (2 : ℝ) ^ n)
  have hB : ∀ t : Fin r₁, k ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (B t)) := by
    intro t
    let L_c : RingDirection q n → Finset (Fin n → ZMod q) :=
      fun b_q ↦ chosenLineRight hp0 hq0 hcop S hS
        ((ringDirectionProdEquiv hp0 hq0 hcop).symm (c_idx t, b_q))
    have hL_c : ∀ b_q : RingDirection q n, ∃ a₂ : Fin n → ZMod q,
        (L_c b_q : Set (Fin n → ZMod q)) = Kakeya.affineLine a₂ b_q.rep := by
      intro b_q
      obtain ⟨a₂, ha₂⟩ := chosenLineRight_eq_affineLine hp0 hq0 hcop S hS
        ((ringDirectionProdEquiv hp0 hq0 hcop).symm (c_idx t, b_q))
      rw [(ringDirectionProdEquiv hp0 hq0 hcop).apply_symm_apply] at ha₂
      exact ⟨a₂, ha₂⟩
    let S_c : Finset (Fin n → ZMod q) := Finset.univ.biUnion L_c
    have hS_c_ring : IsRingKakeyaSet q n S_c := isRingKakeyaSet_biUnion_lines L_c hL_c
    have hS_c_kak : Kakeya.IsKakeyaSet (S_c : Set (Fin n → ZMod q)) :=
      (isRingKakeyaSet_iff_prime S_c).mp hS_c_ring
    have hdkss := Kakeya.card_ge_of_isKakeyaSet hn hS_c_kak
    rw [ZMod.card q] at hdkss
    have hq_pos : (0 : ℝ) < q := by positivity
    have h2_le_q : (2 : ℝ) ≤ q := by exact_mod_cast hq_prime.two_le
    have hden_pos : 0 < 2 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2_le_q
      linarith
    have hden_le : 2 - 1 / (q : ℝ) ≤ 2 := by
      have : 0 < 1 / (q : ℝ) := by positivity
      linarith
    have hpow_le : (2 - 1 / (q : ℝ)) ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ hden_pos.le hden_le n
    have hsc_ge : (q : ℝ) ^ n / (2 : ℝ) ^ n ≤ (S_c.card : ℝ) := by
      calc
        (q : ℝ) ^ n / (2 : ℝ) ^ n ≤ (q : ℝ) ^ n / (2 - 1 / (q : ℝ)) ^ n :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hden_pos n) hpow_le
        _ ≤ (S_c.card : ℝ) := hdkss
    let M_c : Matrix (RingDirection q n) (Fin n → ZMod q) (ZMod p) :=
      Matrix.of fun b_q y₂ ↦ if y₂ ∈ L_c b_q then 1 else 0
    have hsc_le : S_c.card ≤ q * M_c.rank :=
      card_biUnion_lines_le_mul_rank (F := ZMod p) L_c hL_c
    have hsc_leR : (S_c.card : ℝ) ≤ (q : ℝ) * (M_c.rank : ℝ) := by exact_mod_cast hsc_le
    have hpow_split : (q : ℝ) ^ n = (q : ℝ) * (q : ℝ) ^ (n - 1) := by
      conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    have hreal : (q : ℝ) ^ (n - 1) / (2 : ℝ) ^ n ≤ (M_c.rank : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hmul : (q : ℝ) * (q : ℝ) ^ (n - 1) ≤ (q : ℝ) * ((M_c.rank : ℝ) * (2 : ℝ) ^ n) := by
        calc
          (q : ℝ) * (q : ℝ) ^ (n - 1) = (q : ℝ) ^ n := hpow_split.symm
          _ ≤ (S_c.card : ℝ) * (2 : ℝ) ^ n := (div_le_iff₀ (by positivity)).mp hsc_ge
          _ ≤ ((q : ℝ) * (M_c.rank : ℝ)) * (2 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right hsc_leR (by positivity)
          _ = (q : ℝ) * ((M_c.rank : ℝ) * (2 : ℝ) ^ n) := by ring
      exact le_of_mul_le_mul_left hmul hq_pos
    have hk_le : k ≤ M_c.rank := Nat.ceil_le.mpr hreal
    have hMc_eq : M_c.rank = Module.finrank (ZMod p) (Submodule.span (ZMod p) (B t)) := by
      rw [Matrix.rank_eq_finrank_span_row]
      rfl
    omega
  have htensor := finrank_span_kroneckerVec_ge hvli B hB
  simp only [Fintype.card_fin] at htensor
  have hsub :
      Submodule.span (ZMod p)
          {z : (Fin n → ZMod p) × (Fin n → ZMod q) → ZMod p |
            ∃ t : Fin r₁, ∃ y ∈ B t, z = fun ij ↦ v t ij.1 * y ij.2} ≤
        Submodule.span (ZMod p) (Set.range P.row) := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨t, y, ⟨b_q, rfl⟩, rfl⟩
    let d := (ringDirectionProdEquiv hp0 hq0 hcop).symm (c_idx t, b_q)
    refine Submodule.subset_span ⟨d, ?_⟩
    rw [hP_row d, (ringDirectionProdEquiv hp0 hq0 hcop).apply_symm_apply]
    dsimp only
    rw [hc_idx t]
  have hP_le : P.rank ≤ M_crt.rank := Matrix.rank_mul_le_left M_crt (W ⊗ₖ Iq)
  have hMcrt_eq : M_crt.rank = M.rank := rank_submatrix_equiv_right M e.symm
  have hM_le : M.rank ≤ S.card := card_ge_rank_lineMatrix S hS
  have hrank_ge : r₁ * k ≤ S.card := by
    calc
      r₁ * k ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p)
          {z : (Fin n → ZMod p) × (Fin n → ZMod q) → ZMod p |
            ∃ t : Fin r₁, ∃ y ∈ B t, z = fun ij ↦ v t ij.1 * y ij.2}) := htensor
      _ ≤ Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range P.row)) :=
          Submodule.finrank_mono hsub
      _ = P.rank := (Matrix.rank_eq_finrank_span_row P).symm
      _ ≤ M_crt.rank := hP_le
      _ = M.rank := hMcrt_eq
      _ ≤ S.card := hM_le
  have hrank_geR : ((r₁ : ℝ) * (k : ℝ)) ≤ (S.card : ℝ) := by exact_mod_cast hrank_ge
  have hk_ge : (q : ℝ) ^ (n - 1) / (2 : ℝ) ^ n ≤ (k : ℝ) := Nat.le_ceil _
  calc
    (r₁ : ℝ) * ((q : ℝ) ^ (n - 1) / (2 : ℝ) ^ n) ≤ (r₁ : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_left hk_ge (by positivity)
    _ ≤ (S.card : ℝ) := hrank_geR

private lemma descFactorial_ge_pow {p k : ℕ} (hp : 1 ≤ p) :
    p ^ k ≤ ((p - 1) + k).descFactorial k := by
  rw [Nat.descFactorial_eq_prod_range]
  have hle : ∀ j ∈ Finset.range k, p ≤ (p - 1) + k - j := by
    intro j hj
    rw [Finset.mem_range] at hj
    omega
  calc
    p ^ k = ∏ _j ∈ Finset.range k, p := by simp
    _ ≤ ∏ j ∈ Finset.range k, ((p - 1) + k - j) :=
        Finset.prod_le_prod (s := Finset.range k) fun j hj ↦ hle j hj

/-- Warm-up Kakeya bound over `ZMod (p * q)`: for every `ε > 0` and `1 ≤ n`, there exists a
constant `C > 0` depending only on `n` and `ε` such that every ring Kakeya set
`S ⊆ (Fin n → ZMod (p * q))` for distinct primes `p ≠ q` satisfies
`C * (p * q) ^ (n - ε) ≤ S.card`. -/
theorem exists_const_card_ge_of_isRingKakeyaSet_mul_primes
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : ℕ) [Fact p.Prime] [Fact q.Prime], p ≠ q →
      ∀ S : Finset (Fin n → ZMod (p * q)), IsRingKakeyaSet (p * q) n S →
        C * ((p * q : ℝ) ^ ((n : ℝ) - ε)) ≤ (S.card : ℝ) := by
  obtain ⟨t₀, ht₀⟩ := exists_nat_one_div_lt hε
  let t : ℕ := t₀ + 1
  have ht_pos : (0 : ℝ) < t := by positivity
  have ht_le : (1 : ℝ) / t ≤ ε := by simpa [t] using ht₀.le
  let m : ℕ := t * n
  have hm : 1 ≤ m := Nat.mul_pos (Nat.succ_pos t₀) hn
  let K : ℝ := ((m - 1).factorial : ℝ) * (2 : ℝ) ^ m
  have hK_pos : 0 < K := by positivity
  let C : ℝ := (K⁻¹) ^ (1 / (t : ℝ))
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun p q _ _ hpq S hS ↦ ?_⟩
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hcop : p.Coprime q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  have hsqf : Squarefree (p * q) :=
    (Nat.squarefree_mul hcop).mpr ⟨hp_prime.squarefree, hq_prime.squarefree⟩
  have hpowS := isRingKakeyaSet_powSet (t := t) hsqf hn hS
  have hbase := card_ge_choose_mul_pow_of_isRingKakeyaSet_mul_primes hpq hm hpowS
  rw [card_powSet] at hbase
  have hchoose_nat : p ^ (m - 1) ≤ (m - 1).factorial * (p + m - 2).choose (m - 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    have heq : p - 1 + (m - 1) = p + m - 2 := by
      have := hp_prime.one_le
      omega
    rw [← heq]
    exact descFactorial_ge_pow hp_prime.one_le
  have hchoose_real :
      (p : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) ≤ ((p + m - 2).choose (m - 1) : ℝ) := by
    rw [div_le_iff₀ (by positivity), mul_comm]
    exact_mod_cast hchoose_nat
  have hq_nonneg : 0 ≤ (q : ℝ) ^ (m - 1) / (2 : ℝ) ^ m := by positivity
  have hcomb : K⁻¹ * (p * q : ℝ) ^ (m - 1) ≤ (S.card : ℝ) ^ t := by
    calc
      K⁻¹ * (p * q : ℝ) ^ (m - 1)
        = ((p : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) * ((q : ℝ) ^ (m - 1) / (2 : ℝ) ^ m) := by
            dsimp only [K]
            rw [mul_pow]
            ring
      _ ≤ ((p + m - 2).choose (m - 1) : ℝ) * ((q : ℝ) ^ (m - 1) / (2 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right hchoose_real hq_nonneg
      _ ≤ ((S.card ^ t : ℕ) : ℝ) := hbase
      _ = (S.card : ℝ) ^ t := by push_cast; rfl
  have hrpow :
      (K⁻¹ * (p * q : ℝ) ^ (m - 1)) ^ (1 / (t : ℝ)) ≤ ((S.card : ℝ) ^ t) ^ (1 / (t : ℝ)) :=
    Real.rpow_le_rpow (by positivity) hcomb (by positivity)
  have hS_pow : ((S.card : ℝ) ^ t) ^ (1 / (t : ℝ)) = (S.card : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel ht_pos.ne', Real.rpow_one]
  have hpq_ge_one : (1 : ℝ) ≤ (p * q : ℝ) := by
    have : 1 ≤ p * q := Nat.mul_pos hp_prime.pos hq_prime.pos
    exact_mod_cast this
  have hbase_rpow :
      (K⁻¹ * (p * q : ℝ) ^ (m - 1)) ^ (1 / (t : ℝ)) =
        C * (p * q : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (t : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast ((p * q : ℝ)) (m - 1),
      ← Real.rpow_mul (by positivity), mul_one_div]
  have hexp_le : (n : ℝ) - ε ≤ ((m - 1 : ℕ) : ℝ) / (t : ℝ) := by
    have hm_cast : ((m - 1 : ℕ) : ℝ) = (t : ℝ) * (n : ℝ) - 1 := by
      have : m = t * n := rfl
      rw [Nat.cast_sub hm]
      push_cast [this]
      ring
    rw [hm_cast, sub_div, mul_div_cancel_left₀ _ ht_pos.ne']
    linarith
  have hrpow_exp :
      (p * q : ℝ) ^ ((n : ℝ) - ε) ≤ (p * q : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (t : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hpq_ge_one hexp_le
  calc
    C * ((p * q : ℝ) ^ ((n : ℝ) - ε))
      ≤ C * ((p * q : ℝ) ^ (((m - 1 : ℕ) : ℝ) / (t : ℝ))) :=
        mul_le_mul_of_nonneg_left hrpow_exp hC_pos.le
    _ = (K⁻¹ * (p * q : ℝ) ^ (m - 1)) ^ (1 / (t : ℝ)) := hbase_rpow.symm
    _ ≤ ((S.card : ℝ) ^ t) ^ (1 / (t : ℝ)) := hrpow
    _ = (S.card : ℝ) := hS_pow

end

end Papers.arxiv_2011_11225
