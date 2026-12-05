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
public import Papers.arxiv_2011_11225.Crank
public import PaperLib.Algebra.MvPolynomial.MultiplicityBounds
public import PaperLib.Combinatorics.Additive.FiniteFieldKakeya

import PaperLib.Algebra.MvPolynomial.HasseDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Tight Kakeya Bounds for General Square-Free Moduli `ZMod N`

This module formalizes the tight lower bound, the Saraf–Sudan-type product upper bound, and the
resolution of the Kakeya set conjecture over `ZMod N` for general square-free integers `N`
(`arXiv:2011.11225`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `deltaDim`, `bigDeltaDim`, `finrank_homogeneousSubmodule_eq_deltaDim`: polynomial space
  dimensions `δ_{n, d} = choose (n + d - 1) (n - 1)` and `Δ_{n, d} = choose (n + d) n`.
* `evalMap`, `evalPointMap`: Hasse-derivative evaluation linear maps over `ZMod p`.
* `exists_left_factor_of_ker_le`, `evalPointMap_eq_zero_of_evalLine_eq_zero`, `decodingMatrix`:
  matrix left-factoring lemma, line-to-direction Hasse vanishing, and decoding matrices `C^k_L`.
* `rankSizeProject`, `crankCparameterBound`, `crankBparameterBound`,
  `finiteK_isRingKakeyaSet_bound`: the three inductive claims and finite-degree inequality.
* `card_ge_of_squarefree_isRingKakeyaSet`, `card_ge_div_two_pow_of_squarefree_isRingKakeyaSet`:
  the tight lower bound `N^n / ∏ p ∣ N, (2 - 1 / p)^n ≤ |S|` and its `N^n / 2^(rn)` corollary.
* `exists_isRingKakeyaSet_squarefree_card_le`: product Saraf–Sudan upper bound for square-free
  moduli.
* `squarefreeKakeyaConjecture_holds`: proof of `SquarefreeKakeyaConjecture`.

## Source correspondence

* Section 4: definitions of `δ_{n,d}`, `Δ_{n,d}`, `EVAL_A^m`, Lemma 4.5
  (Claims 4.6–4.7), Claims 4.11–4.13, and the proof of Theorem 1.4.
* Section 1: Theorem 1.4, Theorem 1.5, and square-free Conjecture 1.3.
-/

namespace Papers.arxiv_2011_11225

open scoped Kronecker Matrix Topology

public section

/-! ### 1. Polynomial space dimensions and Hasse evaluation maps -/

/-- Dimension `choose (n + d - 1) (n - 1)` of homogeneous `n`-variate polynomials of degree `d`. -/
def deltaDim (n d : ℕ) : ℕ :=
  (n + d - 1).choose (n - 1)

/-- Definitional unfolding of `deltaDim`. -/
theorem deltaDim_def (n d : ℕ) : deltaDim n d = (n + d - 1).choose (n - 1) := by rfl

/-- Dimension `choose (n + d) n` of `n`-variate polynomials of total degree at most `d`. -/
def bigDeltaDim (n d : ℕ) : ℕ :=
  (n + d).choose n

/-- Definitional unfolding of `bigDeltaDim`. -/
theorem bigDeltaDim_def (n d : ℕ) : bigDeltaDim n d = (n + d).choose n := by rfl

/-- Canonical `Fintype` instance on multi-indices `Fin n →₀ ℕ` of degree strictly below `m`. -/
noncomputable scoped instance instFintypeFinsuppDegreeLt (n m : ℕ) :
    Fintype {j : Fin n →₀ ℕ // j.degree < m} :=
  @Fintype.ofFinite _ (by
    refine Finite.of_injective (f := fun j (i : Fin n) ↦
      (⟨j.1 i, Nat.lt_of_le_of_lt
        (by
          rw [Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
        j.2⟩ : Fin m)) ?_
    intro a b hab
    ext i
    exact congrArg Fin.val (congrFun hab i))

/-- Canonical `Fintype` instance on multi-indices `Fin n →₀ ℕ` of exact degree `d`. -/
noncomputable scoped instance instFintypeFinsuppDegreeEq (n d : ℕ) :
    Fintype {s : Fin n →₀ ℕ // s.degree = d} :=
  @Fintype.ofFinite _
    (Finite.of_injective
      (fun s : {s : Fin n →₀ ℕ // s.degree = d} ↦
        (⟨s.1, Nat.lt_succ_of_le s.2.le⟩ : {s : Fin n →₀ ℕ // s.degree < d + 1}))
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

/-- When `1 ≤ n`, `{j : Fin n →₀ ℕ // j.degree < m}` has cardinality `(m + n - 1).choose n`. -/
theorem card_finsupp_degree_lt {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Fintype.card {j : Fin n →₀ ℕ // j.degree < m} = (m + n - 1).choose n := by
  rw [← Nat.card_eq_fintype_card]
  exact MvPolynomial.natCard_fin_degree_lt hn m

/-- Over any field `F`, the space of degree-`d` homogeneous polynomials in `n ≥ 1` variables has
dimension `deltaDim n d`. -/
theorem finrank_homogeneousSubmodule_eq_deltaDim (F : Type*) [Field F] {n : ℕ} (hn : 1 ≤ n)
    (d : ℕ) :
    Module.finrank F (MvPolynomial.homogeneousSubmodule (Fin n) F d) = deltaDim n d := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq,
    deltaDim_def]
  have hle : d ≤ n + d - 1 := by omega
  have hsub : n + d - 1 - d = n - 1 := by omega
  rw [← Nat.choose_symm hle, hsub]

/-- When `1 ≤ n`, `{s : Fin n →₀ ℕ // s.degree = d}` has cardinality `deltaDim n d`. -/
theorem card_finsupp_degree_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    Fintype.card {s : Fin n →₀ ℕ // s.degree = d} = deltaDim n d := by
  rw [← Nat.card_eq_fintype_card,
    ← Module.finrank_eq_nat_card_basis (TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ℚ) d)]
  exact finrank_homogeneousSubmodule_eq_deltaDim ℚ hn d

/-- Linear map evaluating all Hasse derivatives of weight `< m` on a finite subset `A` of
`Fin n → ZMod p`. -/
noncomputable def evalMap (p n m : ℕ) (A : Finset (Fin n → ZMod p)) :
    MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p]
      ((A × {j : Fin n →₀ ℕ // j.degree < m}) → ZMod p) where
  toFun f xj := MvPolynomial.eval xj.1.1 (MvPolynomial.hasseDeriv xj.2.1 f)
  map_add' f g := by
    ext xj
    simp [map_add]
  map_smul' c f := by
    ext xj
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- Definitional unfolding of `evalMap`. -/
theorem evalMap_def (p n m : ℕ) (A : Finset (Fin n → ZMod p))
    (f : MvPolynomial (Fin n) (ZMod p)) :
    evalMap p n m A f =
      fun xj ↦ MvPolynomial.eval xj.1.1 (MvPolynomial.hasseDeriv xj.2.1 f) := by rfl

/-- Evaluation formula for `evalMap`. -/
@[simp]
theorem evalMap_apply (p n m : ℕ) (A : Finset (Fin n → ZMod p))
    (f : MvPolynomial (Fin n) (ZMod p)) (xj : A × {j : Fin n →₀ ℕ // j.degree < m}) :
    evalMap p n m A f xj = MvPolynomial.eval xj.1.1 (MvPolynomial.hasseDeriv xj.2.1 f) := by rfl

/-- Linear map evaluating all Hasse derivatives of weight `< m` at a single point
`x : Fin n → ZMod p`. -/
noncomputable def evalPointMap (p n m : ℕ) (x : Fin n → ZMod p) :
    MvPolynomial (Fin n) (ZMod p) →ₗ[ZMod p] ({j : Fin n →₀ ℕ // j.degree < m} → ZMod p) where
  toFun f j := MvPolynomial.eval x (MvPolynomial.hasseDeriv j.1 f)
  map_add' f g := by
    ext j
    simp [map_add]
  map_smul' c f := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

/-- Definitional unfolding of `evalPointMap`. -/
theorem evalPointMap_def (p n m : ℕ) (x : Fin n → ZMod p)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    evalPointMap p n m x f =
      fun j ↦ MvPolynomial.eval x (MvPolynomial.hasseDeriv j.1 f) := by rfl

/-- Evaluation formula for `evalPointMap`. -/
@[simp]
theorem evalPointMap_apply (p n m : ℕ) (x : Fin n → ZMod p)
    (f : MvPolynomial (Fin n) (ZMod p)) (j : {j : Fin n →₀ ℕ // j.degree < m}) :
    evalPointMap p n m x f j = MvPolynomial.eval x (MvPolynomial.hasseDeriv j.1 f) := by rfl

/-- `evalPointMap p n m x f = 0` holds if and only if `f` vanishes at `x` to order at least `m`. -/
theorem evalPointMap_eq_zero_iff_le_orderAt (p n m : ℕ) (x : Fin n → ZMod p)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    evalPointMap p n m x f = 0 ↔ (m : ℕ∞) ≤ f.orderAt x := by
  rw [MvPolynomial.le_orderAt_iff, funext_iff]
  constructor
  · intro h j hj
    have hj' : j.degree < m := ENat.natCast_lt_natCast.mp hj
    rw [MvPolynomial.coeff_taylor]
    simpa only [evalPointMap_apply, Pi.zero_apply] using h ⟨j, hj'⟩
  · intro h j
    simpa only [evalPointMap_apply, Pi.zero_apply, ← MvPolynomial.coeff_taylor] using
      h j.1 (ENat.natCast_lt_natCast.mpr j.2)

/-- `evalMap p n m A f = 0` holds if and only if `f` vanishes to order at least `m` at every
point of `A`. -/
theorem evalMap_eq_zero_iff_forall_le_orderAt (p n m : ℕ) (A : Finset (Fin n → ZMod p))
    (f : MvPolynomial (Fin n) (ZMod p)) :
    evalMap p n m A f = 0 ↔ ∀ x ∈ A, (m : ℕ∞) ≤ f.orderAt x := by
  constructor
  · intro h x hx
    rw [← evalPointMap_eq_zero_iff_le_orderAt]
    ext j
    have hpt := congrFun h (⟨x, hx⟩, j)
    simpa using hpt
  · intro h
    ext ⟨⟨x, hx⟩, j⟩
    have hpt := (evalPointMap_eq_zero_iff_le_orderAt p n m x f).mpr (h x hx)
    simpa using congrFun hpt j

/-! ### 2. Matrix factoring claim and line-to-direction decoding matrix -/

/-- If the right kernel of a matrix `A` is contained in the right kernel of `B` over a field `F`,
then `B = C * A` for some matrix `C`. -/
theorem exists_left_factor_of_ker_le {F n₁ n₂ w : Type*} [Field F]
    [Fintype n₁] [Fintype w] {A : Matrix n₁ w F} {B : Matrix n₂ w F}
    (hker : ∀ x : w → F, A *ᵥ x = 0 → B *ᵥ x = 0) :
    ∃ C : Matrix n₂ n₁ F, C * A = B := by
  classical
  have hrow : ∀ i : n₂, ∃ ψ : (n₁ → F) →ₗ[F] F, ∀ x : w → F, ψ (A *ᵥ x) = (B *ᵥ x) i := by
    intro i
    let φ : (w → F) →ₗ[F] F :=
      { toFun := fun x ↦ (B *ᵥ x) i
        map_add' := fun x y ↦ by simp [Matrix.mulVec_add]
        map_smul' := fun c x ↦ by simp [Matrix.mulVec_smul] }
    have hle : LinearMap.ker A.mulVecLin ≤ LinearMap.ker φ := fun x hx ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
      rw [LinearMap.mem_ker]
      exact congrFun (hker x hx) i
    let ψ₀ : LinearMap.range A.mulVecLin →ₗ[F] F :=
      ((LinearMap.ker A.mulVecLin).liftQ φ hle).comp
        A.mulVecLin.quotKerEquivRange.symm.toLinearMap
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ψ₀
    refine ⟨ψ, fun x ↦ ?_⟩
    have hmem : A *ᵥ x ∈ LinearMap.range A.mulVecLin := ⟨x, rfl⟩
    have h1 : ψ (A *ᵥ x) = ψ₀ ⟨A *ᵥ x, hmem⟩ := LinearMap.congr_fun hψ ⟨A *ᵥ x, hmem⟩
    have h2 : A.mulVecLin.quotKerEquivRange (Submodule.Quotient.mk x) = ⟨A *ᵥ x, hmem⟩ := rfl
    rw [h1]
    dsimp only [ψ₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [← h2, LinearEquiv.symm_apply_apply, Submodule.liftQ_apply]
    rfl
  choose ψ hψ using hrow
  refine ⟨Matrix.of fun i j ↦ ψ i (Pi.single j 1), ?_⟩
  ext i k
  have hk := hψ i (Pi.single k 1)
  have hsum : A *ᵥ Pi.single k (1 : F) = ∑ j : n₁, A j k • Pi.single j (1 : F) := by
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hsum, map_sum] at hk
  simp_rw [map_smul, smul_eq_mul] at hk
  have hBk : (B *ᵥ Pi.single k (1 : F)) i = B i k := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hBk] at hk
  rw [Matrix.mul_apply, ← hk]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- If a homogeneous polynomial `f` of degree `k * p - 1` over `ZMod p` (`p` prime, `p ∣ k`) has
vanishing Hasse derivatives of order `< m = 2 * k - k / p` on an affine line `L` in direction `b`,
then its Hasse derivatives of order `< k` vanish at `b`. -/
theorem evalPointMap_eq_zero_of_evalLine_eq_zero
    {p n k m : ℕ} [Fact p.Prime] (hk_dvd : p ∣ k) (hm : m = 2 * k - k / p)
    {L : Finset (Fin n → ZMod p)} {a b : Fin n → ZMod p}
    (hL : (L : Set (Fin n → ZMod p)) = Kakeya.affineLine a b)
    {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p) (k * p - 1))
    (heval : evalMap p n m L f = 0) :
    evalPointMap p n k b f = 0 := by
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have hf_hom : f.IsHomogeneous (k * Fintype.card (ZMod p) - 1) := by
    rw [hcard]
    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mp hf
  have hline : ∀ x ∈ Kakeya.affineLine a b, (m : ℕ∞) ≤ f.orderAt x := by
    intro x hx
    have hxL : x ∈ L := Finset.mem_coe.mp (hL ▸ hx)
    exact (evalMap_eq_zero_iff_forall_le_orderAt p n m L f).mp heval x hxL
  rw [evalPointMap_eq_zero_iff_le_orderAt]
  have hk' : Fintype.card (ZMod p) ∣ k := by simpa [hcard] using hk_dvd
  have hm' : m = 2 * k - k / Fintype.card (ZMod p) := by simpa [hcard] using hm
  exact Kakeya.homogeneous_le_orderAt_direction_of_line hk' hm' hf_hom hline

/-- Existence of the decoding matrix `C^k_L` over `ZMod p` for a line `Kakeya.affineLine a b`. -/
theorem exists_decodingMatrix {p n k m : ℕ} [Fact p.Prime] (hk_dvd : p ∣ k)
    (hm : m = 2 * k - k / p) (a b : Fin n → ZMod p) :
    ∃ C : Matrix {i : Fin n →₀ ℕ // i.degree < k}
        ((Fin n → ZMod p) × {j : Fin n →₀ ℕ // j.degree < m}) (ZMod p),
      (∀ i x j, x ∉ Kakeya.affineLine a b → C i (x, j) = 0) ∧
      (∀ f ∈ MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p) (k * p - 1),
        C *ᵥ (fun xj ↦ MvPolynomial.eval xj.1 (MvPolynomial.hasseDeriv xj.2.1 f)) =
          fun i ↦ MvPolynomial.eval b (MvPolynomial.hasseDeriv i.1 f)) := by
  classical
  let L : Finset (Fin n → ZMod p) := Finset.univ.image fun t : ZMod p ↦ a + t • b
  have hL : (L : Set (Fin n → ZMod p)) = Kakeya.affineLine a b := by
    ext x
    simp [L, Kakeya.mem_affineLine_iff]
  let V := MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p) (k * p - 1)
  let basis := TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ZMod p) (k * p - 1)
  let A : Matrix (L × {j : Fin n →₀ ℕ // j.degree < m})
      {s : Fin n →₀ ℕ // s.degree = k * p - 1} (ZMod p) :=
    Matrix.of fun xj s ↦ evalMap p n m L (basis s).1 xj
  let B : Matrix {i : Fin n →₀ ℕ // i.degree < k}
      {s : Fin n →₀ ℕ // s.degree = k * p - 1} (ZMod p) :=
    Matrix.of fun i s ↦ evalPointMap p n k b (basis s).1 i
  have hmulVec_A : ∀ (x : {s : Fin n →₀ ℕ // s.degree = k * p - 1} → ZMod p),
      A *ᵥ x = evalMap p n m L (∑ s, x s • basis s).1 := by
    intro x
    ext xj
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Submodule.coe_sum,
      SetLike.val_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hmulVec_B : ∀ (x : {s : Fin n →₀ ℕ // s.degree = k * p - 1} → ZMod p),
      B *ᵥ x = evalPointMap p n k b (∑ s, x s • basis s).1 := by
    intro x
    ext i
    simp only [Matrix.mulVec, dotProduct, B, Matrix.of_apply, Submodule.coe_sum,
      SetLike.val_smul, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hker : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0 := by
    intro x hx
    rw [hmulVec_A] at hx
    rw [hmulVec_B]
    exact evalPointMap_eq_zero_of_evalLine_eq_zero hk_dvd hm hL (∑ s, x s • basis s).2 hx
  obtain ⟨C', hC'⟩ := exists_left_factor_of_ker_le hker
  let C : Matrix {i : Fin n →₀ ℕ // i.degree < k}
      ((Fin n → ZMod p) × {j : Fin n →₀ ℕ // j.degree < m}) (ZMod p) :=
    Matrix.of fun i xj ↦ if hx : xj.1 ∈ L then C' i (⟨xj.1, hx⟩, xj.2) else 0
  refine ⟨C, fun i x j hx ↦ ?_, fun f hf ↦ ?_⟩
  · have hxL : x ∉ L := fun hmem ↦ hx (hL ▸ Finset.mem_coe.mpr hmem)
    simp [C, hxL]
  · let fV : V := ⟨f, hf⟩
    let x := basis.repr fV
    have hf_eq : f = (∑ s, x s • basis s).1 := by simp [fV, x]
    ext i
    have hi_B : (C' * A) *ᵥ x = B *ᵥ x := by rw [hC']
    have hpt : (C' *ᵥ (A *ᵥ x)) i = evalPointMap p n k b f i := by
      rw [Matrix.mulVec_mulVec, hi_B, hmulVec_B, ← hf_eq]
    rw [← evalPointMap_apply, ← hpt]
    change ∑ xj : (Fin n → ZMod p) × {j : Fin n →₀ ℕ // j.degree < m},
        C i xj * MvPolynomial.eval xj.1 (MvPolynomial.hasseDeriv xj.2.1 f) =
      ∑ xj : L × {j : Fin n →₀ ℕ // j.degree < m}, C' i xj * (A *ᵥ x) xj
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hinner : ∀ xpt : Fin n → ZMod p,
        (∑ j : {j : Fin n →₀ ℕ // j.degree < m},
          C i (xpt, j) * MvPolynomial.eval xpt (MvPolynomial.hasseDeriv j.1 f)) =
        if hx : xpt ∈ L then
          ∑ j : {j : Fin n →₀ ℕ // j.degree < m}, C' i (⟨xpt, hx⟩, j) * (A *ᵥ x) (⟨xpt, hx⟩, j)
        else 0 := by
      intro xpt
      split_ifs with hx
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hAx : (A *ᵥ x) (⟨xpt, hx⟩, j) =
            MvPolynomial.eval xpt (MvPolynomial.hasseDeriv j.1 f) := by
          rw [hmulVec_A, ← hf_eq, evalMap_apply]
        simp [C, hx, hAx]
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [C, hx]
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ L)]
    have hzero_out :
        ∑ xpt ∈ Finset.univ.filter (fun z ↦ ¬ z ∈ L),
          (if hx : xpt ∈ L then
            ∑ j : {j : Fin n →₀ ℕ // j.degree < m},
              C' i (⟨xpt, hx⟩, j) * (A *ᵥ x) (⟨xpt, hx⟩, j)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun xpt hx ↦ ?_
      split_ifs with hmem
      · exact False.elim ((Finset.mem_filter.mp hx).2 hmem)
      · rfl
    rw [hzero_out, add_zero]
    symm
    refine Finset.sum_bij (fun xpt _ ↦ (xpt : Fin n → ZMod p))
      (fun xpt _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, xpt.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
      (fun xpt _ ↦ ?_)
    split_ifs with hx
    · rfl
    · exact False.elim (hx xpt.2)

/-- Chosen decoding matrix `C^k_L` for `Kakeya.affineLine a b` over `ZMod p`. -/
noncomputable def decodingMatrix {p n k m : ℕ} [Fact p.Prime] (hk_dvd : p ∣ k)
    (hm : m = 2 * k - k / p) (a b : Fin n → ZMod p) :
    Matrix {i : Fin n →₀ ℕ // i.degree < k}
      ((Fin n → ZMod p) × {j : Fin n →₀ ℕ // j.degree < m}) (ZMod p) :=
  Classical.choose (exists_decodingMatrix hk_dvd hm a b)

/-- Columns of `decodingMatrix hk_dvd hm a b` outside `Kakeya.affineLine a b` vanish. -/
theorem decodingMatrix_eq_zero_of_notMem {p n k m : ℕ} [Fact p.Prime] (hk_dvd : p ∣ k)
    (hm : m = 2 * k - k / p) (a b : Fin n → ZMod p)
    (i : {i : Fin n →₀ ℕ // i.degree < k}) (x : Fin n → ZMod p)
    (j : {j : Fin n →₀ ℕ // j.degree < m}) (hx : x ∉ Kakeya.affineLine a b) :
    decodingMatrix hk_dvd hm a b i (x, j) = 0 :=
  (Classical.choose_spec (exists_decodingMatrix hk_dvd hm a b)).1 i x j hx

/-- Applying `decodingMatrix hk_dvd hm a b` to the Hasse evaluations of order `< m` of a
homogeneous polynomial `f` of degree `k * p - 1` yields its Hasse evaluations of order `< k` at
`b`. -/
theorem decodingMatrix_mulVec_eval {p n k m : ℕ} [Fact p.Prime] (hk_dvd : p ∣ k)
    (hm : m = 2 * k - k / p) (a b : Fin n → ZMod p) {f : MvPolynomial (Fin n) (ZMod p)}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p) (k * p - 1)) :
    decodingMatrix hk_dvd hm a b *ᵥ
        (fun xj ↦ MvPolynomial.eval xj.1 (MvPolynomial.hasseDeriv xj.2.1 f)) =
      fun i ↦ MvPolynomial.eval b (MvPolynomial.hasseDeriv i.1 f) :=
  (Classical.choose_spec (exists_decodingMatrix hk_dvd hm a b)).2 f hf

/-! ### 3. Three inductive claims and finite-degree bound for square-free moduli -/

/-- Row indicator matrix `1_{L₀(d)}` over `ZMod p₁` for the right CRT line `chosenLineRight`. -/
noncomputable def lineIndicatorRight {p₁ N₀ n : ℕ} (hp₁ : p₁ ≠ 0) (hN₀ : N₀ ≠ 0)
    (hcop : p₁.Coprime N₀) (S : Finset (Fin n → ZMod (p₁ * N₀)))
    (hS : IsRingKakeyaSet (p₁ * N₀) n S) (d : RingDirection (p₁ * N₀) n) :
    Matrix Unit (Fin n → ZMod N₀) (ZMod p₁) :=
  Matrix.of fun _ x₂ ↦
    if x₂ ∈ chosenLineRight hp₁ hN₀ hcop S hS d then (1 : ZMod p₁) else 0

/-- Entry formula for `lineIndicatorRight`. -/
@[simp]
theorem lineIndicatorRight_apply {p₁ N₀ n : ℕ} (hp₁ : p₁ ≠ 0) (hN₀ : N₀ ≠ 0)
    (hcop : p₁.Coprime N₀) (S : Finset (Fin n → ZMod (p₁ * N₀)))
    (hS : IsRingKakeyaSet (p₁ * N₀) n S) (d : RingDirection (p₁ * N₀) n)
    (u : Unit) (x₂ : Fin n → ZMod N₀) :
    lineIndicatorRight hp₁ hN₀ hcop S hS d u x₂ =
      if x₂ ∈ chosenLineRight hp₁ hN₀ hcop S hS d then (1 : ZMod p₁) else 0 := by rfl

/-- Evaluation matrix `E` of Hasse derivatives of order `< m` on the monomial basis of
degree-`d` homogeneous polynomials over `ZMod p₁`. -/
noncomputable def evalHomogeneousMatrix (p₁ n m d : ℕ) :
    Matrix ((Fin n → ZMod p₁) × {j : Fin n →₀ ℕ // j.degree < m})
      {s : Fin n →₀ ℕ // s.degree = d} (ZMod p₁) :=
  Matrix.of fun xj s ↦
    MvPolynomial.eval xj.1 (MvPolynomial.hasseDeriv xj.2.1 (MvPolynomial.monomial s.1 1))

/-- Entry formula for `evalHomogeneousMatrix`. -/
@[simp]
theorem evalHomogeneousMatrix_apply (p₁ n m d : ℕ)
    (xj : (Fin n → ZMod p₁) × {j : Fin n →₀ ℕ // j.degree < m})
    (s : {s : Fin n →₀ ℕ // s.degree = d}) :
    evalHomogeneousMatrix p₁ n m d xj s =
      MvPolynomial.eval xj.1 (MvPolynomial.hasseDeriv xj.2.1 (MvPolynomial.monomial s.1 1)) := by
  rfl

/-- Point evaluation matrix `D_{b₁}` of Hasse derivatives of order `< k` at `b₁.rep` on the
monomial basis of degree-`d` homogeneous polynomials over `ZMod p₁`. -/
noncomputable def evalPointHomogeneousMatrix (p₁ n k d : ℕ) (b₁ : RingDirection p₁ n) :
    Matrix {i : Fin n →₀ ℕ // i.degree < k}
      {s : Fin n →₀ ℕ // s.degree = d} (ZMod p₁) :=
  Matrix.of fun i s ↦
    MvPolynomial.eval b₁.rep (MvPolynomial.hasseDeriv i.1 (MvPolynomial.monomial s.1 1))

/-- Entry formula for `evalPointHomogeneousMatrix`. -/
@[simp]
theorem evalPointHomogeneousMatrix_apply (p₁ n k d : ℕ) (b₁ : RingDirection p₁ n)
    (i : {i : Fin n →₀ ℕ // i.degree < k}) (s : {s : Fin n →₀ ℕ // s.degree = d}) :
    evalPointHomogeneousMatrix p₁ n k d b₁ i s =
      MvPolynomial.eval b₁.rep
        (MvPolynomial.hasseDeriv i.1 (MvPolynomial.monomial s.1 1)) := by
  rfl

private lemma crank_le_card_of_col_subset {ι row col F : Type*} [Field F]
    [Finite ι] [Finite row] [Finite col]
    (A : ι → Matrix row col F) (T : Finset col) (hT : ∀ i r c, A i r c ≠ 0 → c ∈ T) :
    crank A ≤ T.card := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite row
  let _ := Fintype.ofFinite col
  let M : Matrix (ι × row) col F := Matrix.of fun (p : ι × row) (c : col) ↦ A p.1 p.2 c
  rw [crank_eq_rank_concat]
  have hsup : Function.support (Matrix.row Mᵀ) ⊆ (T : Set col) := by
    intro c hc
    rw [Function.mem_support] at hc
    by_contra hcT
    apply hc
    ext p
    have hz : A p.1 p.2 c = 0 := by
      by_contra hne
      exact hcT (hT p.1 p.2 c hne)
    simpa [M] using hz
  calc
    M.rank = Mᵀ.rank := (Matrix.rank_transpose M).symm
    _ ≤ T.card := Matrix.rank_le_card_of_support_subset Mᵀ T hsup

/-- Crank-size relation (`lem:rankSizeProject`): the crank of the Kronecker products
`C^k_{L₁(d)} ⊗ 1_{L₀(d)}` over `d : RingDirection (p₁ * N₀) n` is at most
`S.card * (m + n - 1).choose n`. -/
theorem rankSizeProject {p₁ N₀ n k m : ℕ} [Fact p₁.Prime] (hN₀ : N₀ ≠ 0)
    (hcop : p₁.Coprime N₀) (hn : 1 ≤ n) (hk_dvd : p₁ ∣ k) (hm : m = 2 * k - k / p₁)
    (S : Finset (Fin n → ZMod (p₁ * N₀))) (hS : IsRingKakeyaSet (p₁ * N₀) n S) :
    crank (fun d : RingDirection (p₁ * N₀) n ↦
      decodingMatrix hk_dvd hm
        (chineseRemainderVec n hcop (chosenBasepoint S hS d)).1
        (ringDirectionProdEquiv (Fact.out : p₁.Prime).ne_zero hN₀ hcop d).1.rep ⊗ₖ
      lineIndicatorRight (Fact.out : p₁.Prime).ne_zero hN₀ hcop S hS d) ≤
      S.card * (m + n - 1).choose n := by
  classical
  have hp₁ : p₁ ≠ 0 := (Fact.out : p₁.Prime).ne_zero
  let _ : NeZero (p₁ * N₀) := ⟨mul_ne_zero hp₁ hN₀⟩
  let _ : NeZero p₁ := ⟨hp₁⟩
  let _ : NeZero N₀ := ⟨hN₀⟩
  let T : Finset (((Fin n → ZMod p₁) × {j : Fin n →₀ ℕ // j.degree < m}) ×
      (Fin n → ZMod N₀)) :=
    Finset.univ.filter fun c ↦ (chineseRemainderVec n hcop).symm (c.1.1, c.2) ∈ S
  have hT_card : T.card = S.card * (m + n - 1).choose n := by
    have hbij : T.card = (S ×ˢ (Finset.univ : Finset {j : Fin n →₀ ℕ // j.degree < m})).card := by
      refine Finset.card_nbij'
        (fun c ↦ ((chineseRemainderVec n hcop).symm (c.1.1, c.2), c.1.2))
        (fun sj ↦ (((chineseRemainderVec n hcop sj.1).1, sj.2),
          (chineseRemainderVec n hcop sj.1).2))
        ?_ ?_ ?_ ?_
      · intro c hc
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true]
        exact hc
      · intro sj hsj
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hsj
        simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        have hpair :
            ((chineseRemainderVec n hcop sj.1).1, (chineseRemainderVec n hcop sj.1).2) =
              chineseRemainderVec n hcop sj.1 := rfl
        rw [hpair, RingEquiv.symm_apply_apply]
        exact hsj
      · intro c _
        rcases c with ⟨⟨c₁, c₂⟩, c₃⟩
        dsimp only
        rw [(chineseRemainderVec n hcop).apply_symm_apply (c₁, c₃)]
      · intro sj _
        dsimp only
        have hpair :
            ((chineseRemainderVec n hcop sj.1).1, (chineseRemainderVec n hcop sj.1).2) =
              chineseRemainderVec n hcop sj.1 := rfl
        rw [hpair, (chineseRemainderVec n hcop).symm_apply_apply]
    rw [hbij, Finset.card_product, Finset.card_univ, card_finsupp_degree_lt hn m]
  refine (crank_le_card_of_col_subset _ T ?_).trans_eq hT_card
  intro d ⟨i, _⟩ ⟨⟨x₁, j⟩, x₂⟩ hne
  simp only [Matrix.kroneckerMap_apply, lineIndicatorRight_apply] at hne
  have h1 : decodingMatrix hk_dvd hm
      (chineseRemainderVec n hcop (chosenBasepoint S hS d)).1
      (ringDirectionProdEquiv hp₁ hN₀ hcop d).1.rep i (x₁, j) ≠ 0 :=
    left_ne_zero_of_mul hne
  have h2 : (if x₂ ∈ chosenLineRight hp₁ hN₀ hcop S hS d then (1 : ZMod p₁) else 0) ≠ 0 :=
    right_ne_zero_of_mul hne
  have hx₁_line : x₁ ∈ Kakeya.affineLine
      (chineseRemainderVec n hcop (chosenBasepoint S hS d)).1
      (ringDirectionProdEquiv hp₁ hN₀ hcop d).1.rep := by
    by_contra hnot
    exact h1 (decodingMatrix_eq_zero_of_notMem hk_dvd hm _ _ i x₁ j hnot)
  have hx₁ : x₁ ∈ chosenLineLeft hp₁ hN₀ hcop S hS d :=
    (mem_chosenLineLeft_iff hp₁ hN₀ hcop S hS d x₁).mpr hx₁_line
  have hx₂ : x₂ ∈ chosenLineRight hp₁ hN₀ hcop S hS d := by
    by_contra hnot
    simp [hnot] at h2
  have hx_mem : (chineseRemainderVec n hcop).symm (x₁, x₂) ∈ chosenLine S hS d := by
    rw [chosenLine_mem_iff_chineseRemainder hp₁ hN₀ hcop S hS d, RingEquiv.apply_symm_apply]
    exact ⟨hx₁, hx₂⟩
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
  exact chosenLine_subset S hS d hx_mem

/-- Lower bound on the crank of `{1_{L₀(c, b₀)}}_{b₀}` (`claim:crankCparameterBound`) from the
inductive hypothesis at `N₀`. -/
theorem crankCparameterBound {p₁ N₀ n : ℕ} [Fact p₁.Prime] (hN₀ : Squarefree N₀)
    (hcop : p₁.Coprime N₀) (hn : 1 ≤ n)
    (S : Finset (Fin n → ZMod (p₁ * N₀))) (hS : IsRingKakeyaSet (p₁ * N₀) n S)
    (hIH : ∀ T : Finset (Fin n → ZMod N₀), IsRingKakeyaSet N₀ n T →
      (N₀ : ℝ) ^ n / (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n) ≤ (T.card : ℝ))
    (c : RingDirection p₁ n) :
    (N₀ : ℝ) ^ (n - 1) / (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n) ≤
      (crank (fun b₀ : RingDirection N₀ n ↦
        lineIndicatorRight (Fact.out : p₁.Prime).ne_zero hN₀.ne_zero hcop S hS
          ((ringDirectionProdEquiv (Fact.out : p₁.Prime).ne_zero hN₀.ne_zero hcop).symm
            (c, b₀))) : ℝ) := by
  have hp₁ : p₁ ≠ 0 := (Fact.out : p₁.Prime).ne_zero
  let _ : NeZero N₀ := ⟨hN₀.ne_zero⟩
  let L₀ : RingDirection N₀ n → Finset (Fin n → ZMod N₀) := fun b₀ ↦
    chosenLineRight hp₁ hN₀.ne_zero hcop S hS
      ((ringDirectionProdEquiv hp₁ hN₀.ne_zero hcop).symm (c, b₀))
  have hL₀ : ∀ b₀ : RingDirection N₀ n,
      ∃ a₂, (L₀ b₀ : Set (Fin n → ZMod N₀)) = Kakeya.affineLine a₂ b₀.rep := by
    intro b₀
    obtain ⟨a₂, ha₂⟩ := chosenLineRight_eq_affineLine hp₁ hN₀.ne_zero hcop S hS
      ((ringDirectionProdEquiv hp₁ hN₀.ne_zero hcop).symm (c, b₀))
    rw [Equiv.apply_symm_apply] at ha₂
    exact ⟨a₂, ha₂⟩
  let T : Finset (Fin n → ZMod N₀) := Finset.univ.biUnion L₀
  have hT_kak : IsRingKakeyaSet N₀ n T := isRingKakeyaSet_biUnion_lines L₀ hL₀
  have hT_ih := hIH T hT_kak
  have hT_rank : T.card ≤
      N₀ * (Matrix.of fun b₀ x ↦ if x ∈ L₀ b₀ then (1 : ZMod p₁) else 0).rank :=
    card_biUnion_lines_le_mul_rank L₀ hL₀
  have hrank_eq :
      (Matrix.of fun b₀ x ↦ if x ∈ L₀ b₀ then (1 : ZMod p₁) else 0).rank =
        crank (fun b₀ : RingDirection N₀ n ↦
          lineIndicatorRight hp₁ hN₀.ne_zero hcop S hS
            ((ringDirectionProdEquiv hp₁ hN₀.ne_zero hcop).symm (c, b₀))) := by
    rw [Matrix.rank_eq_finrank_span_row, crank_eq_finrank_span_range]
    have hset :
        Set.range (Matrix.of fun b₀ x ↦ if x ∈ L₀ b₀ then (1 : ZMod p₁) else 0).row =
          Set.range (fun p : RingDirection N₀ n × Unit ↦
            (lineIndicatorRight hp₁ hN₀.ne_zero hcop S hS
              ((ringDirectionProdEquiv hp₁ hN₀.ne_zero hcop).symm (c, p.1))).row p.2) := by
      ext r
      simp only [Set.mem_range, Prod.exists]
      constructor
      · rintro ⟨b₀, rfl⟩
        refine ⟨b₀, (), ?_⟩
        ext x
        simp [L₀]
      · rintro ⟨b₀, ⟨⟩, rfl⟩
        refine ⟨b₀, ?_⟩
        ext x
        simp [L₀]
    rw [hset]
  rw [hrank_eq] at hT_rank
  have hN₀_pos : (0 : ℝ) < N₀ := by
    exact_mod_cast Nat.pos_of_ne_zero hN₀.ne_zero
  have hpow_eq : (N₀ : ℝ) ^ n = (N₀ : ℝ) ^ (n - 1) * (N₀ : ℝ) := by
    conv_lhs => rw [show n = n - 1 + 1 by omega, pow_add, pow_one]
  have hT_rankR : (T.card : ℝ) ≤
      (N₀ : ℝ) * (crank (fun b₀ : RingDirection N₀ n ↦
        lineIndicatorRight hp₁ hN₀.ne_zero hcop S hS
          ((ringDirectionProdEquiv hp₁ hN₀.ne_zero hcop).symm (c, b₀))) : ℝ) := by
    exact_mod_cast hT_rank
  rw [div_le_iff₀ (by
    refine Finset.prod_pos fun p hp ↦ pow_pos ?_ n
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_pos : (0 : ℝ) < p := by positivity
    have h1p : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
    linarith)] at hT_ih ⊢
  have hmul :
      (N₀ : ℝ) ^ n ≤
        (N₀ : ℝ) * (crank (fun b₀ : RingDirection N₀ n ↦
          lineIndicatorRight hp₁ hN₀.ne_zero hcop S hS
            ((ringDirectionProdEquiv hp₁ hN₀.ne_zero hcop).symm (c, b₀))) : ℝ) *
          (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n) := by
    calc
      (N₀ : ℝ) ^ n ≤ (T.card : ℝ) * (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n) := hT_ih
      _ ≤ _ := mul_le_mul_of_nonneg_right hT_rankR
          (Finset.prod_nonneg fun p hp ↦ pow_nonneg (by
            have hp2 : (2 : ℝ) ≤ p := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have hp_pos : (0 : ℝ) < p := by positivity
            have h1p : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
            linarith) n)
  rw [hpow_eq] at hmul
  have hmul' :
      (N₀ : ℝ) * (N₀ : ℝ) ^ (n - 1) ≤
        (N₀ : ℝ) * ((crank (fun b₀ : RingDirection N₀ n ↦
          lineIndicatorRight hp₁ hN₀.ne_zero hcop S hS
            ((ringDirectionProdEquiv hp₁ hN₀.ne_zero hcop).symm (c, b₀))) : ℝ) *
          (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n)) := by
    linarith
  exact le_of_mul_le_mul_left hmul' hN₀_pos

private lemma isHomogeneous_hasseDeriv {σ R : Type*} [CommSemiring R] {d : ℕ}
    {f : MvPolynomial σ R} (hf : f.IsHomogeneous d) (α : σ →₀ ℕ) (hα : α.degree ≤ d) :
    (MvPolynomial.hasseDeriv α f).IsHomogeneous (d - α.degree) := by
  intro m hm
  rw [MvPolynomial.hasseDeriv_coeff] at hm
  have hm' : f.coeff (m + α) ≠ 0 := right_ne_zero_of_mul hm
  have hdeg : (m + α).degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf hm'
  rw [map_add] at hdeg
  rw [Pi.one_def, ← Finsupp.degree_eq_weight_one]
  omega

/-- Lower bound on the crank of `{D_{b₁}}` (`claim:crankBparameterBound`): the point-evaluation
Hasse matrix of order `< k` across all `b₁ : RingDirection p₁ n` has rank `deltaDim n (k * p₁ - 1)`
on homogeneous polynomials of degree `k * p₁ - 1`. -/
theorem crankBparameterBound {p₁ n k : ℕ} [Fact p₁.Prime] (hn : 1 ≤ n) (hk : 1 ≤ k) :
    deltaDim n (k * p₁ - 1) ≤
      crank (fun b₁ : RingDirection p₁ n ↦
        evalPointHomogeneousMatrix p₁ n k (k * p₁ - 1) b₁) := by
  classical
  have hp₁ : p₁.Prime := Fact.out
  let _ : NeZero p₁ := ⟨hp₁.ne_zero⟩
  let M : Matrix (RingDirection p₁ n × {i : Fin n →₀ ℕ // i.degree < k})
      {s : Fin n →₀ ℕ // s.degree = k * p₁ - 1} (ZMod p₁) :=
    Matrix.of fun bi s ↦ evalPointHomogeneousMatrix p₁ n k (k * p₁ - 1) bi.1 bi.2 s
  rw [crank_eq_rank_concat]
  change deltaDim n (k * p₁ - 1) ≤ M.rank
  let basis := TauCeti.homogeneousMonomialBasis (σ := Fin n) (R := ZMod p₁) (k * p₁ - 1)
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    let fV : MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p₁) (k * p₁ - 1) :=
      ∑ s, x s • basis s
    let f : MvPolynomial (Fin n) (ZMod p₁) := fV.1
    have hf_hom : f.IsHomogeneous (k * p₁ - 1) :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mp fV.2
    have hmul_eval : ∀ (b₁ : RingDirection p₁ n) (i : {i : Fin n →₀ ℕ // i.degree < k}),
        MvPolynomial.eval b₁.rep (MvPolynomial.hasseDeriv i.1 f) = (M *ᵥ x) (b₁, i) := by
      intro b₁ i
      have hf_sum : f = ∑ s, x s • (basis s).1 := by simp [f, fV]
      rw [hf_sum, map_sum]
      simp_rw [LinearMap.map_smul]
      rw [map_sum]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, evalPointHomogeneousMatrix_apply,
        basis, TauCeti.coe_homogeneousMonomialBasis, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C]
      exact Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
    have h_zero_dir : ∀ (b₁ : RingDirection p₁ n) (i : {i : Fin n →₀ ℕ // i.degree < k}),
        MvPolynomial.eval b₁.rep (MvPolynomial.hasseDeriv i.1 f) = 0 := by
      intro b₁ i
      rw [hmul_eval, hx, Pi.zero_apply]
    have hk_le_deg : k ≤ k * p₁ - 1 := by
      have hp2 : 2 ≤ p₁ := hp₁.two_le
      have h2k : k * 2 ≤ k * p₁ := Nat.mul_le_mul_left k hp2
      omega
    have h_ord : ∀ y : Fin n → ZMod p₁, (k : ℕ∞) ≤ f.orderAt y := by
      intro y
      rw [MvPolynomial.le_orderAt_iff]
      intro i hi
      have hi_lt : i.degree < k := ENat.natCast_lt_natCast.mp hi
      rw [MvPolynomial.coeff_taylor]
      have hg_hom : (MvPolynomial.hasseDeriv i f).IsHomogeneous (k * p₁ - 1 - i.degree) :=
        isHomogeneous_hasseDeriv hf_hom i (hi_lt.le.trans hk_le_deg)
      by_cases hy : y = 0
      · subst hy
        rw [MvPolynomial.eval_zero]
        exact hg_hom.constantCoeff_eq_zero (by omega)
      · have hy_dir := isRingDirectionVec_of_ne_zero hy
        let b₁ := RingDirection.mk y hy_dir
        obtain ⟨u, hu⟩ := RingDirection.exists_smul_eq_rep y hy_dir
        have hy_eq : y = ((u⁻¹ : (ZMod p₁)ˣ) : ZMod p₁) • b₁.rep := by
          rw [← hu, ← Units.smul_def, inv_smul_smul]
        rw [hy_eq, hg_hom.eval_smul, h_zero_dir b₁ ⟨i, hi_lt⟩, mul_zero]
    have hf0 : f = 0 := by
      by_contra hne
      have hsz := MvPolynomial.sum_univ_toNat_orderAt_le_totalDegree_mul_pow hne
      rw [Fintype.card_fin, ZMod.card] at hsz
      have hterm : ∀ y : Fin n → ZMod p₁, k ≤ (f.orderAt y).toNat := fun y ↦ by
        have hcoe : ((f.orderAt y).toNat : ℕ∞) = f.orderAt y :=
          ENat.natCast_toNat (MvPolynomial.orderAt_eq_top_iff.not.mpr hne)
        exact ENat.natCast_le_natCast.mp (hcoe.symm ▸ h_ord y)
      have hsum_ge : p₁ ^ n * k ≤ ∑ y : Fin n → ZMod p₁, (f.orderAt y).toNat := by
        calc
          p₁ ^ n * k = ∑ _y : Fin n → ZMod p₁, k := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              ZMod.card, smul_eq_mul]
          _ ≤ ∑ y : Fin n → ZMod p₁, (f.orderAt y).toNat :=
            Finset.sum_le_sum fun y _ ↦ hterm y
      have hdeg_le : f.totalDegree ≤ k * p₁ - 1 := hf_hom.totalDegree_le
      have hpow : p₁ ^ n = p₁ * p₁ ^ (n - 1) := by
        conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
      have hbound : (k * p₁) * p₁ ^ (n - 1) ≤ (k * p₁ - 1) * p₁ ^ (n - 1) := by
        calc
          (k * p₁) * p₁ ^ (n - 1) = p₁ * p₁ ^ (n - 1) * k := by ring
          _ = p₁ ^ n * k := by rw [← hpow]
          _ ≤ f.totalDegree * p₁ ^ (n - 1) := hsum_ge.trans hsz
          _ ≤ (k * p₁ - 1) * p₁ ^ (n - 1) := Nat.mul_le_mul_right _ hdeg_le
      have hpow_pos : 0 < p₁ ^ (n - 1) := pow_pos hp₁.pos (n - 1)
      have hbad := Nat.le_of_mul_le_mul_right hbound hpow_pos
      have hk_pos : 1 ≤ k * p₁ := Nat.mul_pos hk hp₁.pos
      omega
    have hfV0 : fV = 0 := Subtype.ext hf0
    ext s
    exact Fintype.linearIndependent_iff.mp basis.linearIndependent x hfV0 s
  have hrank : M.rank = Fintype.card {s : Fin n →₀ ℕ // s.degree = k * p₁ - 1} := by
    change Module.finrank (ZMod p₁) (LinearMap.range M.mulVecLin) = _
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi]
  rw [hrank, card_finsupp_degree_eq hn]

/-- Finite-`k` inductive bound (`eq:finalSbound`) for any ring Kakeya set
`S ⊆ Fin n → ZMod (p₁ * N₀)`. -/
theorem finiteK_isRingKakeyaSet_bound {p₁ N₀ n k : ℕ} [Fact p₁.Prime]
    (hN₀ : Squarefree N₀) (hcop : p₁.Coprime N₀) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hk_dvd : p₁ ∣ k) (S : Finset (Fin n → ZMod (p₁ * N₀)))
    (hS : IsRingKakeyaSet (p₁ * N₀) n S)
    (hIH : ∀ T : Finset (Fin n → ZMod N₀), IsRingKakeyaSet N₀ n T →
      (N₀ : ℝ) ^ n / (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n) ≤ (T.card : ℝ)) :
    ((N₀ : ℝ) ^ (n - 1) / (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n)) *
        ((k * p₁ + n - 2).choose (n - 1) : ℝ) ≤
      (S.card : ℝ) * ((2 * k - k / p₁ + n - 1).choose n : ℝ) := by
  have hp₁ : p₁.Prime := Fact.out
  let _ : NeZero p₁ := ⟨hp₁.ne_zero⟩
  let _ : NeZero N₀ := ⟨hN₀.ne_zero⟩
  set m := 2 * k - k / p₁
  let rowOfL₀ : RingDirection p₁ n → RingDirection N₀ n →
      Matrix Unit (Fin n → ZMod N₀) (ZMod p₁) := fun c b₀ ↦
    lineIndicatorRight hp₁.ne_zero hN₀.ne_zero hcop S hS
      ((ringDirectionProdEquiv hp₁.ne_zero hN₀.ne_zero hcop).symm (c, b₀))
  let D : RingDirection p₁ n →
      Matrix {i : Fin n →₀ ℕ // i.degree < k}
        {s : Fin n →₀ ℕ // s.degree = k * p₁ - 1} (ZMod p₁) :=
    evalPointHomogeneousMatrix p₁ n k (k * p₁ - 1)
  let E := evalHomogeneousMatrix p₁ n m (k * p₁ - 1)
  have hC_mul_E : ∀ (d : RingDirection (p₁ * N₀) n),
      decodingMatrix hk_dvd rfl
          (chineseRemainderVec n hcop (chosenBasepoint S hS d)).1
          (ringDirectionProdEquiv hp₁.ne_zero hN₀.ne_zero hcop d).1.rep * E =
        D (ringDirectionProdEquiv hp₁.ne_zero hN₀.ne_zero hcop d).1 := by
    intro d
    ext i s
    let f : MvPolynomial (Fin n) (ZMod p₁) := MvPolynomial.monomial s.1 1
    have hf_mem : f ∈ MvPolynomial.homogeneousSubmodule (Fin n) (ZMod p₁) (k * p₁ - 1) := by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      intro t ht
      rw [MvPolynomial.coeff_monomial] at ht
      have hts : s.1 = t := by
        by_contra hne
        simp [hne] at ht
      rw [← hts, Pi.one_def, ← Finsupp.degree_eq_weight_one]
      exact s.2
    have hvec := decodingMatrix_mulVec_eval hk_dvd rfl
      (chineseRemainderVec n hcop (chosenBasepoint S hS d)).1
      (ringDirectionProdEquiv hp₁.ne_zero hN₀.ne_zero hcop d).1.rep hf_mem
    have hi := congrFun hvec i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, E, D, f] using hi
  have hcrank_mul :
      crank (fun cb : RingDirection p₁ n × RingDirection N₀ n ↦ D cb.1 ⊗ₖ rowOfL₀ cb.1 cb.2) ≤
        crank (fun d : RingDirection (p₁ * N₀) n ↦
          decodingMatrix hk_dvd rfl
            (chineseRemainderVec n hcop (chosenBasepoint S hS d)).1
            (ringDirectionProdEquiv hp₁.ne_zero hN₀.ne_zero hcop d).1.rep ⊗ₖ
          lineIndicatorRight hp₁.ne_zero hN₀.ne_zero hcop S hS d) := by
    have hsurj :
        Function.Surjective
          (ringDirectionProdEquiv (n := n) hp₁.ne_zero hN₀.ne_zero hcop).symm :=
      (ringDirectionProdEquiv (n := n) hp₁.ne_zero hN₀.ne_zero hcop).symm.surjective
    rw [← crank_comp_of_surjective _ hsurj]
    have hmul_eq :
        (fun cb : RingDirection p₁ n × RingDirection N₀ n ↦
          D cb.1 ⊗ₖ rowOfL₀ cb.1 cb.2) =
        fun cb ↦
          (decodingMatrix hk_dvd rfl
              (chineseRemainderVec n hcop (chosenBasepoint S hS
                ((ringDirectionProdEquiv hp₁.ne_zero hN₀.ne_zero hcop).symm cb))).1
              (ringDirectionProdEquiv hp₁.ne_zero hN₀.ne_zero hcop
                ((ringDirectionProdEquiv hp₁.ne_zero hN₀.ne_zero hcop).symm cb)).1.rep ⊗ₖ
            lineIndicatorRight hp₁.ne_zero hN₀.ne_zero hcop S hS
              ((ringDirectionProdEquiv hp₁.ne_zero hN₀.ne_zero hcop).symm cb)) *
          (E ⊗ₖ (1 : Matrix (Fin n → ZMod N₀) (Fin n → ZMod N₀) (ZMod p₁))) := by
      ext1 cb
      rw [kronecker_mul_kronecker, hC_mul_E, Equiv.apply_symm_apply, Matrix.mul_one]
    rw [hmul_eq]
    exact crank_mul_le _ (E ⊗ₖ (1 : Matrix (Fin n → ZMod N₀) (Fin n → ZMod N₀) (ZMod p₁)))
  have hle_S :
      crank (fun cb : RingDirection p₁ n × RingDirection N₀ n ↦ D cb.1 ⊗ₖ rowOfL₀ cb.1 cb.2) ≤
        S.card * (m + n - 1).choose n :=
    hcrank_mul.trans (rankSizeProject hN₀.ne_zero hcop hn hk_dvd rfl S hS)
  let e₀ : Fin n → ZMod p₁ := Pi.single ⟨0, hn⟩ 1
  have he₀ : isRingDirectionVec p₁ n e₀ :=
    isRingDirectionVec_of_ne_zero (Function.ne_iff.mpr ⟨⟨0, hn⟩, by simp [e₀]⟩)
  have huniv : (Finset.univ : Finset (RingDirection p₁ n)).Nonempty :=
    ⟨RingDirection.mk e₀ he₀, Finset.mem_univ _⟩
  obtain ⟨c₀, _, hc₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (RingDirection p₁ n))
      (fun c ↦ crank (fun b₀ : RingDirection N₀ n ↦ rowOfL₀ c b₀)) huniv
  set r₂ := crank (fun b₀ : RingDirection N₀ n ↦ rowOfL₀ c₀ b₀)
  have hr₂ : ∀ c : RingDirection p₁ n,
      r₂ ≤ crank (fun b₀ : RingDirection N₀ n ↦ rowOfL₀ c b₀) := fun c ↦
    hc₀_min c (Finset.mem_univ c)
  have hr₁ : deltaDim n (k * p₁ - 1) ≤ crank D := crankBparameterBound hn hk
  have hkron := crank_kronecker_ge hr₁ hr₂
  have hnat_bound : deltaDim n (k * p₁ - 1) * r₂ ≤ S.card * (m + n - 1).choose n :=
    hkron.trans hle_S
  have hc₀_real := crankCparameterBound hN₀ hcop hn S hS hIH c₀
  have hdelta_eq : deltaDim n (k * p₁ - 1) = (k * p₁ + n - 2).choose (n - 1) := by
    rw [deltaDim_def]
    have h1 : 1 ≤ k * p₁ := Nat.mul_pos hk hp₁.pos
    congr 1
    omega
  have hboundR : (deltaDim n (k * p₁ - 1) : ℝ) * (r₂ : ℝ) ≤
      (S.card : ℝ) * ((m + n - 1).choose n : ℝ) := by
    exact_mod_cast hnat_bound
  have hmul_real :
      ((N₀ : ℝ) ^ (n - 1) / (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n)) *
          ((k * p₁ + n - 2).choose (n - 1) : ℝ) ≤
        (deltaDim n (k * p₁ - 1) : ℝ) * (r₂ : ℝ) := by
    rw [← hdelta_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left hc₀_real (Nat.cast_nonneg _)
  exact hmul_real.trans hboundR

/-! ### 4. Tight lower bound for square-free moduli (`thm:SquarefreeNtheorem`) -/

private lemma squarefree_decomp_of_one_lt {N : ℕ} (hN : Squarefree N) (h1 : 1 < N) :
    ∃ p₁ N₀ : ℕ, p₁.Prime ∧ Squarefree N₀ ∧ p₁.Coprime N₀ ∧ p₁ * N₀ = N ∧
      N₀ < N ∧ N.primeFactors = insert p₁ N₀.primeFactors ∧ p₁ ∉ N₀.primeFactors := by
  let p₁ := N.minFac
  let N₀ := N / p₁
  have hp₁ : p₁.Prime := Nat.minFac_prime (by omega)
  have hdvd : p₁ ∣ N := Nat.minFac_dvd N
  have hmul : p₁ * N₀ = N := Nat.mul_div_cancel' hdvd
  have hN₀_sf : Squarefree N₀ := by
    intro d hd
    exact hN d (hd.trans (hmul ▸ dvd_mul_left N₀ p₁))
  have hnot_dvd : ¬ p₁ ∣ N₀ := by
    intro hp_dvd
    have hpp : p₁ * p₁ ∣ N := hmul ▸ mul_dvd_mul_left p₁ hp_dvd
    exact hp₁.ne_one (Nat.isUnit_iff.mp (hN p₁ hpp))
  have hcop : p₁.Coprime N₀ := hp₁.coprime_iff_not_dvd.mpr hnot_dvd
  have hN₀_pos : 0 < N₀ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, mul_zero] at hmul
    omega
  have hp2 : 2 ≤ p₁ := hp₁.two_le
  have hN₀_lt : N₀ < N := by nlinarith
  have hpf : N.primeFactors = insert p₁ N₀.primeFactors := by
    rw [← hmul, Nat.primeFactors_mul hp₁.ne_zero hN₀_pos.ne', hp₁.primeFactors,
      Finset.singleton_union]
  have hp₁_not : p₁ ∉ N₀.primeFactors := fun hmem ↦
    hnot_dvd (Nat.dvd_of_mem_primeFactors hmem)
  exact ⟨p₁, N₀, hp₁, hN₀_sf, hcop, hmul, hN₀_lt, hpf, hp₁_not⟩

private lemma prod_two_sub_inv_pos (N n : ℕ) :
    0 < ∏ p ∈ N.primeFactors, (2 - 1 / (p : ℝ)) ^ n := by
  refine Finset.prod_pos fun p hp ↦ pow_pos ?_ n
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hp_pos : (0 : ℝ) < p := by positivity
  have h1p : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
  linarith

private lemma descFactorial_ge_pow (B u : ℕ) :
    B ^ u ≤ Nat.factorial u * (B + u - 1).choose u := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    B ^ u = ∏ _j ∈ Finset.range u, B := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range u, (B + u - 1 - j) := by
      refine Finset.prod_le_prod (fun j hj ↦ ?_)
      rw [Finset.mem_range] at hj
      omega

private lemma descFactorial_le_pow (A u : ℕ) :
    Nat.factorial (u + 1) * (A + u).choose (u + 1) ≤ (A + u + 1) ^ (u + 1) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    ∏ j ∈ Finset.range (u + 1), (A + u - j) ≤ ∏ _j ∈ Finset.range (u + 1), (A + u + 1) := by
      refine Finset.prod_le_prod (fun j _ ↦ ?_)
      omega
    _ = (A + u + 1) ^ (u + 1) := by rw [Finset.prod_const, Finset.card_range]

private lemma tendsto_const_div_mul_rpow_inv (c p₁ : ℝ) (hc : 0 < c) (hp₁ : 0 < p₁) :
    Filter.Tendsto (fun m : ℕ ↦ (c / (m : ℝ)) ^ (1 / ((m : ℝ) * p₁)))
      Filter.atTop (𝓝 1) := by
  have h1 : Filter.Tendsto (fun m : ℕ ↦ c ^ (1 / ((m : ℝ) * p₁))) Filter.atTop (𝓝 1) := by
    have hexp : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) * p₁)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hp₁)
    have h_eq : ∀ m : ℕ, c ^ (1 / ((m : ℝ) * p₁)) =
        Real.exp (Real.log c * (1 / ((m : ℝ) * p₁))) := fun m ↦
      Real.rpow_def_of_pos hc _
    simp_rw [h_eq]
    have hlim0 : Filter.Tendsto (fun m : ℕ ↦ Real.log c * (1 / ((m : ℝ) * p₁)))
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.log c)).mul hexp
    have hlim1 : Filter.Tendsto (fun m : ℕ ↦ Real.exp (Real.log c * (1 / ((m : ℝ) * p₁))))
        Filter.atTop (𝓝 (Real.exp 0)) :=
      Real.continuous_exp.continuousAt.tendsto.comp hlim0
    rwa [Real.exp_zero] at hlim1
  have h2 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(1 : ℝ) / ((m : ℝ) * p₁)))
      Filter.atTop (𝓝 1) := by
    have hr := tendsto_rpow_div_mul_add (-1 : ℝ) p₁ 0 hp₁.ne'.symm
    have hr' := hr.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    refine hr'.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
    simp [add_zero, mul_comm p₁ (m : ℝ)]
  have hmul : Filter.Tendsto
      (fun m : ℕ ↦ c ^ (1 / ((m : ℝ) * p₁)) * (m : ℝ) ^ (-(1 : ℝ) / ((m : ℝ) * p₁)))
      Filter.atTop (𝓝 (1 * 1)) := h1.mul h2
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := by positivity
  rw [div_eq_mul_inv c (m : ℝ), Real.mul_rpow hc.le (inv_nonneg.mpr hm_pos.le),
    Real.inv_rpow hm_pos.le, ← Real.rpow_neg hm_pos.le, ← neg_div]

private lemma card_ge_inductive_step {p₁ N₀ n : ℕ} [Fact p₁.Prime] (hN₀ : Squarefree N₀)
    (hcop : p₁.Coprime N₀) (hn : 1 ≤ n)
    (S : Finset (Fin n → ZMod (p₁ * N₀))) (hS : IsRingKakeyaSet (p₁ * N₀) n S)
    (hIH : ∀ (n' : ℕ), 1 ≤ n' → ∀ T : Finset (Fin n' → ZMod N₀), IsRingKakeyaSet N₀ n' T →
      (N₀ : ℝ) ^ n' / (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n') ≤ (T.card : ℝ)) :
    ((p₁ * N₀ : ℕ) : ℝ) ^ n /
        ((2 - 1 / (p₁ : ℝ)) ^ n * ∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n) ≤
      (S.card : ℝ) := by
  have hp₁ : p₁.Prime := Fact.out
  have hN_sf : Squarefree (p₁ * N₀) := (Nat.squarefree_mul hcop).mpr ⟨hp₁.squarefree, hN₀⟩
  have hp₁_pos : (0 : ℝ) < p₁ := by exact_mod_cast hp₁.pos
  have hN₀_pos : (0 : ℝ) < N₀ := by exact_mod_cast Nat.pos_of_ne_zero hN₀.ne_zero
  let P₀ : ℝ := ∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n
  have hP₀_pos : 0 < P₀ := prod_two_sub_inv_pos N₀ n
  have hq_pos : 0 < (2 - 1 / (p₁ : ℝ)) := by
    have hp2 : (2 : ℝ) ≤ p₁ := by exact_mod_cast hp₁.two_le
    have h1p : 1 / (p₁ : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  have hstep : ∀ m : ℕ, 1 ≤ m →
      (((N₀ * p₁ : ℝ) / ((2 - 1 / (p₁ : ℝ)) + (n : ℝ) / (m * p₁ : ℝ))) ^ n / P₀) *
          (((n : ℝ) / (N₀ * (p₁ : ℝ) ^ 2)) / (m : ℝ)) ^ (1 / ((m * p₁ : ℕ) : ℝ)) ≤
        (S.card : ℝ) := by
    intro m hm
    let t := m * p₁
    let k := t ^ 2
    have ht_pos : 1 ≤ t := Nat.mul_pos hm hp₁.pos
    have hk_pos : 1 ≤ k := Nat.one_le_pow 2 t ht_pos
    have hk_dvd : p₁ ∣ k := ⟨m ^ 2 * p₁, by dsimp [k, t]; ring⟩
    have htn_pos : 1 ≤ t * n := Nat.mul_pos ht_pos hn
    let St : Finset (Fin (t * n) → ZMod (p₁ * N₀)) := powSet (t := t) S
    have hSt_kak : IsRingKakeyaSet (p₁ * N₀) (t * n) St := isRingKakeyaSet_powSet hN_sf hn hS
    have hprod_pow : ∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ (t * n) = P₀ ^ t := by
      dsimp [P₀]
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [mul_comm t n, pow_mul]
    have hfin := finiteK_isRingKakeyaSet_bound hN₀ hcop htn_pos hk_pos hk_dvd St hSt_kak
      (hIH (t * n) htn_pos)
    rw [card_powSet, Nat.cast_pow, hprod_pow] at hfin
    set u := t * n - 1
    have htu : t * n = u + 1 := (Nat.sub_add_cancel htn_pos).symm
    let A := 2 * k - k / p₁
    let B := k * p₁
    have hA_eq : 2 * k - k / p₁ + t * n - 1 = A + u := by omega
    have hB_eq : k * p₁ + t * n - 2 = B + u - 1 := by
      have hB1 : 1 ≤ B := Nat.mul_pos hk_pos hp₁.pos
      omega
    rw [hA_eq, hB_eq] at hfin
    have hfac_lhs := descFactorial_le_pow A u
    have hfac_rhs := descFactorial_ge_pow B u
    have hfac_lhsR : ((Nat.factorial (t * n) : ℕ) : ℝ) * ((A + u).choose (t * n) : ℝ) ≤
        ((A + u + 1 : ℕ) : ℝ) ^ (t * n) := by
      rw [htu]
      exact_mod_cast hfac_lhs
    have hfac_rhsR : (B : ℝ) ^ u ≤ ((Nat.factorial u : ℕ) : ℝ) * ((B + u - 1).choose u : ℝ) := by
      exact_mod_cast hfac_rhs
    have hfac_pos : (0 : ℝ) < (Nat.factorial (t * n) : ℝ) := by positivity
    have hmul_fac := mul_le_mul_of_nonneg_left hfin hfac_pos.le
    have hLHS_le :
        ((N₀ : ℝ) ^ u / P₀ ^ t) * ((t * n : ℝ) * (B : ℝ) ^ u) ≤
          (S.card : ℝ) ^ t * ((A + u + 1 : ℕ) : ℝ) ^ (t * n) := by
      have hfac_rel : ((Nat.factorial (t * n) : ℕ) : ℝ) =
          (t * n : ℝ) * ((Nat.factorial u : ℕ) : ℝ) := by
        exact_mod_cast (by rw [htu, Nat.factorial_succ] :
          Nat.factorial (t * n) = (t * n) * Nat.factorial u)
      have h1 :
          ((N₀ : ℝ) ^ u / P₀ ^ t) * ((t * n : ℝ) * (B : ℝ) ^ u) ≤
            ((N₀ : ℝ) ^ u / P₀ ^ t) *
              ((Nat.factorial (t * n) : ℕ) * ((B + u - 1).choose u : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hfac_rel]
        calc
          ((t : ℝ) * (n : ℝ)) * (B : ℝ) ^ u
            ≤ ((t : ℝ) * (n : ℝ)) *
                (((Nat.factorial u : ℕ) : ℝ) * ((B + u - 1).choose u : ℝ)) :=
              mul_le_mul_of_nonneg_left hfac_rhsR (by positivity)
          _ = (((t : ℝ) * (n : ℝ)) * ((Nat.factorial u : ℕ) : ℝ)) *
                ((B + u - 1).choose u : ℝ) := by
              ring
      have h2 :
          (Nat.factorial (t * n) : ℝ) * ((S.card : ℝ) ^ t * ((A + u).choose (t * n) : ℝ)) ≤
            (S.card : ℝ) ^ t * ((A + u + 1 : ℕ) : ℝ) ^ (t * n) := by
        calc
          (Nat.factorial (t * n) : ℝ) * ((S.card : ℝ) ^ t * ((A + u).choose (t * n) : ℝ))
            = (S.card : ℝ) ^ t * ((Nat.factorial (t * n) : ℝ) * ((A + u).choose (t * n) : ℝ)) := by
              ring
          _ ≤ (S.card : ℝ) ^ t * ((A + u + 1 : ℕ) : ℝ) ^ (t * n) :=
              mul_le_mul_of_nonneg_left hfac_lhsR (pow_nonneg (Nat.cast_nonneg _) t)
      have h3 :
          ((N₀ : ℝ) ^ u / P₀ ^ t) *
              ((Nat.factorial (t * n) : ℕ) * ((B + u - 1).choose u : ℝ)) =
            (Nat.factorial (t * n) : ℝ) *
              (((N₀ : ℝ) ^ u / P₀ ^ t) * ((B + u - 1).choose u : ℝ)) := by ring
      rw [h3] at h1
      exact h1.trans (hmul_fac.trans h2)
    have hAu_le : ((A + u + 1 : ℕ) : ℝ) ≤ (t : ℝ) ^ 2 * (2 - 1 / (p₁ : ℝ)) + (t * n : ℝ) := by
      have hkdiv : k / p₁ = m ^ 2 * p₁ := by
        calc
          k / p₁ = p₁ * (m ^ 2 * p₁) / p₁ := by dsimp [k, t]; ring_nf
          _ = m ^ 2 * p₁ := Nat.mul_div_right _ hp₁.pos
      have hk_le : k / p₁ ≤ 2 * k := by
        have : k / p₁ ≤ k := Nat.div_le_self k p₁
        omega
      have hA_R : (A : ℝ) = (t : ℝ) ^ 2 * (2 - 1 / (p₁ : ℝ)) := by
        dsimp [A]
        rw [Nat.cast_sub hk_le, hkdiv]
        push_cast [k, t]
        field_simp [hp₁_pos.ne']
      have hu_le : (u : ℝ) + 1 ≤ (t * n : ℝ) := by
        rw [← Nat.cast_add_one, ← htu]
        push_cast
        rfl
      push_cast
      linarith
    set D_den : ℝ := (t : ℝ) ^ 2 * (2 - 1 / (p₁ : ℝ)) + (t * n : ℝ)
    have hD_pos : 0 < D_den := by positivity
    have hpow_Au : ((A + u + 1 : ℕ) : ℝ) ^ (t * n) ≤ D_den ^ (t * n) :=
      pow_le_pow_left₀ (by positivity) hAu_le (t * n)
    have hLHS_D :
        ((N₀ : ℝ) ^ u / P₀ ^ t) * ((t * n : ℝ) * (B : ℝ) ^ u) ≤
          (S.card : ℝ) ^ t * D_den ^ (t * n) :=
      hLHS_le.trans (mul_le_mul_of_nonneg_left hpow_Au (pow_nonneg (Nat.cast_nonneg _) t))
    have hNB_pow :
        ((N₀ : ℝ) * (B : ℝ)) ^ (t * n) = (N₀ : ℝ) ^ u * (B : ℝ) ^ u * ((N₀ : ℝ) * (B : ℝ)) := by
      rw [htu, pow_succ, mul_pow]
    have hB_R : (B : ℝ) = (t : ℝ) ^ 2 * (p₁ : ℝ) := by
      dsimp [B, k]
      push_cast
      ring
    have hdiv_D :
        ((((N₀ : ℝ) * (B : ℝ) / D_den) ^ n / P₀) ^ t) *
            (((n : ℝ) / (N₀ * (p₁ : ℝ) ^ 2)) / (m : ℝ)) ≤
          (S.card : ℝ) ^ t := by
      have hterm1 :
          (((N₀ : ℝ) * (B : ℝ) / D_den) ^ n / P₀) ^ t *
              (((n : ℝ) / (N₀ * (p₁ : ℝ) ^ 2)) / (m : ℝ)) =
            (((N₀ : ℝ) ^ u / P₀ ^ t) * ((t * n : ℝ) * (B : ℝ) ^ u)) / D_den ^ (t * n) := by
        rw [div_pow, ← pow_mul, mul_comm n t, div_pow, hNB_pow]
        have htm : (t : ℝ) = (m : ℝ) * (p₁ : ℝ) := by dsimp [t]; push_cast; ring
        have hm_pos : (0 : ℝ) < m := by positivity
        rw [hB_R, htm]
        field_simp
      rw [hterm1, div_le_iff₀ (pow_pos hD_pos _)]
      exact hLHS_D
    have hratio_eq :
        (N₀ : ℝ) * (B : ℝ) / D_den =
          (N₀ * p₁ : ℝ) / ((2 - 1 / (p₁ : ℝ)) + (n : ℝ) / (m * p₁ : ℝ)) := by
      have ht_R : (0 : ℝ) < t := by positivity
      have htm : (t : ℝ) = (m : ℝ) * (p₁ : ℝ) := by dsimp [t]; push_cast; ring
      rw [hB_R]
      dsimp [D_den]
      rw [htm]
      field_simp
    rw [hratio_eq] at hdiv_D
    have ht_real_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hrpow := Real.rpow_le_rpow (by positivity) hdiv_D (inv_nonneg.mpr ht_real_pos.le)
    have hbase_nonneg :
        0 ≤ ((N₀ * p₁ : ℝ) / ((2 - 1 / (p₁ : ℝ)) + (n : ℝ) / (m * p₁ : ℝ))) ^ n / P₀ := by
      positivity
    rw [Real.mul_rpow (pow_nonneg hbase_nonneg t) (by positivity),
      Real.pow_rpow_inv_natCast hbase_nonneg (Nat.ne_of_gt ht_pos),
      Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (Nat.ne_of_gt ht_pos),
      ← one_div] at hrpow
    dsimp only [t] at hrpow
    exact hrpow
  have hlim_ratio :
      Filter.Tendsto
        (fun m : ℕ ↦ ((N₀ * p₁ : ℝ) / ((2 - 1 / (p₁ : ℝ)) + (n : ℝ) / (m * p₁ : ℝ))) ^ n / P₀)
        Filter.atTop
        (𝓝 (((N₀ * p₁ : ℝ) / (2 - 1 / (p₁ : ℝ))) ^ n / P₀)) := by
    refine (Filter.Tendsto.pow ?_ n).div_const P₀
    refine tendsto_const_nhds.div ?_ hq_pos.ne'
    have hzero : Filter.Tendsto (fun m : ℕ ↦ (n : ℝ) / ((m : ℝ) * p₁)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hp₁_pos)
    simpa using tendsto_const_nhds.add hzero
  have hlim_tail :
      Filter.Tendsto
        (fun m : ℕ ↦ (((n : ℝ) / (N₀ * (p₁ : ℝ) ^ 2)) / (m : ℝ)) ^ (1 / ((m * p₁ : ℕ) : ℝ)))
        Filter.atTop (𝓝 1) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hbase := tendsto_const_div_mul_rpow_inv ((n : ℝ) / (N₀ * (p₁ : ℝ) ^ 2)) p₁
      (by positivity) hp₁_pos
    refine hbase.congr' (Filter.Eventually.of_forall fun m ↦ ?_)
    simp [Nat.cast_mul]
  have hlim_all := hlim_ratio.mul hlim_tail
  rw [mul_one] at hlim_all
  have hlim_le :
      ((N₀ * p₁ : ℝ) / (2 - 1 / (p₁ : ℝ))) ^ n / P₀ ≤ (S.card : ℝ) :=
    le_of_tendsto hlim_all (Filter.eventually_atTop.mpr ⟨1, hstep⟩)
  have heq_target :
      ((p₁ * N₀ : ℕ) : ℝ) ^ n / ((2 - 1 / (p₁ : ℝ)) ^ n * P₀) =
        ((N₀ * p₁ : ℝ) / (2 - 1 / (p₁ : ℝ))) ^ n / P₀ := by
    push_cast
    rw [div_pow, div_div, mul_comm (p₁ : ℝ) (N₀ : ℝ), mul_comm ((2 - 1 / (p₁ : ℝ)) ^ n) P₀]
  rw [heq_target]
  exact hlim_le

/-- **Tight lower bound for Kakeya sets over `ZMod N` (`Squarefree N`)**
(`thm:SquarefreeNtheorem`): any Kakeya set `S ⊆ Fin n → ZMod N` (`1 ≤ n`) satisfies
`N^n / ∏_{p ∈ N.primeFactors} (2 - 1 / p)^n ≤ |S|`. -/
theorem card_ge_of_squarefree_isRingKakeyaSet
    {N n : ℕ} (hN : Squarefree N) (hn : 1 ≤ n)
    {S : Finset (Fin n → ZMod N)} (hS : IsRingKakeyaSet N n S) :
    (N : ℝ) ^ n / (∏ p ∈ N.primeFactors, (2 - 1 / (p : ℝ)) ^ n) ≤ (S.card : ℝ) := by
  induction N using Nat.strong_induction_on generalizing n with
  | ind N ih =>
    rcases eq_or_ne N 1 with rfl | hN1
    · have hne : S.Nonempty := nonempty_of_isRingKakeyaSet le_rfl hn hS
      have hcard : (1 : ℝ) ≤ S.card := by exact_mod_cast hne.card_pos
      simpa using hcard
    · have hN_gt1 : 1 < N := by
        have hN0 : N ≠ 0 := hN.ne_zero
        omega
      obtain ⟨p₁, N₀, hp₁, hN₀_sf, hcop, hmul, hN₀_lt, hpf, hp₁_not⟩ :=
        squarefree_decomp_of_one_lt hN hN_gt1
      have hIH_N₀ : ∀ n', 1 ≤ n' → ∀ T : Finset (Fin n' → ZMod N₀),
          IsRingKakeyaSet N₀ n' T →
          (N₀ : ℝ) ^ n' / (∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n') ≤ (T.card : ℝ) :=
        fun n' hn' T hT ↦ ih N₀ hN₀_lt hN₀_sf hn' hT
      have hpf_prod :
          ∏ p ∈ N.primeFactors, (2 - 1 / (p : ℝ)) ^ n =
            (2 - 1 / (p₁ : ℝ)) ^ n * ∏ p ∈ N₀.primeFactors, (2 - 1 / (p : ℝ)) ^ n := by
        rw [hpf, Finset.prod_insert hp₁_not]
      rw [hpf_prod]
      subst hmul
      let _ : Fact p₁.Prime := ⟨hp₁⟩
      exact card_ge_inductive_step hN₀_sf hcop hn S hS hIH_N₀

/-- Corollary of `card_ge_of_squarefree_isRingKakeyaSet`: for square-free `N` with `r` prime
factors, `(N : ℝ) ^ n / 2 ^ (r * n) ≤ (S.card : ℝ)`. -/
theorem card_ge_div_two_pow_of_squarefree_isRingKakeyaSet
    {N n : ℕ} (hN : Squarefree N) (hn : 1 ≤ n)
    {S : Finset (Fin n → ZMod N)} (hS : IsRingKakeyaSet N n S) :
    (N : ℝ) ^ n / (2 : ℝ) ^ (N.primeFactors.card * n) ≤ (S.card : ℝ) := by
  have htight := card_ge_of_squarefree_isRingKakeyaSet hN hn hS
  have hprod_le : ∏ p ∈ N.primeFactors, (2 - 1 / (p : ℝ)) ^ n ≤
      (2 : ℝ) ^ (N.primeFactors.card * n) := by
    calc
      ∏ p ∈ N.primeFactors, (2 - 1 / (p : ℝ)) ^ n
        ≤ ∏ _p ∈ N.primeFactors, (2 : ℝ) ^ n := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ pow_nonneg ?_ n) (fun p hp ↦ ?_)
          · have hp2 : (2 : ℝ) ≤ p := by
              exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            have hp_pos : (0 : ℝ) < p := by positivity
            have h1p : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
            linarith
          · refine pow_le_pow_left₀ ?_ ?_ n
            · have hp2 : (2 : ℝ) ≤ p := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
              have hp_pos : (0 : ℝ) < p := by positivity
              have h1p : 1 / (p : ℝ) ≤ 1 / 2 := by gcongr
              linarith
            · have hp_pos : (0 : ℝ) < p := by
                exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
              linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
      _ = ((2 : ℝ) ^ n) ^ N.primeFactors.card := by rw [Finset.prod_const]
      _ = (2 : ℝ) ^ (N.primeFactors.card * n) := by rw [← pow_mul, mul_comm]
  have hdiv :
      (N : ℝ) ^ n / (2 : ℝ) ^ (N.primeFactors.card * n) ≤
        (N : ℝ) ^ n / (∏ p ∈ N.primeFactors, (2 - 1 / (p : ℝ)) ^ n) :=
    div_le_div_of_nonneg_left (by positivity) (prod_two_sub_inv_pos N n) hprod_le
  exact hdiv.trans htight

/-! ### 5. Square-free upper bound (`thm:squarefreeUpper`) and conjecture (`conj:kakeyaR`) -/

/-- **Saraf–Sudan product upper bound for square-free moduli** (`thm:squarefreeUpper`): there
exists an absolute constant `C > 1` (witnessed by `C = 2`) such that for every square-free `N`
and dimension `1 ≤ n`, there exists a ring Kakeya set `S ⊆ Fin n → ZMod N` with
`|S| ≤ ∏_{p ∈ N.primeFactors} (p^n / 2^(n - 1) + C * p^(n - 1))`. -/
theorem exists_isRingKakeyaSet_squarefree_card_le :
    ∃ C : ℝ, 1 < C ∧ ∀ (N n : ℕ), Squarefree N → 1 ≤ n →
      ∃ S : Finset (Fin n → ZMod N),
        IsRingKakeyaSet N n S ∧
        (S.card : ℝ) ≤
          ∏ p ∈ N.primeFactors, ((p : ℝ) ^ n / 2 ^ (n - 1) + C * (p : ℝ) ^ (n - 1)) := by
  refine ⟨2, one_lt_two, fun N n hN hn ↦ ?_⟩
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases eq_or_ne N 1 with rfl | hN1
    · refine ⟨Finset.univ,
        (isRingKakeyaSet_iff 1 n Finset.univ).mpr
          fun _ ↦ ⟨0, fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)⟩,
        ?_⟩
      simp
    · have hN_gt1 : 1 < N := by
        have hN0 : N ≠ 0 := hN.ne_zero
        omega
      obtain ⟨p₁, N₀, hp₁, hN₀_sf, hcop, hmul, hN₀_lt, hpf, hp₁_not⟩ :=
        squarefree_decomp_of_one_lt hN hN_gt1
      obtain ⟨S₀, hS₀_kak, hS₀_card⟩ := ih N₀ hN₀_lt hN₀_sf
      let _ : Fact p₁.Prime := ⟨hp₁⟩
      let S₁ : Finset (Fin n → ZMod p₁) := Kakeya.sarafSudanSet p₁ n
      have hS₁_kak : IsRingKakeyaSet p₁ n S₁ :=
        (isRingKakeyaSet_iff_prime S₁).mpr (Kakeya.isKakeyaSet_sarafSudanSet hn)
      have hS₁_card : (S₁.card : ℝ) ≤ (p₁ : ℝ) ^ n / 2 ^ (n - 1) + 2 * (p₁ : ℝ) ^ (n - 1) :=
        Kakeya.card_sarafSudanSet_le p₁ n hn
      rw [hpf, Finset.prod_insert hp₁_not]
      subst hmul
      refine ⟨prodChineseRemainderSet hcop S₁ S₀,
        isRingKakeyaSet_prod_chineseRemainder hp₁.ne_zero hN₀_sf.ne_zero hcop hS₁_kak hS₀_kak,
        ?_⟩
      rw [card_prodChineseRemainderSet, Nat.cast_mul]
      exact mul_le_mul hS₁_card hS₀_card (Nat.cast_nonneg _) (by positivity)

/-- **Resolution of the Kakeya set conjecture over `ZMod N` for square-free `N`** (`conj:kakeyaR`):
for all `ε > 0` and `1 ≤ n`, there exists `C > 0` such that every Kakeya set `S ⊆ Fin n → ZMod N`
with `Squarefree N` satisfies `C * N ^ (n - ε) ≤ |S|`. -/
theorem squarefreeKakeyaConjecture_holds : SquarefreeKakeyaConjecture := by
  rw [squarefreeKakeyaConjecture_iff]
  intro ε hε n hn
  set δ : ℝ := ε / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ_pos : 0 < δ := div_pos hε hn_pos
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / δ))
  have hM_rpow : (2 : ℝ) ≤ (M : ℝ) ^ δ := by
    have h1 : ((2 : ℝ) ^ (1 / δ)) ^ δ ≤ (M : ℝ) ^ δ :=
      Real.rpow_le_rpow (by positivity) hM.le hδ_pos.le
    rwa [← Real.rpow_mul zero_le_two, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at h1
  refine ⟨1 / (2 : ℝ) ^ (M * n), by positivity, fun N hN S hS ↦ ?_⟩
  have hlow := card_ge_div_two_pow_of_squarefree_isRingKakeyaSet hN hn hS
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN.ne_zero
  have hN_prod : (N : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_of_squarefree hN).symm
  have hN_delta : (N : ℝ) ^ δ = ∏ p ∈ N.primeFactors, (p : ℝ) ^ δ := by
    rw [hN_prod, Real.finsetProd_rpow _ _ fun p _ ↦ Nat.cast_nonneg p]
  have h2_prod : (2 : ℝ) ^ N.primeFactors.card = ∏ _p ∈ N.primeFactors, (2 : ℝ) := by
    rw [Finset.prod_const]
  have hratio_prod :
      (2 : ℝ) ^ N.primeFactors.card / (N : ℝ) ^ δ =
        ∏ p ∈ N.primeFactors, ((2 : ℝ) / (p : ℝ) ^ δ) := by
    rw [h2_prod, hN_delta, ← Finset.prod_div_distrib]
  let A := N.primeFactors.filter (· < M)
  let B := N.primeFactors.filter (fun p ↦ ¬ p < M)
  have hAB : ∏ p ∈ N.primeFactors, ((2 : ℝ) / (p : ℝ) ^ δ) =
      (∏ p ∈ A, ((2 : ℝ) / (p : ℝ) ^ δ)) * (∏ p ∈ B, ((2 : ℝ) / (p : ℝ) ^ δ)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not N.primeFactors (· < M)]
  have hA_le : ∏ p ∈ A, ((2 : ℝ) / (p : ℝ) ^ δ) ≤ (2 : ℝ) ^ M := by
    have hsub : A ⊆ Finset.range M := fun p hp ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    have hcard_le : A.card ≤ M := (Finset.card_le_card hsub).trans_eq (Finset.card_range M)
    have hterm_le : ∀ p ∈ A, (2 : ℝ) / (p : ℝ) ^ δ ≤ 2 := by
      intro p hp
      have hp1 : (1 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le
      have hp_delta : 1 ≤ (p : ℝ) ^ δ := Real.one_le_rpow hp1 hδ_pos.le
      exact div_le_self zero_le_two hp_delta
    calc
      ∏ p ∈ A, ((2 : ℝ) / (p : ℝ) ^ δ) ≤ ∏ _p ∈ A, (2 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm_le
      _ = (2 : ℝ) ^ A.card := Finset.prod_const _
      _ ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ one_le_two hcard_le
  have hB_le : ∏ p ∈ B, ((2 : ℝ) / (p : ℝ) ^ δ) ≤ 1 := by
    have hterm_le : ∀ p ∈ B, (2 : ℝ) / (p : ℝ) ^ δ ≤ 1 := by
      intro p hp
      have hMp : (M : ℝ) ≤ p := by
        exact_mod_cast Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
      have hp_delta : (2 : ℝ) ≤ (p : ℝ) ^ δ :=
        hM_rpow.trans (Real.rpow_le_rpow (Nat.cast_nonneg M) hMp hδ_pos.le)
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ δ := by positivity
      exact (div_le_one hp_pos).mpr hp_delta
    calc
      ∏ p ∈ B, ((2 : ℝ) / (p : ℝ) ^ δ) ≤ ∏ _p ∈ B, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm_le
      _ = 1 := Finset.prod_const_one
  have hratio_le : (2 : ℝ) ^ N.primeFactors.card / (N : ℝ) ^ δ ≤ (2 : ℝ) ^ M := by
    rw [hratio_prod, hAB]
    calc
      (∏ p ∈ A, ((2 : ℝ) / (p : ℝ) ^ δ)) * (∏ p ∈ B, ((2 : ℝ) / (p : ℝ) ^ δ))
        ≤ (2 : ℝ) ^ M * 1 :=
          mul_le_mul hA_le hB_le (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ = (2 : ℝ) ^ M := mul_one _
  have hpow_le : ((2 : ℝ) ^ N.primeFactors.card / (N : ℝ) ^ δ) ^ n ≤ (2 : ℝ) ^ (M * n) := by
    calc
      ((2 : ℝ) ^ N.primeFactors.card / (N : ℝ) ^ δ) ^ n ≤ ((2 : ℝ) ^ M) ^ n :=
        pow_le_pow_left₀ (by positivity) hratio_le n
      _ = (2 : ℝ) ^ (M * n) := by rw [← pow_mul]
  have hC_bound : (1 / (2 : ℝ) ^ (M * n)) * (N : ℝ) ^ ((n : ℝ) - ε) ≤
      (N : ℝ) ^ n / (2 : ℝ) ^ (N.primeFactors.card * n) := by
    rw [div_pow, ← pow_mul, ← Real.rpow_natCast ((N : ℝ) ^ δ),
      ← Real.rpow_mul hN_pos.le] at hpow_le
    have hδn : δ * (n : ℝ) = ε := div_mul_cancel₀ ε hn_pos.ne'
    rw [hδn] at hpow_le
    rw [Real.rpow_sub hN_pos, Real.rpow_natCast]
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (N.primeFactors.card * n) := by positivity
    have hNeps_pos : (0 : ℝ) < (N : ℝ) ^ ε := by positivity
    rw [div_le_iff₀ hNeps_pos] at hpow_le
    calc
      1 / (2 : ℝ) ^ (M * n) * ((N : ℝ) ^ n / (N : ℝ) ^ ε)
        = (N : ℝ) ^ n / ((2 : ℝ) ^ (M * n) * (N : ℝ) ^ ε) := by ring
      _ ≤ (N : ℝ) ^ n / (2 : ℝ) ^ (N.primeFactors.card * n) :=
          div_le_div_of_nonneg_left (by positivity) h2r_pos hpow_le
  exact hC_bound.trans hlow

end

end Papers.arxiv_2011_11225
