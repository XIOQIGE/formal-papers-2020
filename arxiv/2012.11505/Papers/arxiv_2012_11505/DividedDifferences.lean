module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennadiy Ilyuta, "The generalized
   Gassert-Shor formula as combinatorial Stokes theorem", arXiv:2012.11505 (v1),
   https://arxiv.org/abs/2012.11505. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_11505.Defs
public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Polynomial

/-!
# Newton Divided Differences and Contour Integral Realization (Section 3.6)

Formalizes Section 3.6 (`main.tex` lines 264–285) of Gennadiy Ilyuta, *"The generalized
Gassert-Shor formula as combinatorial Stokes theorem"* (`arXiv:2012.11505v1`) as a sibling leaf to
`Papers.arxiv_2012_11505.SymmetricIdentities`:
1. Algebraic polynomial divided differences (`newtonDividedDiff`, Proposition 5, and Equation (3)
   recovery at `w(z) = z^m`).
2. Linear-functional contour Proposition 5 under sharp local pole avoidance.
3. Complex `CircleIntegral` divided differences (`contourDividedDiff`), equality with
   `newtonDividedDiff` on polynomials enclosing the nodes, and Equation (3) recovery.
-/

namespace Multiset
export PaperLib.Multiset (hsymm hsymm_zero_degree hsymm_one_degree hsymm_cons
  hsymm_singleton hsymm_add_eq_sum_range)
end Multiset

public section

open scoped BigOperators Topology

namespace Papers.arxiv_2012_11505

/-! ## Private Canonical-Path and Complete-Symmetric Helpers -/

private lemma sum_powersetCard_of_card_eq_dd {α G : Type*} [AddCommMonoid G]
    {A : Finset α} {k : ℕ} (hk : A.card = k) (g : Finset α → G) :
    ∑ I ∈ A.powersetCard k, g I = g A := by
  subst hk; rw [Finset.powersetCard_self, Finset.sum_singleton]

private lemma sum_canonicalSharedApery_powersetCard_sub_dd {α G : Type*} [AddCommGroup G]
    (F : Multiset α → G) (f : ℕ → α) {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1),
          (F (f (canonicalGap S i + m) ::ₘ J.val.map f) -
            F (f (canonicalGap S i) ::ₘ J.val.map f)) =
      (∑ I ∈ (aperyFinset S m).powersetCard p, F (I.val.map f)) -
        ∑ I ∈ (residueRange m).powersetCard p, F (I.val.map f) := by
  have hins (A : Finset ℕ) (z : ℕ) (hz : z ∉ A) :
      ∑ I ∈ (insert z A).powersetCard p, F (I.val.map f) =
        (∑ I ∈ A.powersetCard p, F (I.val.map f)) +
          ∑ J ∈ A.powersetCard (p - 1), F (f z ::ₘ J.val.map f) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
    rw [Nat.add_sub_cancel, Finset.powersetCard_succ_insert hz k, Finset.sum_union
      (Finset.disjoint_left.mpr fun I hI₁ hI₂ ↦ by
        rcases Finset.mem_image.mp hI₂ with ⟨J, _, rfl⟩
        exact hz ((Finset.mem_powersetCard.mp hI₁).1 (Finset.mem_insert_self z J))),
      Finset.sum_image fun J₁ h₁ J₂ h₂ hEq ↦ by
        have he := congrArg (fun T : Finset ℕ ↦ T.erase z) hEq
        rwa [Finset.erase_insert (fun h ↦ hz ((Finset.mem_powersetCard.mp h₁).1 h)),
          Finset.erase_insert (fun h ↦ hz ((Finset.mem_powersetCard.mp h₂).1 h))] at he]
    exact congrArg _ (Finset.sum_congr rfl fun J hJ ↦ by
      rw [Finset.insert_val_of_notMem (fun h ↦ hz ((Finset.mem_powersetCard.mp hJ).1 h)),
        Multiset.map_cons])
  have h5 := sum_Icc_canonicalPath_diff hS
    (fun V ↦ ∑ I ∈ (aperyFinset V m).powersetCard p, F (I.val.map f))
  rw [aperyFinset_top] at h5; rw [← h5]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [aperyFinset_canonicalPath_eq_insert hS hm_pos hi.1 hi.2,
    aperyFinset_canonicalPath_sub_one_eq_insert hS hm hm_pos hi.1 hi.2,
    hins _ _ (canonicalGap_add_notMem_canonicalSharedApery S m i),
    hins _ _ (canonicalGap_notMem_canonicalSharedApery hS hm hm_pos hi.1 hi.2),
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]

private lemma sum_canonicalSharedApery_sub_of_eq_dd {α G : Type*} [AddCommGroup G]
    (F : Multiset α → G) (f : ℕ → α) {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus,
        (F (f (canonicalGap S i + m) ::ₘ (canonicalSharedApery S m i).val.map f) -
          F (f (canonicalGap S i) ::ₘ (canonicalSharedApery S m i).val.map f)) =
      F ((aperyFinset S m).val.map f) - F ((residueRange m).val.map f) := by
  have h6 := sum_canonicalSharedApery_powersetCard_sub_dd F f hS hm hm_pos hm_pos
  rw [sum_powersetCard_of_card_eq_dd (card_aperyFinset hS hm),
    sum_powersetCard_of_card_eq_dd (card_residueRange m)] at h6
  rw [← h6]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi
  rw [sum_powersetCard_of_card_eq_dd (card_canonicalSharedApery hS hm hm_pos hi.1 hi.2)]

private lemma mem_nodeFinset_of_mem_aperyFinset_canonicalPath {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {m i a : ℕ} (ha : a ∈ aperyFinset (canonicalPath S i) m) :
    a ∈ residueRange m ∪ (gapFinset S).image (· + m) := by
  rw [mem_aperyFinset_iff (isNumericalSemigroup_canonicalPath hS i),
    AddSubmonoid.mem_aperySet_iff_sub_notMem] at ha
  rw [Finset.mem_union, mem_residueRange_iff, Finset.mem_image]
  by_cases hlt : a < m
  · exact Or.inl hlt
  · have hle : m ≤ a := Nat.le_of_not_lt hlt
    exact Or.inr ⟨a - m, (mem_gapFinset_iff hS).mpr
      (fun hmem ↦ ha.2 hle (le_canonicalPath S i hmem)), Nat.sub_add_cancel hle⟩

private lemma canonicalGap_mem_nodeFinset {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) {i : ℕ} (hi_pos : 1 ≤ i)
    (hi : i ≤ S.numericalGenus) :
    canonicalGap S i ∈ residueRange m ∪ (gapFinset S).image (· + m) :=
  mem_nodeFinset_of_mem_aperyFinset_canonicalPath hS <| by
    rw [aperyFinset_canonicalPath_sub_one_eq_insert hS hm hm_pos hi_pos hi]
    exact Finset.mem_insert_self _ _

private lemma canonicalGap_add_mem_nodeFinset {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (m : ℕ) {i : ℕ} (hi_pos : 1 ≤ i) (hi : i ≤ S.numericalGenus) :
    canonicalGap S i + m ∈ residueRange m ∪ (gapFinset S).image (· + m) := by
  rw [Finset.mem_union, Finset.mem_image]; refine Or.inr ⟨canonicalGap S i, ?_, rfl⟩
  rw [gapFinset_eq_image_Icc hS, Finset.mem_image]; exact ⟨i, Finset.mem_Icc.mpr ⟨hi_pos, hi⟩, rfl⟩

private lemma hsymm_cons_sub_dd {R : Type*} [CommRing R] (s : Multiset R) (x y : R) :
    ∀ {k : ℕ}, 1 ≤ k →
      (y ::ₘ s).hsymm k - (x ::ₘ s).hsymm k = (y - x) * (x ::ₘ y ::ₘ s).hsymm (k - 1) := by
  have aux : ∀ j : ℕ, (y ::ₘ s).hsymm (j + 1) - (x ::ₘ s).hsymm (j + 1) =
      (y - x) * (x ::ₘ y ::ₘ s).hsymm j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Multiset.hsymm_cons y s (j + 1), Multiset.hsymm_cons x s (j + 1),
        Multiset.hsymm_cons x (y ::ₘ s) j]; linear_combination x * ih
  intro k hk; obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]; exact aux j

/-! ## Algebraic Polynomial Divided Differences -/

/-- The polynomial Newton divided difference `Δ(w(z); s)` (`main.tex` line 266), defined to be `0`
when `s = 0` and the Cauchy residue at infinity of `w(z) / ∏_{x ∈ s} (z - x)` via
`Multiset.hsymm` for `s.card ≥ 1`. -/
noncomputable def newtonDividedDiff {R : Type*} [CommRing R] (w : Polynomial R)
    (s : Multiset R) : R :=
  if s.card = 0 then 0
  else ∑ r ∈ Finset.Icc (s.card - 1) w.natDegree, w.coeff r * s.hsymm (r - (s.card - 1))

theorem newtonDividedDiff_def {R : Type*} [CommRing R] (w : Polynomial R) (s : Multiset R) :
    newtonDividedDiff w s = if s.card = 0 then 0 else
      ∑ r ∈ Finset.Icc (s.card - 1) w.natDegree, w.coeff r * s.hsymm (r - (s.card - 1)) := by
  rfl

@[simp]
theorem newtonDividedDiff_zero {R : Type*} [CommRing R] (w : Polynomial R) :
    newtonDividedDiff w 0 = 0 := by simp [newtonDividedDiff_def]

/-- For a single node `s = {x}`, `Δ(w(z); x) = w(x)` (`main.tex` line 266). -/
@[simp]
theorem newtonDividedDiff_singleton {R : Type*} [CommRing R] (w : Polynomial R) (x : R) :
    newtonDividedDiff w {x} = w.eval x := by
  rw [newtonDividedDiff_def, Multiset.card_singleton,
    ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.one_ne_zero), Nat.sub_self,
    show Finset.Icc 0 w.natDegree = Finset.range (w.natDegree + 1) from by ext r; simp,
    Polynomial.eval_eq_sum_range]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Nat.sub_zero, Multiset.hsymm_singleton]

/-- Divided-difference recurrence for `newtonDividedDiff`:
`Δ(w; y ::ₘ s) - Δ(w; x ::ₘ s) = (y - x) Δ(w; x ::ₘ y ::ₘ s)`. -/
theorem newtonDividedDiff_cons_sub {R : Type*} [CommRing R] (w : Polynomial R) (s : Multiset R)
    (x y : R) :
    newtonDividedDiff w (y ::ₘ s) - newtonDividedDiff w (x ::ₘ s) =
      (y - x) * newtonDividedDiff w (x ::ₘ y ::ₘ s) := by
  rw [newtonDividedDiff_def, newtonDividedDiff_def, newtonDividedDiff_def]
  simp only [Multiset.card_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.add_sub_cancel]
  rw [← Finset.sum_sub_distrib]
  by_cases hle : s.card ≤ w.natDegree
  · have hIcc : Finset.Icc s.card w.natDegree =
        insert s.card (Finset.Icc (s.card + 1) w.natDegree) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Multiset.hsymm_zero_degree, mul_one, sub_self, zero_add,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_Icc] at hr
    rw [← mul_sub, hsymm_cons_sub_dd s x y (by omega), show r - s.card - 1 = r - (s.card + 1)
      by omega]; ring
  · simp [Finset.Icc_eq_empty hle, Finset.Icc_eq_empty (show ¬ s.card + 1 ≤ w.natDegree by omega)]

/-- **Proposition 5** (`main.tex` lines 270–276): Newton divided difference identity along the
canonical path for `1 ≤ p`. -/
theorem prop5_newtonDividedDiff {R : Type*} [CommRing R] (w : Polynomial R) (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus, (f (canonicalGap S i + m) - f (canonicalGap S i)) *
        ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1),
          newtonDividedDiff w
            (f (canonicalGap S i) ::ₘ f (canonicalGap S i + m) ::ₘ J.val.map f) =
      (∑ I ∈ (aperyFinset S m).powersetCard p, newtonDividedDiff w (I.val.map f)) -
        ∑ I ∈ (residueRange m).powersetCard p, newtonDividedDiff w (I.val.map f) := by
  rw [← sum_canonicalSharedApery_powersetCard_sub_dd (newtonDividedDiff w) f hS hm hm_pos hp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun J _ ↦ (newtonDividedDiff_cons_sub w (J.val.map f)
    (f (canonicalGap S i)) (f (canonicalGap S i + m))).symm

/-- **Specialization of Proposition 5 to `p = m`** (`main.tex` lines 277–283). -/
theorem prop5_newtonDividedDiff_full {R : Type*} [CommRing R] (w : Polynomial R) (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus, (f (canonicalGap S i + m) - f (canonicalGap S i)) *
        newtonDividedDiff w (f (canonicalGap S i) ::ₘ f (canonicalGap S i + m) ::ₘ
          (canonicalSharedApery S m i).val.map f) =
      newtonDividedDiff w ((aperyFinset S m).val.map f) -
        newtonDividedDiff w ((residueRange m).val.map f) := by
  rw [← sum_canonicalSharedApery_sub_of_eq_dd (newtonDividedDiff w) f hS hm hm_pos]
  exact Finset.sum_congr rfl fun i _ ↦ (newtonDividedDiff_cons_sub w _ _ _).symm

/-- For a multiset `s` of cardinality `m ≥ 1`, `Δ(z^m; s) = ∑_{x ∈ s} x` (`main.tex` line 284). -/
theorem newtonDividedDiff_monomial_self {R : Type*} [CommRing R] {s : Multiset R} {m : ℕ}
    (hcard : s.card = m) (hm_pos : 0 < m) :
    newtonDividedDiff (Polynomial.monomial m 1) s = s.sum := by
  by_cases hR : Nontrivial R
  · rw [newtonDividedDiff_def, hcard, ite_eq_right_iff.mpr (fun h ↦ absurd h hm_pos.ne'),
      Polynomial.natDegree_monomial_eq m one_ne_zero]
    rw [Finset.sum_eq_single m]
    · rw [Polynomial.coeff_monomial_same, one_mul, show m - (m - 1) = 1 by omega,
        Multiset.hsymm_one_degree]
    · intro r _ hrm
      rw [Polynomial.coeff_monomial]
      simp [hrm.symm]
    · exact fun hnot ↦ (hnot (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).elim
  · have := not_nontrivial_iff_subsingleton.mp hR; exact Subsingleton.elim _ _

/-- For a multiset `s` of cardinality `m + 1`, `Δ(z^m; s) = 1` (`main.tex` line 284). -/
theorem newtonDividedDiff_monomial_succ {R : Type*} [CommRing R] {s : Multiset R} {m : ℕ}
    (hcard : s.card = m + 1) :
    newtonDividedDiff (Polynomial.monomial m 1) s = 1 := by
  by_cases hR : Nontrivial R
  · rw [newtonDividedDiff_def, hcard, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
      Nat.add_sub_cancel, Polynomial.natDegree_monomial_eq m one_ne_zero, Finset.Icc_self,
      Finset.sum_singleton, Nat.sub_self, Polynomial.coeff_monomial_same,
      Multiset.hsymm_zero_degree, mul_one]
  · have := not_nontrivial_iff_subsingleton.mp hR; exact Subsingleton.elim _ _

/-- **Specialization of Proposition 5 to `p = m` and `w(z) = z^m`, recovering Equation (3)**
(`main.tex` line 284). -/
theorem prop5_newtonDividedDiff_monomial_recover {R : Type*} [CommRing R] (f : ℕ → R)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus, (f (canonicalGap S i + m) - f (canonicalGap S i)) =
      (∑ a ∈ aperyFinset S m, f a) - ∑ i ∈ residueRange m, f i := by
  have h := prop5_newtonDividedDiff_full (Polynomial.monomial m (1 : R)) f hS hm hm_pos
  rw [newtonDividedDiff_monomial_self (by rw [Multiset.card_map, ← Finset.card_def,
      card_aperyFinset hS hm]) hm_pos, newtonDividedDiff_monomial_self
      (by rw [Multiset.card_map, ← Finset.card_def, card_residueRange]) hm_pos,
    ← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at h
  rw [← h]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  rw [newtonDividedDiff_monomial_succ (by rw [Multiset.card_cons, Multiset.card_cons,
    Multiset.card_map, ← Finset.card_def, card_canonicalSharedApery hS hm hm_pos hi.1 hi.2]; omega),
    mul_one]

/-! ## Linear-Functional Contour Formulation -/

/-- **Linear-functional / contour-integral derivation of Proposition 5 from Proposition 2**
(`main.tex` lines 266–276) under the sharp local pole-avoidance hypothesis on
`residueRange m ∪ (gapFinset S).image (· + m)`. -/
theorem prop5_contour_linear {U K : Type*} [Field K] (z : U → K) (L : (U → K) →ₗ[K] K)
    (f : ℕ → K) {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S)
    (hm_pos : 0 < m)
    (hz : ∀ u, ∀ a ∈ residueRange m ∪ (gapFinset S).image (· + m), z u - f a ≠ 0)
    {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus, (f (canonicalGap S i + m) - f (canonicalGap S i)) *
        ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1),
          L (fun u ↦ (z u - f (canonicalGap S i))⁻¹ * (z u - f (canonicalGap S i + m))⁻¹ *
            ∏ a ∈ J, (z u - f a)⁻¹) =
      (∑ I ∈ (aperyFinset S m).powersetCard p, L (fun u ↦ ∏ a ∈ I, (z u - f a)⁻¹)) -
        ∑ I ∈ (residueRange m).powersetCard p, L (fun u ↦ ∏ a ∈ I, (z u - f a)⁻¹) := by
  let F : Multiset K → K := fun s ↦ L (fun u ↦ (s.map (fun x ↦ (z u - x)⁻¹)).prod)
  have hF : ∀ I : Finset ℕ, F (I.val.map f) = L (fun u ↦ ∏ a ∈ I, (z u - f a)⁻¹) :=
    fun I ↦ by dsimp [F]; congr 1; ext u; rw [Multiset.map_map]; rfl
  have h6 := sum_canonicalSharedApery_powersetCard_sub_dd F f hS hm hm_pos hp
  simp_rw [hF] at h6; rw [← h6]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun J _ ↦ ?_
  have hstep :
      (fun u ↦ ((f (canonicalGap S i + m) ::ₘ J.val.map f).map (fun x ↦ (z u - x)⁻¹)).prod) -
        (fun u ↦ ((f (canonicalGap S i) ::ₘ J.val.map f).map (fun x ↦ (z u - x)⁻¹)).prod) =
      (f (canonicalGap S i + m) - f (canonicalGap S i)) •
        fun u ↦ (z u - f (canonicalGap S i))⁻¹ * (z u - f (canonicalGap S i + m))⁻¹ *
          ∏ a ∈ J, (z u - f a)⁻¹ := by
    ext u
    have h1 := hz u _ (canonicalGap_mem_nodeFinset hS hm hm_pos hi.1 hi.2)
    have h2 := hz u _ (canonicalGap_add_mem_nodeFinset hS m hi.1 hi.2)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_map]
    change (z u - f (canonicalGap S i + m))⁻¹ * (∏ a ∈ J, (z u - f a)⁻¹) -
        (z u - f (canonicalGap S i))⁻¹ * (∏ a ∈ J, (z u - f a)⁻¹) =
      (f (canonicalGap S i + m) - f (canonicalGap S i)) * ((z u - f (canonicalGap S i))⁻¹ *
        (z u - f (canonicalGap S i + m))⁻¹ * ∏ a ∈ J, (z u - f a)⁻¹)
    field_simp [h1, h2]; ring
  dsimp [F]; rw [← map_sub, hstep, map_smul, smul_eq_mul]

/-- **Specialization of the linear-functional / contour-integral derivation of Proposition 5 to
`p = m`** (`main.tex` lines 277–283). -/
theorem prop5_contour_linear_full {U K : Type*} [Field K] (z : U → K) (L : (U → K) →ₗ[K] K)
    (f : ℕ → K) {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S)
    (hm_pos : 0 < m)
    (hz : ∀ u, ∀ a ∈ residueRange m ∪ (gapFinset S).image (· + m), z u - f a ≠ 0) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus, (f (canonicalGap S i + m) - f (canonicalGap S i)) *
        L (fun u ↦ (z u - f (canonicalGap S i))⁻¹ * (z u - f (canonicalGap S i + m))⁻¹ *
          ∏ a ∈ canonicalSharedApery S m i, (z u - f a)⁻¹) =
      L (fun u ↦ ∏ a ∈ aperyFinset S m, (z u - f a)⁻¹) -
        L (fun u ↦ ∏ a ∈ residueRange m, (z u - f a)⁻¹) := by
  have h := prop5_contour_linear z L f hS hm hm_pos hz hm_pos
  rw [sum_powersetCard_of_card_eq_dd (card_aperyFinset hS hm),
    sum_powersetCard_of_card_eq_dd (card_residueRange m)] at h
  rw [← h]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  rw [sum_powersetCard_of_card_eq_dd (card_canonicalSharedApery hS hm hm_pos hi.1 hi.2)]

/-! ## Complex Contour Integral Divided Differences (`CircleIntegral`) -/

/-- The complex contour integral Newton divided difference
`Δ(w(z); x_1, …, x_p) := (2πi)⁻¹ ∮_{C(c, R)} w(z) / ∏_{x ∈ s} (z - x) dz`
(`main.tex` line 266). -/
noncomputable def contourDividedDiff (w : ℂ → ℂ) (c : ℂ) (R : ℝ) (s : Multiset ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(c, R), w z / (s.map (fun x ↦ z - x)).prod

theorem contourDividedDiff_def (w : ℂ → ℂ) (c : ℂ) (R : ℝ) (s : Multiset ℂ) :
    contourDividedDiff w c R s = (2 * Real.pi * Complex.I)⁻¹ *
      ∮ z in C(c, R), w z / (s.map (fun x ↦ z - x)).prod := by rfl

private lemma continuous_multiset_prod_sub (t : Multiset ℂ) :
    Continuous (fun z : ℂ ↦ (t.map (fun a ↦ z - a)).prod) := by
  induction t using Multiset.induction_on with
  | empty => simpa using continuous_const
  | cons a t ih =>
    simp_rw [Multiset.map_cons, Multiset.prod_cons]
    exact (continuous_id.sub continuous_const).mul ih

private lemma multiset_prod_sub_ne_zero {t : Multiset ℂ} {c : ℂ} {R : ℝ}
    (ht : ∀ a ∈ t, a ∉ Metric.sphere c |R|) {z : ℂ} (hz : z ∈ Metric.sphere c |R|) :
    (t.map (fun a ↦ z - a)).prod ≠ 0 := by
  refine Multiset.prod_ne_zero fun h0 ↦ ?_
  rcases Multiset.mem_map.mp h0 with ⟨a, ha, ha0⟩
  exact ht a ha (sub_eq_zero.mp ha0 ▸ hz)

private lemma circleIntegrable_div_multiset_prod_sub {w : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hw : ContinuousOn w (Metric.sphere c |R|)) {t : Multiset ℂ}
    (ht : ∀ a ∈ t, a ∉ Metric.sphere c |R|) :
    CircleIntegrable (fun z ↦ w z / (t.map (fun a ↦ z - a)).prod) c R :=
  (hw.div (continuous_multiset_prod_sub t).continuousOn
    (fun _ hz ↦ multiset_prod_sub_ne_zero ht hz)).circleIntegrable'

/-- Divided-difference recurrence for the complex contour integral divided difference
(`main.tex` lines 266–268). -/
theorem contourDividedDiff_cons_sub {w : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hw : ContinuousOn w (Metric.sphere c |R|)) (s : Multiset ℂ) {x y : ℂ}
    (hx : x ∉ Metric.sphere c |R|) (hy : y ∉ Metric.sphere c |R|)
    (hs : ∀ a ∈ s, a ∉ Metric.sphere c |R|) :
    contourDividedDiff w c R (y ::ₘ s) - contourDividedDiff w c R (x ::ₘ s) =
      (y - x) * contourDividedDiff w c R (x ::ₘ y ::ₘ s) := by
  rw [contourDividedDiff_def, contourDividedDiff_def, contourDividedDiff_def]
  have hIy := circleIntegrable_div_multiset_prod_sub hw
    fun a ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hy) (hs a)
  have hIx := circleIntegrable_div_multiset_prod_sub hw
    fun a ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ hx) (hs a)
  have heq : (∮ z in C(c, R), (w z / ((y ::ₘ s).map (fun a ↦ z - a)).prod -
        w z / ((x ::ₘ s).map (fun a ↦ z - a)).prod)) =
      ∮ z in C(c, R), (y - x) * (w z / ((x ::ₘ y ::ₘ s).map (fun a ↦ z - a)).prod) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hz := circleMap_mem_sphere' c R θ
    have hzx : circleMap c R θ - x ≠ 0 := sub_ne_zero.mpr fun h ↦ hx (h ▸ hz)
    have hzy : circleMap c R θ - y ≠ 0 := sub_ne_zero.mpr fun h ↦ hy (h ▸ hz)
    have hzs := multiset_prod_sub_ne_zero hs hz
    congr 1; simp only [Multiset.map_cons, Multiset.prod_cons]; field_simp [hzx, hzy, hzs]; ring
  rw [← mul_sub, ← circleIntegral.integral_sub hIy hIx, heq,
    circleIntegral.integral_const_mul (y - x)]; ring

private lemma map_f_notMem_sphere_of_mem_node {f : ℕ → ℂ} {c : ℂ} {R : ℝ}
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ}
    (hf : ∀ a ∈ residueRange m ∪ (gapFinset S).image (· + m), f a ∉ Metric.sphere c |R|)
    {i p : ℕ} {J : Finset ℕ}
    (hJ : J ∈ (canonicalSharedApery S m i).powersetCard (p - 1)) :
    ∀ x ∈ J.val.map f, x ∉ Metric.sphere c |R| := by
  intro x hx; rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
  have haT : a ∈ canonicalSharedApery S m i := (Finset.mem_powersetCard.mp hJ).1 ha
  rw [canonicalSharedApery_def] at haT
  exact hf a (mem_nodeFinset_of_mem_aperyFinset_canonicalPath hS (Finset.mem_of_mem_erase haT))

/-- **Proposition 5 for complex contour integrals** (`main.tex` lines 270–276). -/
theorem prop5_contourIntegral (w : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hw : ContinuousOn w (Metric.sphere c |R|)) (f : ℕ → ℂ)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    (hf : ∀ a ∈ residueRange m ∪ (gapFinset S).image (· + m), f a ∉ Metric.sphere c |R|)
    {p : ℕ} (hp : 1 ≤ p) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus, (f (canonicalGap S i + m) - f (canonicalGap S i)) *
        ∑ J ∈ (canonicalSharedApery S m i).powersetCard (p - 1),
          contourDividedDiff w c R
            (f (canonicalGap S i) ::ₘ f (canonicalGap S i + m) ::ₘ J.val.map f) =
      (∑ I ∈ (aperyFinset S m).powersetCard p, contourDividedDiff w c R (I.val.map f)) -
        ∑ I ∈ (residueRange m).powersetCard p, contourDividedDiff w c R (I.val.map f) := by
  rw [← sum_canonicalSharedApery_powersetCard_sub_dd (contourDividedDiff w c R) f hS hm hm_pos hp]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_Icc] at hi; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun J hJ ↦ (contourDividedDiff_cons_sub hw (J.val.map f)
    (hf _ (canonicalGap_mem_nodeFinset hS hm hm_pos hi.1 hi.2))
    (hf _ (canonicalGap_add_mem_nodeFinset hS m hi.1 hi.2))
    (map_f_notMem_sphere_of_mem_node hS hf hJ)).symm

/-- **Specialization of Proposition 5 for complex contour integrals to `p = m`**
(`main.tex` lines 277–283). -/
theorem prop5_contourIntegral_full (w : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hw : ContinuousOn w (Metric.sphere c |R|)) (f : ℕ → ℂ)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m)
    (hf : ∀ a ∈ residueRange m ∪ (gapFinset S).image (· + m), f a ∉ Metric.sphere c |R|) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus, (f (canonicalGap S i + m) - f (canonicalGap S i)) *
        contourDividedDiff w c R (f (canonicalGap S i) ::ₘ f (canonicalGap S i + m) ::ₘ
          (canonicalSharedApery S m i).val.map f) =
      contourDividedDiff w c R ((aperyFinset S m).val.map f) -
        contourDividedDiff w c R ((residueRange m).val.map f) := by
  have h := prop5_contourIntegral w c R hw f hS hm hm_pos hf hm_pos
  rw [sum_powersetCard_of_card_eq_dd (card_aperyFinset hS hm),
    sum_powersetCard_of_card_eq_dd (card_residueRange m)] at h
  rw [← h]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  rw [sum_powersetCard_of_card_eq_dd (card_canonicalSharedApery hS hm hm_pos hi.1 hi.2)]

private lemma summable_norm_hsymm_mul_inv_pow {R : ℝ} (hR : 0 < R) (s : Multiset ℂ)
    (hs : ∀ x ∈ s, ‖x‖ < R) : Summable (fun k : ℕ ↦ ‖s.hsymm k‖ * R⁻¹ ^ k) := by
  induction s using Multiset.induction_on with
  | empty =>
    refine summable_of_ne_finset_zero (s := {0}) fun k hk ↦ ?_
    simp [show k ≠ 0 by simpa using hk]
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self _ _)
    have ih' := ih (fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy))
    have hx0 : 0 ≤ ‖x‖ * R⁻¹ := mul_nonneg (norm_nonneg x) (inv_nonneg.mpr hR.le)
    have hlt1 : ‖x‖ * R⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one hR]; exact hx
    have hconv := (summable_norm_sum_mul_range_of_summable_norm
      ((summable_geometric_of_lt_one hx0 hlt1).congr fun j ↦
        (Real.norm_of_nonneg (by positivity)).symm)
      (ih'.congr fun k ↦ (Real.norm_of_nonneg (by positivity)).symm)).congr fun k ↦
        Real.norm_of_nonneg (Finset.sum_nonneg fun j _ ↦ by positivity)
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hconv
    rw [← Multiset.singleton_add, Multiset.hsymm_add_eq_sum_range]
    calc ‖∑ j ∈ Finset.range (k + 1), ({x} : Multiset ℂ).hsymm j * s.hsymm (k - j)‖ * R⁻¹ ^ k
      _ ≤ (∑ j ∈ Finset.range (k + 1), ‖x ^ j * s.hsymm (k - j)‖) * R⁻¹ ^ k := by
          gcongr; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
            rw [Multiset.hsymm_singleton])
      _ = ∑ j ∈ Finset.range (k + 1), (‖x‖ * R⁻¹) ^ j * (‖s.hsymm (k - j)‖ * R⁻¹ ^ (k - j)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, mul_pow, show R⁻¹ ^ k = R⁻¹ ^ j * R⁻¹ ^ (k - j) by
            rw [← pow_add, Nat.add_sub_cancel' hjk]]; ring

private lemma hasSum_hsymm_mul_inv_pow {R : ℝ} (hR : 0 < R) (s : Multiset ℂ)
    (hs : ∀ x ∈ s, ‖x‖ < R) {z : ℂ} (hz : ‖z‖ = R) :
    HasSum (fun k : ℕ ↦ s.hsymm k * z⁻¹ ^ k) (s.map (fun x ↦ (1 - x * z⁻¹)⁻¹)).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [show (fun k : ℕ ↦ (0 : Multiset ℂ).hsymm k * z⁻¹ ^ k) = fun k ↦ if k = 0 then 1 else 0
        from funext fun k ↦ by by_cases hk : k = 0 <;> simp [hk],
      Multiset.map_zero, Multiset.prod_zero]
    exact hasSum_ite_eq 0 1
  | cons x s ih =>
    have hx := hs x (Multiset.mem_cons_self _ _)
    have ih' := ih (fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy))
    have hxz : ‖x * z⁻¹‖ < 1 := by
      rw [norm_mul, norm_inv, hz, ← div_eq_mul_inv, div_lt_one hR]; exact hx
    have hmul := hasSum_sum_range_mul_of_summable_norm
      (f := fun j ↦ (x * z⁻¹) ^ j) (g := fun k ↦ s.hsymm k * z⁻¹ ^ k)
      (by simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hxz)
      (by simpa only [norm_mul, norm_pow, norm_inv, hz] using
        summable_norm_hsymm_mul_inv_pow hR s (fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy)))
    rw [(hasSum_geometric_of_norm_lt_one hxz).tsum_eq, ih'.tsum_eq] at hmul
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine hmul.congr_fun fun k ↦ ?_
    rw [← Multiset.singleton_add, Multiset.hsymm_add_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Multiset.hsymm_singleton, mul_pow, show z⁻¹ ^ k = z⁻¹ ^ j * z⁻¹ ^ (k - j) by
      rw [← pow_add, Nat.add_sub_cancel' hjk]]; ring

private lemma inv_pow_mul_prod_one_sub_inv (s : Multiset ℂ) {z : ℂ} (hz0 : z ≠ 0) :
    z⁻¹ ^ s.card * (s.map (fun x ↦ (1 - x * z⁻¹)⁻¹)).prod =
      ((s.map (fun x ↦ z - x)).prod)⁻¹ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    have hzx' : z⁻¹ * (1 - x * z⁻¹)⁻¹ = (z - x)⁻¹ := by
      rw [← mul_inv, mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ hz0, mul_one]
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.map_cons,
      Multiset.prod_cons, Multiset.prod_cons, mul_inv, ← ih]
    linear_combination (z⁻¹ ^ s.card * (s.map (fun x ↦ (1 - x * z⁻¹)⁻¹)).prod) * hzx'

private lemma circleIntegral_partial_poly_hsymm (w : Polynomial ℂ) {R : ℝ} (hR : 0 < R)
    (s : Multiset ℂ) (hs0 : s.card ≠ 0) {N : ℕ} (hN : w.natDegree + 1 ≤ N) :
    (∮ z in C(0, R), ∑ k ∈ Finset.range N, w.eval z * z⁻¹ ^ s.card * (s.hsymm k * z⁻¹ ^ k)) =
      (2 * Real.pi * Complex.I) * newtonDividedDiff w s := by
  have h0not : (0 : ℂ) ∉ Metric.sphere (0 : ℂ) |R| := fun h ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_zero, abs_of_pos hR] at h; exact hR.ne h
  have hint_eq :
      (∮ z in C(0, R), ∑ k ∈ Finset.range N, w.eval z * z⁻¹ ^ s.card * (s.hsymm k * z⁻¹ ^ k)) =
        ∮ z in C(0, R), ∑ r ∈ Finset.range (w.natDegree + 1),
          ∑ k ∈ Finset.range N, (w.coeff r * s.hsymm k) * (z - 0) ^ ((r : ℤ) - s.card - k) := by
    refine circleIntegral.integral_congr hR.le fun z hz ↦ ?_
    have hz0 : z ≠ 0 := fun h ↦ hR.ne (by simpa [h] using hz)
    rw [Polynomial.eval_eq_sum_range]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_zero, sub_eq_add_neg, sub_eq_add_neg, zpow_add₀ hz0, zpow_add₀ hz0,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_natCast, inv_pow, inv_pow]; ring
  rw [hint_eq, circleIntegral.integral_fun_sum]
  · have hsub_sum :
        (∑ r ∈ Finset.range (w.natDegree + 1), ∮ z in C(0, R), ∑ k ∈ Finset.range N,
            (w.coeff r * s.hsymm k) * (z - 0) ^ ((r : ℤ) - s.card - k)) =
          ∑ r ∈ Finset.range (w.natDegree + 1), if s.card - 1 ≤ r then
            (2 * Real.pi * Complex.I) * (w.coeff r * s.hsymm (r - (s.card - 1))) else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ w.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [circleIntegral.integral_fun_sum]
      · simp_rw [circleIntegral.integral_const_mul]
        by_cases hrc : s.card - 1 ≤ r
        · rw [ite_eq_left_iff.mpr (fun h ↦ (h hrc).elim), Finset.sum_eq_single (r - (s.card - 1))]
          · rw [show ((r : ℤ) - s.card - (r - (s.card - 1) : ℕ)) = -1 by omega]
            simp only [zpow_neg_one, circleIntegral.integral_sub_center_inv 0 hR.ne']; ring
          · intro k _ hkne; rw [circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 R, mul_zero]
          · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (by omega))).elim
        · rw [ite_eq_right_iff.mpr (fun h ↦ (hrc h).elim)]
          exact Finset.sum_eq_zero fun k _ ↦ by
            rw [circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 R, mul_zero]
      · exact fun k _ ↦ ((circleIntegrable_sub_zpow_iff (c := 0) (w := 0) (R := R)
          (n := (r : ℤ) - s.card - k)).mpr (Or.inr (Or.inr h0not))).const_mul _
    rw [hsub_sum, ← Finset.sum_filter, show Finset.filter (fun r ↦ s.card - 1 ≤ r)
        (Finset.range (w.natDegree + 1)) = Finset.Icc (s.card - 1) w.natDegree from by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega,
      ← Finset.mul_sum, newtonDividedDiff_def, ite_eq_right_iff.mpr (fun h ↦ (hs0 h).elim)]
  · exact fun r _ ↦ CircleIntegrable.fun_sum _ fun k _ ↦
      ((circleIntegrable_sub_zpow_iff (c := 0) (w := 0) (R := R)
        (n := (r : ℤ) - s.card - k)).mpr (Or.inr (Or.inr h0not))).const_mul _

/-- On `C(0, R)` enclosing all nodes of `s`, the complex contour integral divided difference of a
polynomial `w : Polynomial ℂ` equals `newtonDividedDiff w s` (`main.tex` lines 260–266). -/
theorem contourDividedDiff_poly_eq_newtonDividedDiff (w : Polynomial ℂ) {R : ℝ} (hR : 0 < R)
    (s : Multiset ℂ) (hs : ∀ x ∈ s, ‖x‖ < R) :
    contourDividedDiff (fun z ↦ w.eval z) 0 R s = newtonDividedDiff w s := by
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  by_cases hs0 : s.card = 0
  · rw [Multiset.card_eq_zero.mp hs0, contourDividedDiff_def, newtonDividedDiff_zero]
    have hint : (∮ z in C(0, R), w.eval z / ((0 : Multiset ℂ).map (fun x ↦ z - x)).prod) = 0 := by
      rw [show (fun z : ℂ ↦ w.eval z / ((0 : Multiset ℂ).map (fun x ↦ z - x)).prod) = fun z ↦
          ∑ r ∈ Finset.range (w.natDegree + 1), w.coeff r * z ^ r from by
        ext z; simp [Polynomial.eval_eq_sum_range], circleIntegral.integral_fun_sum]
      · exact Finset.sum_eq_zero fun r _ ↦ by
          rw [circleIntegral.integral_const_mul, show (fun z : ℂ ↦ z ^ r) =
            fun z ↦ (z - 0) ^ (r : ℤ)
            from by ext z; simp, circleIntegral.integral_sub_zpow_of_ne (by omega) 0 0 R, mul_zero]
      · exact fun r _ ↦ ((continuous_const.mul (continuous_pow r)).continuousOn).circleIntegrable'
    rw [hint, mul_zero]
  · let C : ℝ := (∑ r ∈ Finset.range (w.natDegree + 1), ‖w.coeff r‖ * R ^ r) * R⁻¹ ^ s.card
    let f_term : ℕ → ℂ → ℂ := fun k z ↦ w.eval z * z⁻¹ ^ s.card * (s.hsymm k * z⁻¹ ^ k)
    have hbound (k : ℕ) (z : ℂ) (hz : z ∈ Metric.sphere (0 : ℂ) R) :
        ‖f_term k z‖ ≤ C * (‖s.hsymm k‖ * R⁻¹ ^ k) := by
      have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hw_le : ‖w.eval z‖ ≤ ∑ r ∈ Finset.range (w.natDegree + 1), ‖w.coeff r‖ * R ^ r := by
        rw [Polynomial.eval_eq_sum_range]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by rw [norm_mul, norm_pow, hzn])
      dsimp only [f_term, C]; rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, hzn]
      gcongr
    have hcont (N : ℕ) : ContinuousOn (fun z ↦ ∑ k ∈ Finset.range N, f_term k z)
        (Metric.sphere (0 : ℂ) R) := by
      have hinv : ContinuousOn (fun z : ℂ ↦ z⁻¹) (Metric.sphere (0 : ℂ) R) :=
        continuousOn_inv₀.mono fun z hz h0 ↦
          hR.ne (by simpa [Set.mem_singleton_iff.mp h0] using hz)
      induction Finset.range N using Finset.induction_on with
      | empty => simpa using continuousOn_const
      | @insert k t hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact (((w.continuous.continuousOn).mul (hinv.pow s.card)).mul
          (continuousOn_const.mul (hinv.pow k))).add ih
    have hlim := TendstoUniformlyOn.tendsto_circleIntegral_of_continuousOn hR.le
      (Filter.Eventually.of_forall hcont)
      (tendstoUniformlyOn_tsum_nat ((summable_norm_hsymm_mul_inv_pow hR s hs).mul_left C) hbound)
    rw [show (∮ z in C(0, R), ∑' k, f_term k z) =
        ∮ z in C(0, R), w.eval z / (s.map (fun x ↦ z - x)).prod from
      circleIntegral.integral_congr hR.le fun z hz ↦ by
        have hzn : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
        have hz0 : z ≠ 0 := fun h ↦ by rw [h, norm_zero] at hzn; linarith
        dsimp only [f_term]
        rw [tsum_mul_left, (hasSum_hsymm_mul_inv_pow hR s hs hzn).tsum_eq, mul_assoc,
          inv_pow_mul_prod_one_sub_inv s hz0, div_eq_mul_inv]] at hlim
    have hconst : Filter.Tendsto (fun N ↦ ∮ z in C(0, R), ∑ k ∈ Finset.range N, f_term k z)
        Filter.atTop (𝓝 ((2 * Real.pi * Complex.I) * newtonDividedDiff w s)) :=
      tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨w.natDegree + 1, fun N hN ↦
        (circleIntegral_partial_poly_hsymm w hR s hs0 hN).symm⟩)
    rw [contourDividedDiff_def, tendsto_nhds_unique hlim hconst, inv_mul_cancel_left₀ h2piI]

/-- For `s` of cardinality `m ≥ 1` inside `‖x‖ < R`, `Δ(z^m; s) = ∑_{x ∈ s} x`. -/
theorem contourDividedDiff_pow_self {R : ℝ} (hR : 0 < R) (s : Multiset ℂ)
    (hs : ∀ x ∈ s, ‖x‖ < R) {m : ℕ} (hcard : s.card = m) (hm_pos : 0 < m) :
    contourDividedDiff (fun z : ℂ ↦ z ^ m) 0 R s = s.sum := by
  rw [show (fun z : ℂ ↦ z ^ m) = fun z ↦ (Polynomial.monomial m (1 : ℂ)).eval z from by ext z; simp,
    contourDividedDiff_poly_eq_newtonDividedDiff (Polynomial.monomial m 1) hR s hs,
    newtonDividedDiff_monomial_self hcard hm_pos]

/-- For `s` of cardinality `m + 1` inside `‖x‖ < R`, `Δ(z^m; s) = 1`. -/
theorem contourDividedDiff_pow_succ {R : ℝ} (hR : 0 < R) (s : Multiset ℂ)
    (hs : ∀ x ∈ s, ‖x‖ < R) {m : ℕ} (hcard : s.card = m + 1) :
    contourDividedDiff (fun z : ℂ ↦ z ^ m) 0 R s = 1 := by
  rw [show (fun z : ℂ ↦ z ^ m) = fun z ↦ (Polynomial.monomial m (1 : ℂ)).eval z from by ext z; simp,
    contourDividedDiff_poly_eq_newtonDividedDiff (Polynomial.monomial m 1) hR s hs,
    newtonDividedDiff_monomial_succ hcard]

/-- **Specialization of Proposition 5 via complex contour integration to `p = m` and
`w(z) = z^m`, recovering Equation (3)** (`main.tex` line 284). -/
theorem prop5_contourIntegral_monomial_recover (f : ℕ → ℂ)
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {m : ℕ} (hm : m ∈ S) (hm_pos : 0 < m) :
    ∑ i ∈ Finset.Icc 1 S.numericalGenus, (f (canonicalGap S i + m) - f (canonicalGap S i)) =
      (∑ a ∈ aperyFinset S m, f a) - ∑ i ∈ residueRange m, f i := by
  let R : ℝ := 1 + ∑ a ∈ residueRange m ∪ (gapFinset S).image (· + m), ‖f a‖
  have hR : 0 < R := by dsimp [R]; positivity
  have hlt {a : ℕ} (ha : a ∈ residueRange m ∪ (gapFinset S).image (· + m)) : ‖f a‖ < R := by
    have := Finset.single_le_sum (f := fun b ↦ ‖f b‖) (fun _ _ ↦ norm_nonneg _) ha
    dsimp [R]; linarith
  have hprop := prop5_contourIntegral_full (fun z : ℂ ↦ z ^ m) 0 R
    (continuous_pow m).continuousOn f hS hm hm_pos fun a ha hmem ↦ (hlt ha).ne
      (by simpa [Metric.mem_sphere, dist_zero_right, abs_of_pos hR] using hmem)
  rw [contourDividedDiff_pow_self hR _ (fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
        exact hlt (mem_nodeFinset_of_mem_aperyFinset_canonicalPath hS
          (by rwa [canonicalPath_genus])))
      (by rw [Multiset.card_map, ← Finset.card_def, card_aperyFinset hS hm]) hm_pos,
    contourDividedDiff_pow_self hR _ (fun x hx ↦ by
        rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩; exact hlt (Finset.mem_union_left _ ha))
      (by rw [Multiset.card_map, ← Finset.card_def, card_residueRange]) hm_pos,
    ← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum] at hprop
  rw [← hprop]; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  have hs_Ti : ∀ x ∈ f (canonicalGap S i) ::ₘ f (canonicalGap S i + m) ::ₘ
      (canonicalSharedApery S m i).val.map f, ‖x‖ < R := fun x hx ↦ by
    rcases Multiset.mem_cons.mp hx with rfl | hx1
    · exact hlt (canonicalGap_mem_nodeFinset hS hm hm_pos hi.1 hi.2)
    · rcases Multiset.mem_cons.mp hx1 with rfl | hx2
      · exact hlt (canonicalGap_add_mem_nodeFinset hS m hi.1 hi.2)
      · rcases Multiset.mem_map.mp hx2 with ⟨a, ha, rfl⟩
        rw [canonicalSharedApery_def] at ha
        exact hlt (mem_nodeFinset_of_mem_aperyFinset_canonicalPath hS (Finset.mem_of_mem_erase ha))
  rw [contourDividedDiff_pow_succ hR _ hs_Ti (by rw [Multiset.card_cons, Multiset.card_cons,
    Multiset.card_map, ← Finset.card_def, card_canonicalSharedApery hS hm hm_pos hi.1 hi.2]; omega),
    mul_one]

end Papers.arxiv_2012_11505
