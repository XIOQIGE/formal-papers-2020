module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel L. Lapidus, Hùng Lũ', Machiel van
   Frankenhuijsen, "$p$-adic fractal strings of arbitrary rational dimensions and Cantor
   strings", arXiv:2012.11535 (v1), https://arxiv.org/abs/2012.11535v1. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.Padics.HeightOneSpectrum
public import Papers.arxiv_2012_11535.ValuationsAndExpansions
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Basic
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ShortIntervalPrimes
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Finite Adèles, Integral Adèle Topology, and Prime-Power Cofinite Limits

Section 2 ("Preliminaries", lines 247--271) of Michel L. Lapidus, Hùng Lũ', and Machiel van
Frankenhuijsen (`arXiv:2012.11535v1`), together with the cofinite convergence prerequisites for
unconditional complex Euler products and prime powers $(p : \mathbb{C})^w$ over `Nat.Primes`.

## Main declarations

* `finiteAdeleCoord`, `finiteAdeleCoordRingHom`, `mkFiniteAdele`: $p$-adic coordinate projections
  and restricted-product construction on `FiniteAdeleRing ℤ ℚ`.
* `infiniteAdeleRealRingEquiv`, `infiniteAdeleRealHomeomorph`, `adeleRingEquivRealProd`,
  `adeleHomeomorphRealProd`: topological and ring decompositions
  $\mathbb{Q}_\infty \simeq \mathbb{R}$ and $\mathbb{A}_{\mathbb{Q}} \simeq \mathbb{R} \times
  \mathbb{A}_0$.
* `mem_integralAdeles_rat_iff`, `AdelicIntSpace`, `adelicIntSpaceHomeomorphPi`,
  `instTotallyDisconnectedSpaceAdelicIntSpace`, `adelicIntSpaceHomeomorphIntegralFiniteAdeles`,
  `instCompactSpaceIntegralAdelesRat`: coordinate-norm characterization of
  `IsDedekindDomain.FiniteAdeleRing.integralAdeles ℤ ℚ` and its totally disconnected compact
  ultrametric carrier.
* `adelicBasicBall`, `isOpen_adelicBasicBall`, `isCompact_adelicBasicBall`,
  `exists_integralFiniteAdeles_ne_zero_norm_eq_zero_and_not_subadditive`: Tate's basic open
  compact neighborhoods $\prod_p p^{r_p}\mathbb{Z}_p$ and non-norm witness for the multiplicative
  product norm on $\mathbb{A}_0$.
* `tendsto_cofinite_one_of_hasProd_ne_zero`, `exists_prime_Ioc_mul_of_pos`,
  `tendsto_prime_cpow_one_iff`: cofinite limit $f(i) \to 1$ of convergent nonzero complex products
  and prime-power cofinite limit characterization $p^w \to 1 \iff w = 0$.

## Source correspondence

* Section 2, lines 247--271: `finiteAdeleCoord`, `finiteAdeleCoordRingHom`, `mkFiniteAdele`,
  `infiniteAdeleRealRingEquiv`, `infiniteAdeleRealHomeomorph`, `adeleRingEquivRealProd`,
  `adeleHomeomorphRealProd`, `mem_integralAdeles_rat_iff`, `AdelicIntSpace`,
  `adelicIntSpaceHomeomorphPi`, `adelicIntSpaceHomeomorphIntegralFiniteAdeles`,
  `adelicBasicBall`, `isOpen_adelicBasicBall`, `isCompact_adelicBasicBall`,
  `exists_integralFiniteAdeles_ne_zero_norm_eq_zero_and_not_subadditive`.
* Section 2, line 259: `instTotallyDisconnectedSpaceAdelicIntSpace`.
* Adèlic product and prime-power cofinite convergence prerequisites:
  `tendsto_cofinite_one_of_hasProd_ne_zero`, `exists_prime_Ioc_mul_of_pos`,
  `tendsto_prime_cpow_one_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_11535

section AdelesRat
open Filter Topology NumberField IsDedekindDomain Rat.HeightOneSpectrum

/-- The $p$-adic coordinate $x_p \in \mathbb{Q}_p$ of a finite adèle over $\mathbb{Q}$. -/
noncomputable def finiteAdeleCoord (x : FiniteAdeleRing ℤ ℚ) (p : Nat.Primes) : ℚ_[p.1] :=
  (Padic.adicCompletionEquiv ℤ p).symm (x ((primesEquiv (R := ℤ)).symm p))
/-- Definitional unfolding of `finiteAdeleCoord`. -/
theorem finiteAdeleCoord_def (x : FiniteAdeleRing ℤ ℚ) (p : Nat.Primes) :
    finiteAdeleCoord x p =
      (Padic.adicCompletionEquiv ℤ p).symm (x ((primesEquiv (R := ℤ)).symm p)) := rfl
/-- Coordinate projection at `p : Nat.Primes` bundled as a ring homomorphism. -/
noncomputable def finiteAdeleCoordRingHom (p : Nat.Primes) : FiniteAdeleRing ℤ ℚ →+* ℚ_[p.1] where
  toFun x := finiteAdeleCoord x p
  map_one' := map_one _
  map_mul' x y := map_mul (Padic.adicCompletionEquiv ℤ p).symm (x _) (y _)
  map_zero' := map_zero _
  map_add' x y := map_add (Padic.adicCompletionEquiv ℤ p).symm (x _) (y _)
/-- Evaluation of `finiteAdeleCoordRingHom`. -/
@[simp, grind =] theorem finiteAdeleCoordRingHom_apply (p : Nat.Primes) (x : FiniteAdeleRing ℤ ℚ) :
    finiteAdeleCoordRingHom p x = finiteAdeleCoord x p := rfl
/-- Coordinate of $0 \in \mathrm{FiniteAdeleRing}\,\mathbb{Z}\,\mathbb{Q}$ at `p`. -/
@[simp, grind =] theorem finiteAdeleCoord_zero (p : Nat.Primes) : finiteAdeleCoord 0 p = 0 :=
  map_zero (finiteAdeleCoordRingHom p)
/-- Coordinate of $1 \in \mathrm{FiniteAdeleRing}\,\mathbb{Z}\,\mathbb{Q}$ at `p`. -/
@[simp, grind =] theorem finiteAdeleCoord_one (p : Nat.Primes) : finiteAdeleCoord 1 p = 1 :=
  map_one (finiteAdeleCoordRingHom p)
/-- Additivity of `finiteAdeleCoord`. -/
@[simp, grind =] theorem finiteAdeleCoord_add (x y : FiniteAdeleRing ℤ ℚ) (p : Nat.Primes) :
    finiteAdeleCoord (x + y) p = finiteAdeleCoord x p + finiteAdeleCoord y p :=
  map_add (finiteAdeleCoordRingHom p) x y
/-- Subtraction preservation for `finiteAdeleCoord`. -/
@[simp, grind =] theorem finiteAdeleCoord_sub (x y : FiniteAdeleRing ℤ ℚ) (p : Nat.Primes) :
    finiteAdeleCoord (x - y) p = finiteAdeleCoord x p - finiteAdeleCoord y p :=
  map_sub (finiteAdeleCoordRingHom p) x y
/-- Negation preservation for `finiteAdeleCoord`. -/
@[simp, grind =] theorem finiteAdeleCoord_neg (x : FiniteAdeleRing ℤ ℚ) (p : Nat.Primes) :
    finiteAdeleCoord (-x) p = -finiteAdeleCoord x p := map_neg (finiteAdeleCoordRingHom p) x
/-- Multiplicativity of `finiteAdeleCoord`. -/
@[simp, grind =] theorem finiteAdeleCoord_mul (x y : FiniteAdeleRing ℤ ℚ) (p : Nat.Primes) :
    finiteAdeleCoord (x * y) p = finiteAdeleCoord x p * finiteAdeleCoord y p :=
  map_mul (finiteAdeleCoordRingHom p) x y
/-- Diagonal rational embedding into `FiniteAdeleRing ℤ ℚ` evaluates to `(q : ℚ_[p.1])`. -/
@[simp, grind =] theorem finiteAdeleCoord_algebraMap (q : ℚ) (p : Nat.Primes) :
    finiteAdeleCoord (algebraMap ℚ (FiniteAdeleRing ℤ ℚ) q) p = q := by
  rw [finiteAdeleCoord_def, IsDedekindDomain.FiniteAdeleRing.algebraMap_apply]
  exact AlgEquivClass.commutes (Padic.adicCompletionEquiv ℤ p).symm q
/-- Continuity of `finiteAdeleCoord · p` on `FiniteAdeleRing ℤ ℚ`. -/
theorem continuous_finiteAdeleCoord (p : Nat.Primes) :
    Continuous (fun x : FiniteAdeleRing ℤ ℚ ↦ finiteAdeleCoord x p) :=
  (Padic.adicCompletionEquiv ℤ p).symm.continuous.comp
    (RestrictedProduct.continuous_eval ((primesEquiv (R := ℤ)).symm p))
/-- Extensionality of finite adèles over $\mathbb{Q}$ across $p$-adic coordinates. -/
theorem finiteAdele_ext_iff {x y : FiniteAdeleRing ℤ ℚ} :
    x = y ↔ ∀ p : Nat.Primes, finiteAdeleCoord x p = finiteAdeleCoord y p := by
  refine ⟨fun h p ↦ h ▸ rfl, fun h ↦ DFunLike.ext x y fun v ↦ ?_⟩
  have hinj := (Padic.adicCompletionEquiv ℤ ((primesEquiv (R := ℤ)) v)).symm.injective
    (h ((primesEquiv (R := ℤ)) v))
  have hv_eq : (primesEquiv (R := ℤ)).symm ((primesEquiv (R := ℤ)) v) = v :=
    primesEquiv.symm_apply_apply v
  exact eq_of_heq ((congr_arg_heq x hv_eq).symm.trans
    ((heq_of_eq hinj).trans (congr_arg_heq y hv_eq)))

private lemma norm_finiteAdeleCoord_le_one_iff (x : FiniteAdeleRing ℤ ℚ) (p : Nat.Primes) :
    ‖finiteAdeleCoord x p‖ ≤ 1 ↔
      x ((primesEquiv (R := ℤ)).symm p) ∈
        ((primesEquiv (R := ℤ)).symm p).adicCompletionIntegers ℚ := by
  refine ⟨fun hle ↦ ?_, fun hmem ↦ ?_⟩
  · let z : ℤ_[p.1] := ⟨finiteAdeleCoord x p, hle⟩
    have hcoe := PadicInt.coe_adicCompletionIntegersEquiv_apply ℤ p z
    have hz : Padic.adicCompletionEquiv ℤ p (z : ℚ_[p.1]) = x ((primesEquiv (R := ℤ)).symm p) :=
      (Padic.adicCompletionEquiv ℤ p).apply_symm_apply _
    rw [← hz, ← hcoe]; exact (PadicInt.adicCompletionIntegersEquiv ℤ p z).2
  · let w : ((primesEquiv (R := ℤ)).symm p).adicCompletionIntegers ℚ := ⟨_, hmem⟩
    have hcoe := PadicInt.coe_adicCompletionIntegersEquiv_symm_apply ℤ p w
    rw [finiteAdeleCoord_def]; change ‖(Padic.adicCompletionEquiv ℤ p).symm (w : _).1‖ ≤ 1
    rw [← hcoe]; exact PadicInt.norm_le_one _
/-- Every finite adèle over $\mathbb{Q}$ has $\|x_p\|_p \le 1$ for cofinitely many primes. -/
theorem eventually_cofinite_norm_finiteAdeleCoord_le_one (x : FiniteAdeleRing ℤ ℚ) :
    ∀ᶠ p : Nat.Primes in Filter.cofinite, ‖finiteAdeleCoord x p‖ ≤ 1 := by
  simp_rw [norm_finiteAdeleCoord_le_one_iff]
  exact (primesEquiv (R := ℤ)).symm.injective.tendsto_cofinite x.2
/-- Construct a finite adèle in `FiniteAdeleRing ℤ ℚ` from cofinite-unit-ball coordinates. -/
noncomputable def mkFiniteAdele (x : ∀ p : Nat.Primes, ℚ_[p.1])
    (hx : ∀ᶠ p in Filter.cofinite, ‖x p‖ ≤ 1) : FiniteAdeleRing ℤ ℚ :=
  ⟨fun v ↦ (adicCompletion.padicEquiv v).symm (x (primesEquiv v)), by
    filter_upwards [(primesEquiv (R := ℤ)).injective.tendsto_cofinite hx] with v hv
    obtain ⟨w, hw, hw_eq⟩ := (adicCompletion.padicEquiv_bijOn v).2.2 hv
    rwa [← hw_eq, ContinuousAlgEquiv.symm_apply_apply]⟩
/-- Definitional unfolding of `mkFiniteAdele`. -/
theorem mkFiniteAdele_def (x : ∀ p : Nat.Primes, ℚ_[p.1])
    (hx : ∀ᶠ p in Filter.cofinite, ‖x p‖ ≤ 1) (v : HeightOneSpectrum ℤ) :
    mkFiniteAdele x hx v = (adicCompletion.padicEquiv v).symm (x (primesEquiv v)) := rfl
/-- Coordinate evaluation of `mkFiniteAdele`. -/
@[simp, grind =] theorem finiteAdeleCoord_mkFiniteAdele (x : ∀ p : Nat.Primes, ℚ_[p.1])
    (hx : ∀ᶠ p in Filter.cofinite, ‖x p‖ ≤ 1) (p : Nat.Primes) :
    finiteAdeleCoord (mkFiniteAdele x hx) p = x p := by
  apply EquivLike.injective (Padic.adicCompletionEquiv ℤ p)
  refine ((Padic.adicCompletionEquiv ℤ p).apply_symm_apply _).trans ?_
  let hp_eq := ((primesEquiv (R := ℤ)).apply_symm_apply p).symm
  let cEquiv := ContinuousAlgEquiv.cast (R := ℚ) (A := fun q : Nat.Primes ↦ ℚ_[q.1]) hp_eq
  have hcast : x (primesEquiv ((primesEquiv (R := ℤ)).symm p)) = cEquiv (x p) :=
    (eq_of_heq ((congr_arg_heq x hp_eq.symm).trans (cast_heq _ (x p)).symm)).trans
      ((Equiv.cast_apply _ (x p)).symm.trans
        (ContinuousAlgEquiv.cast_apply (R := ℚ) (A := fun q : Nat.Primes ↦ ℚ_[q.1]) hp_eq
          (x p)).symm)
  exact (congrArg (adicCompletion.padicEquiv ((primesEquiv (R := ℤ)).symm p)).symm hcast).trans
    (ContinuousAlgEquiv.trans_apply cEquiv
      (adicCompletion.padicEquiv ((primesEquiv (R := ℤ)).symm p)).symm (x p)).symm
/-- Reconstructing a finite adèle from `finiteAdeleCoord` is the identity. -/
@[simp, grind =] theorem mkFiniteAdele_finiteAdeleCoord (x : FiniteAdeleRing ℤ ℚ) :
    mkFiniteAdele (finiteAdeleCoord x) (eventually_cofinite_norm_finiteAdeleCoord_le_one x) = x :=
  finiteAdele_ext_iff.mpr fun p ↦ finiteAdeleCoord_mkFiniteAdele _ _ p

/-- Ring isomorphism $\mathbb{Q}_\infty \simeq+* \mathbb{R}$ via `Rat.infinitePlace`. -/
noncomputable def infiniteAdeleRealRingEquiv : InfiniteAdeleRing ℚ ≃+* ℝ :=
  (RingEquiv.piUnique InfinitePlace.Completion).trans
    (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace)
/-- Definitional evaluation of `infiniteAdeleRealRingEquiv`. -/
theorem infiniteAdeleRealRingEquiv_def (x : InfiniteAdeleRing ℚ) :
    infiniteAdeleRealRingEquiv x =
      InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace
        (x Rat.infinitePlace) := rfl
/-- `infiniteAdeleRealRingEquiv` maps `algebraMap ℚ _ q` to `(q : ℝ)`. -/
@[simp, grind =] theorem infiniteAdeleRealRingEquiv_algebraMap (q : ℚ) :
    infiniteAdeleRealRingEquiv (algebraMap ℚ (InfiniteAdeleRing ℚ) q) = (q : ℝ) :=
  eq_ratCast (infiniteAdeleRealRingEquiv.toRingHom.comp (algebraMap ℚ (InfiniteAdeleRing ℚ))) q
/-- Homeomorphism $\mathbb{Q}_\infty \simeq_t \mathbb{R}$ matching `infiniteAdeleRealRingEquiv`. -/
noncomputable def infiniteAdeleRealHomeomorph : InfiniteAdeleRing ℚ ≃ₜ ℝ :=
  (Homeomorph.piUnique InfinitePlace.Completion).trans
    (InfinitePlace.Completion.isometryEquivRealOfIsReal Rat.isReal_infinitePlace).toHomeomorph
/-- Underlying map of `infiniteAdeleRealHomeomorph`. -/
@[simp, grind =] theorem coe_infiniteAdeleRealHomeomorph :
    ⇑infiniteAdeleRealHomeomorph = ⇑infiniteAdeleRealRingEquiv := rfl
/-- Ring isomorphism $\mathbb{A}_{\mathbb{Q}} \simeq+* \mathbb{R} \times \mathbb{A}_0$. -/
noncomputable def adeleRingEquivRealProd : AdeleRing ℤ ℚ ≃+* ℝ × FiniteAdeleRing ℤ ℚ :=
  RingEquiv.prodCongr infiniteAdeleRealRingEquiv (RingEquiv.refl _)
/-- Definitional unfolding of `adeleRingEquivRealProd`. -/
theorem adeleRingEquivRealProd_def (x : AdeleRing ℤ ℚ) :
    adeleRingEquivRealProd x = (infiniteAdeleRealRingEquiv x.1, x.2) := rfl
/-- First component of `adeleRingEquivRealProd`. -/
@[simp, grind =] theorem adeleRingEquivRealProd_fst (x : AdeleRing ℤ ℚ) :
    (adeleRingEquivRealProd x).1 = infiniteAdeleRealRingEquiv x.1 := rfl
/-- Second component of `adeleRingEquivRealProd`. -/
@[simp, grind =] theorem adeleRingEquivRealProd_snd (x : AdeleRing ℤ ℚ) :
    (adeleRingEquivRealProd x).2 = x.2 := rfl
/-- Inverse of `adeleRingEquivRealProd`. -/
@[simp, grind =] theorem adeleRingEquivRealProd_symm_apply (y : ℝ × FiniteAdeleRing ℤ ℚ) :
    adeleRingEquivRealProd.symm y = (infiniteAdeleRealRingEquiv.symm y.1, y.2) := rfl
/-- Homeomorphism $\mathbb{A}_{\mathbb{Q}} \simeq_t \mathbb{R} \times \mathbb{A}_0$. -/
noncomputable def adeleHomeomorphRealProd : AdeleRing ℤ ℚ ≃ₜ ℝ × FiniteAdeleRing ℤ ℚ :=
  infiniteAdeleRealHomeomorph.prodCongr (Homeomorph.refl _)

/-- Coordinate-norm membership characterization for the canonical integral finite adèle
subalgebra `IsDedekindDomain.FiniteAdeleRing.integralAdeles ℤ ℚ` ($\prod_p \mathbb{Z}_p \subseteq
\mathbb{A}_0$). -/
theorem mem_integralAdeles_rat_iff {x : FiniteAdeleRing ℤ ℚ} :
    x ∈ FiniteAdeleRing.integralAdeles ℤ ℚ ↔ ∀ p : Nat.Primes, ‖finiteAdeleCoord x p‖ ≤ 1 := by
  rw [FiniteAdeleRing.mem_integralAdeles]
  simp_rw [norm_finiteAdeleCoord_le_one_iff]
  refine ⟨fun h p ↦ h ((primesEquiv (R := ℤ)).symm p), fun h v ↦ ?_⟩
  have hv := h ((primesEquiv (R := ℤ)) v); rwa [primesEquiv.symm_apply_apply] at hv

/-- Genuine ultrametric carrier for $\prod_{p} \mathbb{Z}_p$. -/
@[ext] structure AdelicIntSpace where
  /-- The $p$-adic integer coordinate $x_p \in \mathbb{Z}_p$ at each prime `p : Nat.Primes`. -/
  coord : ∀ p : Nat.Primes, ℤ_[p.1]
/-- Default zero element of `AdelicIntSpace`. -/
noncomputable instance instInhabitedAdelicIntSpace : Inhabited AdelicIntSpace := ⟨⟨fun _ ↦ 0⟩⟩
local instance instNonemptyNatPrimes : Nonempty Nat.Primes := ⟨⟨2, Nat.prime_two⟩⟩
private lemma adelicInt_term_nonneg (x y : AdelicIntSpace) (p : Nat.Primes) :
    0 ≤ (p.1 : ℝ)⁻¹ * ‖x.coord p - y.coord p‖ :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p.1)) (norm_nonneg _)
private lemma bddAbove_adelicInt_term (x y : AdelicIntSpace) :
    BddAbove (Set.range fun p : Nat.Primes ↦ (p.1 : ℝ)⁻¹ * ‖x.coord p - y.coord p‖) :=
  ⟨1, Set.forall_mem_range.mpr fun p ↦
    (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast p.2.one_lt.le))
      (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩
/-- Supremum metric distance on `AdelicIntSpace`. -/
noncomputable instance instDistAdelicIntSpace : Dist AdelicIntSpace where
  dist x y := ⨆ p : Nat.Primes, (p.1 : ℝ)⁻¹ * ‖x.coord p - y.coord p‖
/-- Explicit formula for the metric distance on `AdelicIntSpace`. -/
theorem adelicIntSpace_dist_eq (x y : AdelicIntSpace) :
    dist x y = ⨆ p : Nat.Primes, (p.1 : ℝ)⁻¹ * ‖x.coord p - y.coord p‖ := rfl
/-- Ultrametric inequality $d(x, z) \le \max(d(x, y), d(y, z))$ on `AdelicIntSpace`. -/
theorem adelicIntSpace_dist_triangle_max (x y z : AdelicIntSpace) :
    dist x z ≤ max (dist x y) (dist y z) := by
  rw [adelicIntSpace_dist_eq]; refine ciSup_le fun p ↦ ?_
  have hsub : x.coord p - z.coord p = (x.coord p - y.coord p) + (y.coord p - z.coord p) := by ring
  have hultra : ‖x.coord p - z.coord p‖ ≤ max ‖x.coord p - y.coord p‖ ‖y.coord p - z.coord p‖ :=
    hsub ▸ IsUltrametricDist.norm_add_le_max _ _
  have hp_nn : 0 ≤ (p.1 : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg p.1)
  refine (mul_le_mul_of_nonneg_left hultra hp_nn).trans ?_
  rw [mul_max_of_nonneg _ _ hp_nn]
  exact max_le_max (le_ciSup (bddAbove_adelicInt_term x y) p)
    (le_ciSup (bddAbove_adelicInt_term y z) p)
/-- Metric space structure on `AdelicIntSpace`. -/
noncomputable instance instMetricSpaceAdelicIntSpace : MetricSpace AdelicIntSpace where
  dist_self x := by simp [adelicIntSpace_dist_eq]
  dist_comm x y := by simp only [adelicIntSpace_dist_eq, norm_sub_rev]
  dist_triangle x y z := by
    have hnn (a b : AdelicIntSpace) : 0 ≤ dist a b := le_ciSup_of_le (bddAbove_adelicInt_term a b)
      ⟨2, Nat.prime_two⟩ (adelicInt_term_nonneg a b ⟨2, Nat.prime_two⟩)
    exact (adelicIntSpace_dist_triangle_max x y z).trans (max_le_add_of_nonneg (hnn x y) (hnn y z))
  eq_of_dist_eq_zero {x y} h0 := by
    ext p; have hzero := le_antisymm (h0 ▸ le_ciSup (bddAbove_adelicInt_term x y) p)
      (adelicInt_term_nonneg x y p)
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr p.2.ne_zero))))
/-- `AdelicIntSpace` is an ultrametric space. -/
instance instIsUltrametricDistAdelicIntSpace : IsUltrametricDist AdelicIntSpace :=
  ⟨adelicIntSpace_dist_triangle_max⟩
/-- Homeomorphism between `AdelicIntSpace` and $\prod_{p} \mathbb{Z}_p$. -/
noncomputable def adelicIntSpaceHomeomorphPi : AdelicIntSpace ≃ₜ (∀ p : Nat.Primes, ℤ_[p.1]) where
  toFun := AdelicIntSpace.coord
  invFun c := ⟨c⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun p ↦ Metric.continuous_iff.mpr fun x ε hε ↦ by
    have hp_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr p.2.pos
    refine ⟨ε / p.1, div_pos hε hp_pos, fun y hy ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖y.coord p - x.coord p‖
        = (p.1 : ℝ) * ((p.1 : ℝ)⁻¹ * ‖y.coord p - x.coord p‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul]
      _ ≤ (p.1 : ℝ) * dist y x :=
          mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_adelicInt_term y x) p) hp_pos.le
      _ < ε := (mul_lt_mul_of_pos_left hy hp_pos).trans_eq (mul_div_cancel₀ ε hp_pos.ne')
  continuous_invFun := continuous_iff_continuousAt.mpr fun c ↦
    Metric.tendsto_nhds.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
      have hN_pos : (0 : ℝ) < N := lt_trans (div_pos two_pos hε) hN
      let S : Set Nat.Primes := {p : Nat.Primes | (p : ℕ) ≤ N}
      have hS_fin : S.Finite := (Set.finite_le_nat N).preimage Nat.Primes.coe_nat_injective.injOn
      filter_upwards [set_pi_mem_nhds hS_fin fun p _ ↦
        Metric.ball_mem_nhds (c p) (half_pos hε)] with c' hc'
      have hle : dist (⟨c'⟩ : AdelicIntSpace) ⟨c⟩ ≤ ε / 2 := by
        rw [adelicIntSpace_dist_eq]; refine ciSup_le fun p ↦ ?_
        by_cases hpS : p ∈ S
        · have hlt : ‖c' p - c p‖ < ε / 2 := by simpa [dist_eq_norm] using hc' p hpS
          have hp1 : (p.1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast p.2.one_lt.le)
          exact (mul_le_mul hp1 hlt.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        · have hgt : (N : ℝ) < p.1 := by exact_mod_cast not_le.mp hpS
          have h2 : (N : ℝ)⁻¹ < ε / 2 := by rwa [inv_lt_comm₀ hN_pos (half_pos hε), inv_div]
          have hp_inv : (p.1 : ℝ)⁻¹ ≤ ε / 2 := ((inv_strictAnti₀ hN_pos hgt).trans h2).le
          exact (mul_le_mul hp_inv (PadicInt.norm_le_one _) (norm_nonneg _)
            (by positivity)).trans_eq (mul_one _)
      linarith
/-- Coordinate evaluation of `adelicIntSpaceHomeomorphPi`. -/
@[simp, grind =] theorem adelicIntSpaceHomeomorphPi_apply (x : AdelicIntSpace) (p : Nat.Primes) :
    adelicIntSpaceHomeomorphPi x p = x.coord p := rfl
/-- Inverse coordinate evaluation of `adelicIntSpaceHomeomorphPi`. -/
@[simp, grind =] theorem adelicIntSpaceHomeomorphPi_symm_coord (c : ∀ p : Nat.Primes, ℤ_[p.1])
    (p : Nat.Primes) : (adelicIntSpaceHomeomorphPi.symm c).coord p = c p := rfl
/-- Compactness of `AdelicIntSpace` via Tychonoff's theorem. -/
instance instCompactSpaceAdelicIntSpace : CompactSpace AdelicIntSpace :=
  adelicIntSpaceHomeomorphPi.symm.compactSpace
/-- Completeness of the compact metric space `AdelicIntSpace`. -/
instance instCompleteSpaceAdelicIntSpace : CompleteSpace AdelicIntSpace := inferInstance
/-- Total disconnectedness of `AdelicIntSpace`, homeomorphic to the Tychonoff product
$\prod_{p} \mathbb{Z}_p$ of totally disconnected $p$-adic integer rings. -/
instance instTotallyDisconnectedSpaceAdelicIntSpace :
    TotallyDisconnectedSpace AdelicIntSpace := by
  have htd (p : Nat.Primes) : TotallyDisconnectedSpace ℤ_[p.1] :=
    totallyDisconnectedSpace_padicInt p.1
  exact adelicIntSpaceHomeomorphPi.symm.totallyDisconnectedSpace

/-- Homeomorphism identifying `AdelicIntSpace` with
`IsDedekindDomain.FiniteAdeleRing.integralAdeles ℤ ℚ`. -/
noncomputable def adelicIntSpaceHomeomorphIntegralFiniteAdeles :
    AdelicIntSpace ≃ₜ FiniteAdeleRing.integralAdeles ℤ ℚ where
  toFun x :=
    ⟨mkFiniteAdele (fun p ↦ (x.coord p : ℚ_[p.1])) (.of_forall fun p ↦ (x.coord p).2),
      mem_integralAdeles_rat_iff.mpr fun p ↦ by
        simp only [finiteAdeleCoord_mkFiniteAdele]; exact (x.coord p).2⟩
  invFun y := ⟨fun p ↦ ⟨finiteAdeleCoord y.1 p, mem_integralAdeles_rat_iff.mp y.2 p⟩⟩
  left_inv x := AdelicIntSpace.ext <| funext fun p ↦ Subtype.ext <| by simp
  right_inv y := Subtype.ext <| finiteAdele_ext_iff.mpr fun p ↦ by simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    let g : AdelicIntSpace → ∀ v : HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ :=
      fun x v ↦ ⟨(adicCompletion.padicEquiv v).symm
        (x.coord (primesEquiv v) : ℚ_[(primesEquiv v).1]), by
        obtain ⟨w, hw, hw_eq⟩ := (adicCompletion.padicEquiv_bijOn v).2.2
          (x.coord (primesEquiv v)).2
        rwa [← hw_eq, ContinuousAlgEquiv.symm_apply_apply]⟩
    have hg : Continuous g := continuous_pi fun v ↦ Continuous.subtype_mk
      ((adicCompletion.padicEquiv v).symm.continuous.comp
        (continuous_subtype_val.comp
          ((continuous_apply (primesEquiv v)).comp adelicIntSpaceHomeomorphPi.continuous))) _
    have hfun : (fun x : AdelicIntSpace ↦
        mkFiniteAdele (fun p ↦ (x.coord p : ℚ_[p.1])) (.of_forall fun p ↦ (x.coord p).2)) =
        FiniteAdeleRing.integralEmbedding (R := ℤ) (K := ℚ) ∘ g := by
      ext x v
      simp only [mkFiniteAdele_def, Function.comp_apply,
        FiniteAdeleRing.integralEmbedding_apply, g]
    rw [hfun]
    exact FiniteAdeleRing.continuous_integralEmbedding.comp hg
  continuous_invFun := adelicIntSpaceHomeomorphPi.symm.continuous.comp <|
    continuous_pi fun p ↦ Continuous.subtype_mk
      ((continuous_finiteAdeleCoord p).comp continuous_subtype_val) _
/-- `finiteAdeleCoord` of `adelicIntSpaceHomeomorphIntegralFiniteAdeles x` recovers `x.coord p`. -/
@[simp, grind =] theorem finiteAdeleCoord_adelicIntSpaceHomeomorphIntegralFiniteAdeles
    (x : AdelicIntSpace) (p : Nat.Primes) :
    finiteAdeleCoord (adelicIntSpaceHomeomorphIntegralFiniteAdeles x : FiniteAdeleRing ℤ ℚ) p =
      (x.coord p : ℚ_[p.1]) := by
  have hcoe : (adelicIntSpaceHomeomorphIntegralFiniteAdeles x : FiniteAdeleRing ℤ ℚ) =
      mkFiniteAdele (fun q ↦ (x.coord q : ℚ_[q.1])) (.of_forall fun q ↦ (x.coord q).2) := rfl
  rw [hcoe, finiteAdeleCoord_mkFiniteAdele]
/-- Inverse coordinate evaluation of `adelicIntSpaceHomeomorphIntegralFiniteAdeles`. -/
@[simp, grind =] theorem adelicIntSpaceHomeomorphIntegralFiniteAdeles_symm_coord
    (y : FiniteAdeleRing.integralAdeles ℤ ℚ) (p : Nat.Primes) :
    ((adelicIntSpaceHomeomorphIntegralFiniteAdeles.symm y).coord p : ℚ_[p.1]) =
      finiteAdeleCoord (y : FiniteAdeleRing ℤ ℚ) p := rfl
/-- Scoped compactness instance on `FiniteAdeleRing.integralAdeles ℤ ℚ` in the subspace topology. -/
scoped instance instCompactSpaceIntegralAdelesRat :
    CompactSpace (FiniteAdeleRing.integralAdeles ℤ ℚ) :=
  adelicIntSpaceHomeomorphIntegralFiniteAdeles.compactSpace

/-- Tate's basic open neighborhood $\prod_{p} p^{r_p}\mathbb{Z}_p \subseteq \mathbb{A}_0$. -/
def adelicBasicBall (r : Nat.Primes →₀ ℤ) : Set (FiniteAdeleRing ℤ ℚ) :=
  {x | ∀ p : Nat.Primes, ‖finiteAdeleCoord x p‖ ≤ (p.1 : ℝ) ^ (-(r p))}
/-- Definitional unfolding of `adelicBasicBall`. -/
theorem adelicBasicBall_def (r : Nat.Primes →₀ ℤ) :
    adelicBasicBall r = {x | ∀ p : Nat.Primes, ‖finiteAdeleCoord x p‖ ≤ (p.1 : ℝ) ^ (-(r p))} := rfl
/-- Membership characterization for `adelicBasicBall`. -/
@[simp, grind =] theorem mem_adelicBasicBall_iff {r : Nat.Primes →₀ ℤ} {x : FiniteAdeleRing ℤ ℚ} :
    x ∈ adelicBasicBall r ↔ ∀ p : Nat.Primes, ‖finiteAdeleCoord x p‖ ≤ (p.1 : ℝ) ^ (-(r p)) :=
  Iff.rfl
/-- At `r = 0`, `adelicBasicBall 0` coincides with `FiniteAdeleRing.integralAdeles ℤ ℚ`. -/
@[simp] theorem adelicBasicBall_zero :
    adelicBasicBall 0 = (FiniteAdeleRing.integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)) := by
  ext x
  simp only [adelicBasicBall_def, Set.mem_ofPred_eq, Finsupp.coe_zero, Pi.zero_apply, neg_zero,
    zpow_zero, SetLike.mem_coe, mem_integralAdeles_rat_iff]
/-- Zero belongs to every basic adèlic neighborhood $\prod_{p} p^{r_p}\mathbb{Z}_p$. -/
theorem zero_mem_adelicBasicBall (r : Nat.Primes →₀ ℤ) :
    (0 : FiniteAdeleRing ℤ ℚ) ∈ adelicBasicBall r := fun p ↦ by
  rw [finiteAdeleCoord_zero, norm_zero]; exact zpow_nonneg (Nat.cast_nonneg p.1) _
private noncomputable def adelicScaleAdele (r : Nat.Primes →₀ ℤ) : FiniteAdeleRing ℤ ℚ :=
  mkFiniteAdele (fun p ↦ (p.1 : ℚ_[p.1]) ^ (r p)) <|
    Filter.eventually_cofinite.mpr <| r.support.finite_toSet.subset fun p hp ↦ by
      simp only [Set.mem_ofPred_eq, not_le] at hp; by_contra hp0
      rw [Finsupp.notMem_support_iff.mp hp0, zpow_zero, norm_one] at hp; exact hp.false
private lemma mul_adelicScaleAdele_neg (r : Nat.Primes →₀ ℤ) :
    adelicScaleAdele r * adelicScaleAdele (-r) = 1 := finiteAdele_ext_iff.mpr fun p ↦ by
  simp only [adelicScaleAdele, finiteAdeleCoord_mul, finiteAdeleCoord_one,
    finiteAdeleCoord_mkFiniteAdele, Finsupp.coe_neg, Pi.neg_apply, zpow_neg]
  exact mul_inv_cancel₀ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))
private lemma adelicBasicBall_eq_preimage_integralAdeles (r : Nat.Primes →₀ ℤ) :
    adelicBasicBall r = (fun x ↦ adelicScaleAdele (-r) * x) ⁻¹'
      (FiniteAdeleRing.integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)) := by
  ext x; simp only [mem_adelicBasicBall_iff, Set.mem_preimage, SetLike.mem_coe,
    mem_integralAdeles_rat_iff]
  refine forall_congr' fun p ↦ ?_
  have hp_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr p.2.pos
  have hnorm_scale : ‖finiteAdeleCoord (adelicScaleAdele (-r)) p‖ = (p.1 : ℝ) ^ (r p) := by
    simp only [adelicScaleAdele, finiteAdeleCoord_mkFiniteAdele, Finsupp.coe_neg, Pi.neg_apply,
      zpow_neg, norm_inv, norm_zpow, Padic.norm_p, inv_zpow, inv_inv]
  rw [finiteAdeleCoord_mul, norm_mul, hnorm_scale, ← le_div_iff₀' (zpow_pos hp_pos (r p)),
    one_div, ← zpow_neg]
/-- Openness of every basic adèlic neighborhood $\prod_{p} p^{r_p}\mathbb{Z}_p$. -/
theorem isOpen_adelicBasicBall (r : Nat.Primes →₀ ℤ) : IsOpen (adelicBasicBall r) :=
  adelicBasicBall_eq_preimage_integralAdeles r ▸
    (FiniteAdeleRing.isOpen_integralAdeles ℤ ℚ).preimage (continuous_const.mul continuous_id)
/-- Compactness of every basic adèlic neighborhood $\prod_{p} p^{r_p}\mathbb{Z}_p$. -/
theorem isCompact_adelicBasicBall (r : Nat.Primes →₀ ℤ) : IsCompact (adelicBasicBall r) := by
  have himg : adelicBasicBall r = (fun y ↦ adelicScaleAdele r * y) ''
      (FiniteAdeleRing.integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)) := by
    rw [adelicBasicBall_eq_preimage_integralAdeles]; ext x
    simp only [Set.mem_preimage, Set.mem_image]
    refine ⟨fun hx ↦ ⟨adelicScaleAdele (-r) * x, hx, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · rw [← mul_assoc, mul_adelicScaleAdele_neg, one_mul]
    · have hmul : adelicScaleAdele (-r) * adelicScaleAdele r = 1 := by
        simpa using mul_adelicScaleAdele_neg (-r)
      rwa [← hyx, ← mul_assoc, hmul, one_mul]
  have : ∀ v : HeightOneSpectrum ℤ, CompactSpace (v.adicCompletionIntegers ℚ) := fun v ↦ by
    let f : ℤ_[(primesEquiv v).1] → v.adicCompletionIntegers ℚ := fun z ↦
      ⟨(adicCompletion.padicEquiv v).symm (z : ℚ_[(primesEquiv v).1]), by
        obtain ⟨w, hw, hw_eq⟩ := (adicCompletion.padicEquiv_bijOn v).2.2 z.2
        rwa [← hw_eq, ContinuousAlgEquiv.symm_apply_apply]⟩
    have hf_cont : Continuous f := Continuous.subtype_mk
      ((adicCompletion.padicEquiv v).symm.continuous.comp continuous_subtype_val) _
    have hf_surj : Function.Surjective f := fun y ↦
      ⟨⟨adicCompletion.padicEquiv v y.1, (adicCompletion.padicEquiv_bijOn v).1 y.2⟩,
        Subtype.ext ((adicCompletion.padicEquiv v).symm_apply_apply y.1)⟩
    exact hf_surj.compactSpace hf_cont
  rw [himg]
  exact (FiniteAdeleRing.isCompact_integralAdeles (R := ℤ) (K := ℚ)).image
    (continuous_const.mul continuous_id)

/-- Witness that the multiplicative product norm on `FiniteAdeleRing ℤ ℚ` is neither faithful nor
subadditive on `FiniteAdeleRing.integralAdeles ℤ ℚ`. -/
theorem exists_integralFiniteAdeles_ne_zero_norm_eq_zero_and_not_subadditive :
    ∃ x y : FiniteAdeleRing.integralAdeles ℤ ℚ, x ≠ 0 ∧ ‖(x : FiniteAdeleRing ℤ ℚ)‖ = 0 ∧
      ‖(y : FiniteAdeleRing ℤ ℚ)‖ = 0 ∧
      ‖((x + y : FiniteAdeleRing.integralAdeles ℤ ℚ) : FiniteAdeleRing ℤ ℚ)‖ = 1 ∧
      ‖(x : FiniteAdeleRing ℤ ℚ)‖ + ‖(y : FiniteAdeleRing ℤ ℚ)‖ <
        ‖((x + y : FiniteAdeleRing.integralAdeles ℤ ℚ) : FiniteAdeleRing ℤ ℚ)‖ := by
  classical
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩; let p₃ : Nat.Primes := ⟨3, Nat.prime_three⟩
  let x₀ := mkFiniteAdele (fun p ↦ if p = p₂ then 1 else 0)
    (.of_forall fun _ ↦ by split_ifs <;> simp)
  let y₀ := mkFiniteAdele (fun p ↦ if p = p₂ then 0 else 1)
    (.of_forall fun _ ↦ by split_ifs <;> simp)
  have hx_mem : x₀ ∈ FiniteAdeleRing.integralAdeles ℤ ℚ :=
    mem_integralAdeles_rat_iff.mpr fun p ↦ by
      simp only [x₀, finiteAdeleCoord_mkFiniteAdele]; split_ifs <;> simp
  have hy_mem : y₀ ∈ FiniteAdeleRing.integralAdeles ℤ ℚ :=
    mem_integralAdeles_rat_iff.mpr fun p ↦ by
      simp only [y₀, finiteAdeleCoord_mkFiniteAdele]; split_ifs <;> simp
  have hx_ne : (⟨x₀, hx_mem⟩ : FiniteAdeleRing.integralAdeles ℤ ℚ) ≠ 0 := fun h ↦ by
    have hc := congrArg
      (fun z : FiniteAdeleRing.integralAdeles ℤ ℚ ↦ finiteAdeleCoord z.1 p₂) h
    simp [x₀] at hc
  have hx_nunit : ¬ IsUnit x₀ := by
    rintro ⟨u, hu⟩; have hc := congrArg (fun z ↦ finiteAdeleCoord z p₃) u.val_inv
    have h23 : p₃ ≠ p₂ := fun h ↦ by
      have := congrArg (fun q : Nat.Primes ↦ (q : ℕ)) h; norm_num [p₂, p₃] at this
    simp [hu, x₀, h23] at hc
  have hy_nunit : ¬ IsUnit y₀ := by
    rintro ⟨u, hu⟩; have hc := congrArg (fun z ↦ finiteAdeleCoord z p₂) u.val_inv
    simp [hu, y₀] at hc
  have hx_norm : ‖x₀‖ = 0 := NumberField.FiniteAdeleRing.norm_eq_zero_of_not_isUnit hx_nunit
  have hy_norm : ‖y₀‖ = 0 := NumberField.FiniteAdeleRing.norm_eq_zero_of_not_isUnit hy_nunit
  have hsum : x₀ + y₀ = 1 := finiteAdele_ext_iff.mpr fun p ↦ by
    simp only [finiteAdeleCoord_add, finiteAdeleCoord_one, x₀, y₀, finiteAdeleCoord_mkFiniteAdele]
    split_ifs <;> simp
  have hone_norm : ‖(1 : FiniteAdeleRing ℤ ℚ)‖ = 1 :=
    (NumberField.FiniteAdeleRing.norm_eq_finprod_of_isUnit isUnit_one).trans
      (finprod_eq_one_of_forall_eq_one fun _ ↦ norm_one)
  refine ⟨⟨x₀, hx_mem⟩, ⟨y₀, hy_mem⟩, hx_ne, hx_norm, hy_norm,
    by simpa [hsum] using hone_norm, by simp [hsum, hone_norm, hx_norm, hy_norm]⟩

end AdelesRat

section PrimeCofiniteLimits
open Filter Topology

/-- If an infinite product $\prod_i f(i)$ in $\mathbb{C}$ converges unconditionally to a nonzero
limit $z \neq 0$, then $f(i) \to 1$ along `Filter.cofinite`. -/
theorem tendsto_cofinite_one_of_hasProd_ne_zero {ι : Type*} {f : ι → ℂ} {z : ℂ} (hz : z ≠ 0)
    (h : HasProd f z) : Filter.Tendsto f Filter.cofinite (nhds 1) := by
  classical
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let δ : ℝ := min (‖z‖ / 2) (ε * ‖z‖ / 4)
  have hδ : 0 < δ := lt_min (half_pos hz_pos) (by positivity)
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp h δ hδ)
  refine Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun i hi ↦ ?_)
  by_contra hiS
  let A : ℂ := ∏ j ∈ S, f j
  have hAS : ‖A - z‖ < δ := by simpa only [dist_eq_norm] using hS S le_rfl
  have hAi : ‖f i * A - z‖ < δ := by
    simpa only [Finset.prod_insert hiS, dist_eq_norm] using
      hS (insert i S) (Finset.subset_insert i S)
  have hδ_le_z : δ ≤ ‖z‖ / 2 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε * ‖z‖ / 4 := min_le_right _ _
  have hA_gt : ‖z‖ / 2 < ‖A‖ := by
    have htri : ‖z‖ - ‖A‖ ≤ ‖A - z‖ := (norm_sub_norm_le z A).trans_eq (norm_sub_rev z A)
    linarith
  have hA_pos : 0 < ‖A‖ := lt_trans (half_pos hz_pos) hA_gt
  have hA_ne : A ≠ 0 := norm_ne_zero_iff.mp hA_pos.ne'
  have hident : f i - 1 = ((f i * A - z) - (A - z)) / A := by field_simp [hA_ne]; ring
  have hnum_lt : ‖(f i * A - z) - (A - z)‖ < 2 * δ := (norm_sub_le _ _).trans_lt (by linarith)
  have hdiv_lt : dist (f i) 1 < ε := by
    rw [dist_eq_norm, hident, norm_div]
    calc ‖(f i * A - z) - (A - z)‖ / ‖A‖
        < (2 * δ) / ‖A‖ := div_lt_div_of_pos_right hnum_lt hA_pos
      _ ≤ (2 * δ) / (‖z‖ / 2) :=
          div_le_div_of_nonneg_left (by positivity) (half_pos hz_pos) hA_gt.le
      _ = 4 * δ / ‖z‖ := by field_simp [hz_pos.ne']; ring
      _ ≤ 4 * (ε * ‖z‖ / 4) / ‖z‖ := by gcongr
      _ = ε := by field_simp [hz_pos.ne']
  exact hi hdiv_lt

private lemma tendsto_log_div_log_mul_pos {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ Real.log x / Real.log (c * x)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun x : ℝ ↦ Real.log c * (Real.log x)⁻¹ + 1)
      atTop (𝓝 (Real.log c * 0 + 1)) :=
    ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (Real.log c)).add
      tendsto_const_nhds
  rw [mul_zero, zero_add] at hinv
  have hinv2 := hinv.inv₀ one_ne_zero; rw [inv_one] at hinv2; refine hinv2.congr' ?_
  filter_upwards [eventually_ge_atTop (max 2 (2 / c))] with x hx
  have hx2 : (2 : ℝ) ≤ x := le_of_max_le_left hx
  rw [Real.log_mul hc.ne' (by linarith : (0 : ℝ) < x).ne']
  field_simp [(Real.log_pos (by linarith : (1 : ℝ) < x)).ne']

/-- For $\delta > 0$, every interval $(x, (1 + \delta)x]$ for $x \ge X_0 \ge 2$ contains a prime. -/
theorem exists_prime_Ioc_mul_of_pos {δ : ℝ} (hδ : 0 < δ) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧
      ∀ x : ℝ, X₀ ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ (1 + δ) * x := by
  let c : ℝ := 1 + δ; have hc_pos : 0 < c := by dsimp [c]; linarith
  have hPNT := Nat.tendsto_primeCounting_floor_div_div_log
  have hPNTc :
      Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / ((c * x) / Real.log (c * x)))
        atTop (𝓝 1) := hPNT.comp (tendsto_id.const_mul_atTop hc_pos)
  have hc_term : Tendsto (fun x : ℝ ↦ (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (x / Real.log x))
      atTop (𝓝 c) := by
    have hprod := (hPNTc.mul (tendsto_log_div_log_mul_pos hc_pos)).const_mul c
    simp only [mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hlogx : Real.log x ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlogcx : Real.log (c * x) ≠ 0 := (Real.log_pos (by dsimp [c]; nlinarith)).ne'
    field_simp [show x ≠ 0 by linarith, hc_pos.ne', hlogx, hlogcx]
  have hdiff : Tendsto (fun x : ℝ ↦ ((Nat.primeCounting ⌊c * x⌋₊ : ℝ) -
      (Nat.primeCounting ⌊x⌋₊ : ℝ)) / (x / Real.log x)) atTop (𝓝 δ) := by
    have hsub := hc_term.sub hPNT; rw [show c - 1 = δ by dsimp [c]; ring] at hsub
    exact hsub.congr fun x ↦ (sub_div _ _ _).symm
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
    ((eventually_ge_atTop (2 : ℝ)).and (hdiff.eventually (Ioi_mem_nhds hδ)))
  refine ⟨max 2 M, le_max_left 2 M, fun x hx ↦ ?_⟩
  obtain ⟨hx2, hpos_div⟩ := hM x ((le_max_right 2 M).trans hx)
  have hx_div_pos : 0 < x / Real.log x := div_pos (by linarith) (Real.log_pos (by linarith))
  have hsub_pos : 0 < (Nat.primeCounting ⌊c * x⌋₊ : ℝ) - (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
    by_contra! hle
    exact (lt_of_lt_of_le hpos_div (div_nonpos_of_nonpos_of_nonneg hle hx_div_pos.le)).false
  have hcx_eq : c * x = x + δ * x := by dsimp [c]; ring
  have hcard_pos : 0 < (((Finset.Ioc ⌊x⌋₊ ⌊x + δ * x⌋₊).filter Nat.Prime).card : ℝ) := by
    rw [Nat.cast_card_primes_Ioc_floor_eq_primeCounting_sub x (by positivity : 0 ≤ δ * x), ← hcx_eq]
    exact hsub_pos
  obtain ⟨p, hp⟩ := Finset.card_pos.mp ((Nat.cast_pos (α := ℝ)).mp hcard_pos)
  rw [Nat.mem_primes_Ioc_floor_iff (by linarith) (by positivity), ← hcx_eq] at hp; exact ⟨p, hp⟩

private lemma tendsto_coe_primes_atTop :
    Tendsto (fun p : Nat.Primes ↦ (p.1 : ℝ)) Filter.cofinite atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_cofinite.mpr <|
    ((Set.finite_le_nat ⌊max b 0⌋₊).preimage Subtype.coe_injective.injOn).subset fun p hp ↦ by
      simp only [not_le] at hp; exact Nat.le_floor (hp.le.trans (le_max_left b 0))

/-- For $w \in \mathbb{C}$, $p^w \to 1$ along `Filter.cofinite` on `Nat.Primes` if and only if
$w = 0$. -/
theorem tendsto_prime_cpow_one_iff {w : ℂ} :
    Tendsto (fun p : Nat.Primes ↦ (p.1 : ℂ) ^ w) Filter.cofinite (𝓝 1) ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun hw ↦ hw ▸ by simpa only [Complex.cpow_zero] using tendsto_const_nhds⟩
  have hinf : Infinite Nat.Primes := Nat.Primes.infinite
  have hnorm : Tendsto (fun p : Nat.Primes ↦ (p.1 : ℝ) ^ w.re) Filter.cofinite (𝓝 1) := by
    have hn := h.norm; rw [norm_one] at hn; exact hn.congr fun p ↦ by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.2.pos)]
  have hre : w.re = 0 := by
    rcases lt_trichotomy w.re 0 with hlt | heq | hgt
    · have hneg := tendsto_rpow_neg_atTop (neg_pos.mpr hlt); rw [neg_neg] at hneg
      linarith [tendsto_nhds_unique hnorm (hneg.comp tendsto_coe_primes_atTop)]
    · exact heq
    · exact (not_tendsto_nhds_of_tendsto_atTop
        ((tendsto_rpow_atTop hgt).comp tendsto_coe_primes_atTop) 1 hnorm).elim
  have him : w.im = 0 := by
    by_contra him_ne; let τ : ℝ := |w.im|; have hτ_pos : 0 < τ := abs_pos.mpr him_ne
    have hcos_tendsto : Tendsto (fun p : Nat.Primes ↦ Real.cos (τ * Real.log (p.1 : ℝ)))
        Filter.cofinite (𝓝 1) := by
      have hre_t := (Complex.continuous_re.tendsto 1).comp h; rw [Complex.one_re] at hre_t
      refine hre_t.congr fun p ↦ ?_
      have hp_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr p.2.pos
      have hw_eq : w = (w.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hre]
      have hcpow : (p.1 : ℂ) ^ ((w.im : ℂ) * Complex.I) =
          Complex.exp (((w.im * Real.log (p.1 : ℝ) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.ofReal_natCast, Complex.cpow_def_of_ne_zero
          (Complex.ofReal_ne_zero.mpr hp_pos.ne'), ← Complex.ofReal_log hp_pos.le]
        congr 1; rw [Complex.ofReal_mul]; ring
      rw [Function.comp_apply, hw_eq, hcpow, Complex.exp_ofReal_mul_I_re]
      rcases le_or_gt 0 w.im with hnonneg | hneg
      · simp [τ, abs_of_nonneg hnonneg]
      · simp [τ, abs_of_neg hneg, neg_mul, Real.cos_neg]
    have hfin_bad : {p : Nat.Primes | Real.cos (τ * Real.log (p.1 : ℝ)) ≤ 0}.Finite :=
      (Filter.eventually_cofinite.mp (hcos_tendsto.eventually (Ioi_mem_nhds zero_lt_one))).subset
        fun _ hp ↦ not_lt.mpr hp
    classical
    let B : ℕ := hfin_bad.toFinset.sup Subtype.val; let δ : ℝ := Real.exp (Real.pi / τ) - 1
    obtain ⟨X₀, hX₀, hprime⟩ := exists_prime_Ioc_mul_of_pos
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos Real.pi_pos hτ_pos)))
    let target : ℝ := max X₀ (B : ℝ)
    obtain ⟨k, hk⟩ := exists_nat_gt ((τ * Real.log target) / (2 * Real.pi))
    let xk : ℝ := Real.exp ((2 * Real.pi * (k : ℝ) + Real.pi / 2) / τ)
    have htarget_pos : 0 < target := lt_of_lt_of_le (by norm_num) (hX₀.trans (le_max_left _ _))
    have hxk_ge : target ≤ xk := by
      have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk
      exact (Real.log_le_iff_le_exp htarget_pos).mp
        ((lt_div_iff₀ hτ_pos).mpr (by linarith [Real.pi_pos])).le
    obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := hprime xk ((le_max_left X₀ B).trans hxk_ge)
    have hp_pos : (0 : ℝ) < p := lt_trans (lt_of_lt_of_le htarget_pos hxk_ge) hp_gt
    have hp_not_bad : 0 < Real.cos (τ * Real.log (p : ℝ)) := by
      by_contra! hbad
      have hmem : (⟨p, hp_prime⟩ : Nat.Primes) ∈ hfin_bad.toFinset :=
        hfin_bad.mem_toFinset.mpr hbad
      exact not_le_of_gt (lt_of_le_of_lt ((le_max_right X₀ B).trans hxk_ge) hp_gt)
        (Nat.cast_le.mpr (Finset.le_sup (f := Subtype.val) hmem))
    have hlog_lo : (2 * Real.pi * (k : ℝ) + Real.pi / 2) / τ < Real.log (p : ℝ) := by
      have hlt := Real.log_lt_log (Real.exp_pos _) hp_gt; rwa [Real.log_exp] at hlt
    have hlog_hi : Real.log (p : ℝ) ≤ (2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) / τ := by
      have h1δ : (1 + δ) * xk = Real.exp ((2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2) / τ) := by
        rw [show 1 + δ = Real.exp (Real.pi / τ) by dsimp [δ]; ring, ← Real.exp_add]; congr 1; ring
      rw [h1δ] at hp_le; have hle := Real.log_le_log hp_pos hp_le; rwa [Real.log_exp] at hle
    let θ : ℝ := τ * Real.log (p : ℝ) - (k : ℝ) * (2 * Real.pi)
    have hθ_lo : Real.pi / 2 ≤ θ := by have := (div_lt_iff₀ hτ_pos).mp hlog_lo; dsimp [θ]; linarith
    have hθ_hi : θ ≤ Real.pi + Real.pi / 2 := by
      have := (le_div_iff₀ hτ_pos).mp hlog_hi; dsimp [θ]; linarith
    have hcos_le : Real.cos (τ * Real.log (p : ℝ)) ≤ 0 := by
      rw [show τ * Real.log (p : ℝ) = θ + (k : ℝ) * (2 * Real.pi) by dsimp [θ]; ring,
        Real.cos_add_nat_mul_two_pi]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ_lo hθ_hi
    linarith
  exact Complex.ext hre him

end PrimeCofiniteLimits

end Papers.arxiv_2012_11535
