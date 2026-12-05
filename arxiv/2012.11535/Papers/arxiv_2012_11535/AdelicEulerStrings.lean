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
public import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
public import Papers.arxiv_2012_11535.AdelicPreliminaries
public import Papers.arxiv_2012_11535.PadicEulerString
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Restricted Adèlic Euler String, Harmonic String Measure, and $\zeta(s)^2$

Section 5 (lines 834--856) and Subsection 5.1 ("Adèlic Euler--Riemann string
$\mathcal{E}_{\mathbb{A}}$", lines 858--881) of Michel L. Lapidus, Hùng Lũ', and Machiel van
Frankenhuijsen (`arXiv:2012.11535v1`), constructing the restricted adèlic Euler string
$\mathcal{E}_{\mathbb{A}_0} \subseteq \mathbb{A}_0$ and its disjoint partition into compact-open
component balls indexed by $\mathbb{N}_+$, establishing the Euler product and Dirichlet series
identifications with the Riemann zeta function $\zeta(s)$ and its global complex dimension at
$s = 1$, and formalizing the harmonic string measure $h = \sum_{n \ge 1} \delta_{\{n\}}$, the
adèlic Euler--Riemann string $\mathcal{E}_{\mathbb{A}} \subseteq \mathbb{A}_{\mathbb{Q}}$, and its
meromorphic zeta function $\zeta(s)^2$.

## Main declarations

* `adelicEulerString`, `adelicEulerComponent`, `adelicEulerComponent_one`,
  `isOpen_adelicEulerComponent`, `isCompact_adelicEulerComponent`,
  `pairwise_disjoint_adelicEulerComponent`, `adelicEulerString_eq_iUnion_adelicEulerComponent`,
  `hasProd_ballVolume_eulerString_factorization`, `tprod_ballVolume_eulerString_factorization`:
  restricted adèlic Euler string $\mathcal{E}_{\mathbb{A}_0} \subseteq \mathbb{A}_0$ and its
  disjoint decomposition into compact-open adèlic balls of global volume $N^{-1}$.
* `hasProd_eulerZeta_riemannZeta`, `tprod_eulerZeta_eq_riemannZeta`,
  `tprod_eulerZeta_eq_tsum_one_div_nat_add_one_cpow`,
  `tsum_adelicEulerComponent_scale_cpow_eq_riemannZeta`,
  `tsum_tprod_ballVolume_eulerString_cpow_eq_riemannZeta`, `meromorphicAt_riemannZeta`,
  `residue_riemannZeta_one`, `meromorphicOrderAt_riemannZeta_one`,
  `complexDimensions_riemannZeta`: Euler product, Dirichlet series, meromorphic continuation, and
  unique simple pole of $\zeta(s)$ at $s = 1$.
* `harmonicStringMeasure`, `integrable_cpow_neg_harmonicStringMeasure`,
  `integral_harmonicStringMeasure_cpow_neg`, `adelicEulerRiemannString`, `adelicEulerRiemannZeta`,
  `adelicEulerRiemannZeta_eq_sq`, `integral_harmonicStringMeasure_mul_tprod_eulerZeta`,
  `meromorphicAt_adelicEulerRiemannZeta`, `meromorphicOrderAt_adelicEulerRiemannZeta_one`,
  `complexDimensions_adelicEulerRiemannZeta`: harmonic string measure, adèlic Euler--Riemann
  string $\mathcal{E}_{\mathbb{A}}$, and $\zeta_{\mathcal{E}_{\mathbb{A}}}(s) = \zeta(s)^2$.

## Source correspondence

* `arXiv:2012.11535v1`, Section 5 (lines 834--856): `adelicEulerString`, `adelicEulerComponent`,
  `adelicEulerComponent_one`, `isOpen_adelicEulerComponent`, `isCompact_adelicEulerComponent`,
  `pairwise_disjoint_adelicEulerComponent`, `adelicEulerString_eq_iUnion_adelicEulerComponent`,
  `hasProd_ballVolume_eulerString_factorization`, `tprod_ballVolume_eulerString_factorization`,
  `hasProd_eulerZeta_riemannZeta`, `tprod_eulerZeta_eq_riemannZeta`,
  `tprod_eulerZeta_eq_tsum_one_div_nat_add_one_cpow`,
  `tsum_adelicEulerComponent_scale_cpow_eq_riemannZeta`,
  `tsum_tprod_ballVolume_eulerString_cpow_eq_riemannZeta`, `meromorphicAt_riemannZeta`,
  `residue_riemannZeta_one`, `meromorphicOrderAt_riemannZeta_one`,
  `complexDimensions_riemannZeta`.
* `arXiv:2012.11535v1`, Section 5.1 (lines 858--881): `harmonicStringMeasure`,
  `integrable_cpow_neg_harmonicStringMeasure`, `integral_harmonicStringMeasure_cpow_neg`,
  `adelicEulerRiemannString`, `adelicEulerRiemannZeta`, `adelicEulerRiemannZeta_eq_sq`,
  `integral_harmonicStringMeasure_mul_tprod_eulerZeta`, `meromorphicAt_adelicEulerRiemannZeta`,
  `meromorphicOrderAt_adelicEulerRiemannZeta_one`, `complexDimensions_adelicEulerRiemannZeta`.

## Formalization Notes

* In `arXiv:2012.11535v1`, Section 5 (lines 834--839), because the unrestricted Cartesian product
  $\prod_{p \in \mathcal{P}} \mathcal{E}_p$ is not contained in $\mathbb{A}_0$
  (`exists_pi_eulerString_not_cofinite_integral`), intersecting the product condition with
  $\mathbb{A}_0$ defines `adelicEulerString`, which decomposes as the disjoint union over
  $N \in \mathbb{N}_+$ of compact-open adèlic balls `adelicEulerComponent N` of global scale
  $N^{-1}$.
-/

@[expose] public section

open Filter IsDedekindDomain MeasureTheory Metric NumberField Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_11535

/-! ### Restricted Adèlic Euler String $\mathcal{E}_{\mathbb{A}_0}$ and the Riemann Zeta Function -/

/-- The restricted adèlic Euler string
$\mathcal{E}_{\mathbb{A}_0} = \{x \in \mathbb{A}_0 \mid \forall p,\; x_p \in \mathcal{E}_p\}$
in the finite adèle ring over $\mathbb{Q}$. -/
def adelicEulerString : Set (FiniteAdeleRing ℤ ℚ) :=
  {x | ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (eulerString p.1).support}
/-- Definitional unfolding of `adelicEulerString`. -/
theorem adelicEulerString_def :
    adelicEulerString =
      {x | ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (eulerString p.1).support} := rfl
/-- Membership characterization for `adelicEulerString`. -/
@[simp, grind =] theorem mem_adelicEulerString_iff {x : FiniteAdeleRing ℤ ℚ} :
    x ∈ adelicEulerString ↔
      ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (eulerString p.1).support := Iff.rfl

/-- The $N$-th compact-open adèlic component ball
$\prod_{p} B_{\mathcal{E}_p}(\mathrm{ord}_p(N)) \subseteq \mathbb{A}_0$ ($N \in \mathbb{N}_+$)
of the restricted adèlic Euler string. -/
def adelicEulerComponent (N : ℕ+) : Set (FiniteAdeleRing ℤ ℚ) :=
  {x | ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (eulerString p.1).ball (N.1.factorization p.1)}
/-- Definitional unfolding of `adelicEulerComponent`. -/
theorem adelicEulerComponent_def (N : ℕ+) :
    adelicEulerComponent N =
      {x | ∀ p : Nat.Primes,
        finiteAdeleCoord x p ∈ (eulerString p.1).ball (N.1.factorization p.1)} := rfl
/-- Membership characterization for `adelicEulerComponent N`. -/
@[simp, grind =] theorem mem_adelicEulerComponent_iff {N : ℕ+} {x : FiniteAdeleRing ℤ ℚ} :
    x ∈ adelicEulerComponent N ↔
      ∀ p : Nat.Primes,
        finiteAdeleCoord x p ∈ (eulerString p.1).ball (N.1.factorization p.1) := Iff.rfl

/-- At $N = 1$, `adelicEulerComponent 1` coincides with $\prod_p \mathbb{Z}_p$
(`IsDedekindDomain.FiniteAdeleRing.integralAdeles ℤ ℚ`). -/
@[simp] theorem adelicEulerComponent_one :
    adelicEulerComponent 1 =
      (FiniteAdeleRing.integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)) := by
  ext x
  simp only [mem_adelicEulerComponent_iff, SetLike.mem_coe, mem_integralAdeles_rat_iff]
  refine forall_congr' fun p ↦ ?_
  have h0 : (1 : ℕ+).1.factorization p.1 = 0 := by change (1 : ℕ).factorization p.1 = 0; simp
  have hball : (eulerString p.1).ball ((1 : ℕ+).1.factorization p.1) = Metric.closedBall 0 1 :=
    (congrArg (eulerString p.1).ball h0).trans (eulerString_ball_zero p.1)
  rw [hball, Metric.mem_closedBall, dist_zero_right]

private noncomputable def adelicEulerCenter (N : ℕ+) : FiniteAdeleRing ℤ ℚ :=
  mkFiniteAdele (fun p ↦ (eulerString p.1).center (N.1.factorization p.1)) <|
    Filter.eventually_cofinite.mpr <|
      (N.1.factorization.support.finite_toSet.preimage
        Nat.Primes.coe_nat_injective.injOn).subset fun (p : Nat.Primes) hp ↦ by
          change ¬ ‖(eulerString p.1).center (N.1.factorization p.1)‖ ≤ 1 at hp
          change (p : ℕ) ∈ (N.1.factorization.support : Set ℕ)
          rw [Finset.mem_coe, Finsupp.mem_support_iff]
          intro hp0
          have hc0 : (eulerString p.1).center (N.1.factorization p.1) = 0 :=
            (congrArg (eulerString p.1).center hp0).trans (eulerString_center_zero p.1)
          exact hp (by rw [hc0, norm_zero]; exact zero_le_one)

private noncomputable def adelicEulerLevel (N : ℕ+) : Nat.Primes →₀ ℤ :=
  Finsupp.comapDomain (fun p : Nat.Primes ↦ (p : ℕ))
    (N.1.factorization.mapRange Nat.cast rfl) Nat.Primes.coe_nat_injective.injOn

private lemma adelicEulerLevel_apply (N : ℕ+) (p : Nat.Primes) :
    adelicEulerLevel N p = (N.1.factorization p.1 : ℤ) :=
  (Finsupp.comapDomain_apply (fun q : Nat.Primes ↦ (q : ℕ))
    (N.1.factorization.mapRange Nat.cast rfl) Nat.Primes.coe_nat_injective.injOn p).trans
    Finsupp.mapRange_apply

private lemma adelicEulerComponent_eq_preimage_adelicBasicBall (N : ℕ+) :
    adelicEulerComponent N =
      (fun x : FiniteAdeleRing ℤ ℚ ↦ x - adelicEulerCenter N) ⁻¹'
        adelicBasicBall (adelicEulerLevel N) := by
  ext x
  simp only [mem_adelicEulerComponent_iff, Set.mem_preimage, mem_adelicBasicBall_iff,
    BallFamily.mem_ball_iff, scale_eulerString, dist_eq_norm, adelicEulerLevel_apply,
    finiteAdeleCoord_sub]
  refine forall_congr' fun p ↦ ?_
  rw [adelicEulerCenter, finiteAdeleCoord_mkFiniteAdele]

/-- Every component `adelicEulerComponent N` ($N \in \mathbb{N}_+$) is open in
`FiniteAdeleRing ℤ ℚ`. -/
theorem isOpen_adelicEulerComponent (N : ℕ+) : IsOpen (adelicEulerComponent N) := by
  rw [adelicEulerComponent_eq_preimage_adelicBasicBall]
  exact (isOpen_adelicBasicBall _).preimage (continuous_sub_right _)

/-- Every component `adelicEulerComponent N` ($N \in \mathbb{N}_+$) is compact in
`FiniteAdeleRing ℤ ℚ`. -/
theorem isCompact_adelicEulerComponent (N : ℕ+) : IsCompact (adelicEulerComponent N) := by
  have himg : adelicEulerComponent N =
      (fun y : FiniteAdeleRing ℤ ℚ ↦ y + adelicEulerCenter N) ''
        adelicBasicBall (adelicEulerLevel N) := by
    rw [adelicEulerComponent_eq_preimage_adelicBasicBall]
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x - adelicEulerCenter N, hx, sub_add_cancel x _⟩,
      fun ⟨y, hy, hyx⟩ ↦ by rwa [← hyx, add_sub_cancel_right]⟩
  rw [himg]; exact (isCompact_adelicBasicBall _).image (continuous_id.add continuous_const)

/-- The adèlic component balls `adelicEulerComponent N` ($N \in \mathbb{N}_+$) are pairwise
disjoint. -/
theorem pairwise_disjoint_adelicEulerComponent :
    Pairwise (fun M N : ℕ+ ↦ Disjoint (adelicEulerComponent M) (adelicEulerComponent N)) := by
  intro M N hMN
  have hfac_ne : (M : ℕ).factorization ≠ (N : ℕ).factorization := fun hfac ↦
    hMN <| PNat.coe_injective <| by
      rw [← Nat.prod_factorization_pow_eq_self M.ne_zero,
        ← Nat.prod_factorization_pow_eq_self N.ne_zero, hfac]
  obtain ⟨p, hp_ne⟩ := not_forall.mp (fun hall ↦ hfac_ne (Finsupp.ext hall))
  have hp_prime : p.Prime := by
    by_contra hnp
    rw [Nat.factorization_eq_zero_of_not_prime (M : ℕ) hnp,
      Nat.factorization_eq_zero_of_not_prime (N : ℕ) hnp] at hp_ne
    exact hp_ne rfl
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  let q : Nat.Primes := ⟨p, hp_prime⟩
  rw [Set.disjoint_left]; intro x hxM hxN
  exact Set.disjoint_left.mp ((isFractalString_eulerString p).1 hp_ne)
    (mem_adelicEulerComponent_iff.mp hxM q) (mem_adelicEulerComponent_iff.mp hxN q)

/-- The restricted adèlic Euler string `adelicEulerString` is the union of `adelicEulerComponent N`
over all positive integers $N \in \mathbb{N}_+$. -/
theorem adelicEulerString_eq_iUnion_adelicEulerComponent :
    adelicEulerString = ⋃ N : ℕ+, adelicEulerComponent N := by
  classical
  refine Subset.antisymm (fun x hx ↦ ?_)
    (iUnion_subset fun N x hx p ↦ BallFamily.mem_support_iff.mpr
      ⟨N.1.factorization p.1, mem_adelicEulerComponent_iff.mp hx p⟩)
  have hex (p : Nat.Primes) :
      ∃ k : ℕ, finiteAdeleCoord x p ∈ (eulerString p.1).ball k :=
    BallFamily.mem_support_iff.mp (mem_adelicEulerString_iff.mp hx p)
  choose e he using hex
  have hfin_bad : {p : Nat.Primes | ¬ ‖finiteAdeleCoord x p‖ ≤ 1}.Finite :=
    Filter.eventually_cofinite.mp (eventually_cofinite_norm_finiteAdeleCoord_le_one x)
  let S : Finset Nat.Primes := hfin_bad.toFinset
  have he_zero : ∀ q : Nat.Primes, q ∉ S → e q = 0 := fun q hqS ↦ by
    have hle1 : ‖finiteAdeleCoord x q‖ ≤ 1 := by
      by_contra hnot; exact hqS (hfin_bad.mem_toFinset.mpr hnot)
    cases hq : e q with
    | zero => rfl
    | succ k =>
      have heq := norm_eq_of_mem_eulerString_ball_succ (hq ▸ he q)
      have hp1 : (1 : ℝ) < (q.1 : ℝ) := by exact_mod_cast q.2.one_lt
      linarith
  let n₀ : ℕ := ∏ p ∈ S, p.1 ^ e p
  have hn₀_pos : 0 < n₀ := Finset.prod_pos fun p _ ↦ pow_pos p.2.pos _
  let N : ℕ+ := ⟨n₀, hn₀_pos⟩
  have hfac (q : Nat.Primes) : N.1.factorization q.1 = e q := by
    dsimp [N, n₀]
    rw [Nat.factorization_prod_apply (fun p _ ↦ (pow_pos p.2.pos _).ne')]
    have hterm (p : Nat.Primes) :
        (p.1 ^ e p).factorization q.1 = if p = q then e p else 0 := by
      rw [p.2.factorization_pow, Finsupp.single_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Nat.Primes.coe_nat_injective h1) h2
      · exact absurd (congrArg (fun r : Nat.Primes ↦ (r : ℕ)) h2) h1
      · rfl
    simp_rw [hterm, Finset.sum_ite_eq']
    split_ifs with hqS
    · rfl
    · exact (he_zero q hqS).symm
  refine Set.mem_iUnion.mpr ⟨N, mem_adelicEulerComponent_iff.mpr fun q ↦ ?_⟩
  rw [hfac q]; exact he q

private lemma ballVolume_eulerString_factorization_eq_padicNorm
    {q m : ℕ} [hq : Fact q.Prime] (hm : m ≠ 0) :
    (eulerString q).ballVolume (m.factorization q) = (padicNorm q (m : ℚ) : ℝ) := by
  have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  rw [ballVolume_eulerString, padicNorm.eq_zpow_of_ne_zero hm_q, padicValRat.of_nat,
    ← Nat.factorization_def m hq.out]
  push_cast; rfl

/-- For each $N \in \mathbb{N}_+$, the local Haar ball volumes of `adelicEulerComponent N` multiply
unconditionally across all primes to $N^{-1}$. -/
theorem hasProd_ballVolume_eulerString_factorization (N : ℕ+) :
    HasProd (fun p : Nat.Primes ↦ (eulerString p.1).ballVolume (N.1.factorization p.1))
      ((N : ℝ)⁻¹) := by
  have hN_ne : ((N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  have hrat := hasProd_padicNorm_rat hN_ne
  rw [Rat.cast_natCast, abs_of_pos (Nat.cast_pos.mpr N.2)] at hrat
  have hfun :
      (fun p : Nat.Primes ↦ (eulerString p.1).ballVolume (N.1.factorization p.1)) =
        fun p : Nat.Primes ↦ (padicNorm p.1 (N : ℚ) : ℝ) :=
    funext fun _ ↦ ballVolume_eulerString_factorization_eq_padicNorm N.ne_zero
  rwa [hfun]

/-- Infinite product form of the local-to-global volume identity for `adelicEulerComponent N`:
$\prod_{p} \mu_p(B_{\mathcal{E}_p}(\mathrm{ord}_p(N))) = N^{-1}$. -/
theorem tprod_ballVolume_eulerString_factorization (N : ℕ+) :
    (∏' p : Nat.Primes, (eulerString p.1).ballVolume (N.1.factorization p.1)) = (N : ℝ)⁻¹ :=
  (hasProd_ballVolume_eulerString_factorization N).tprod_eq
/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, the product of the local Euler string
zeta functions `eulerZeta p.1 s` over all primes converges (`HasProd`) to `riemannZeta s`. -/
theorem hasProd_eulerZeta_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ eulerZeta p.1 s) (riemannZeta s) := by
  have hfun : (fun p : Nat.Primes ↦ eulerZeta p.1 s) =
      fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹ := by
    ext p; rw [eulerZeta_def, Complex.cpow_neg, one_div]
  rw [hfun]; exact riemannZeta_eulerProduct_hasProd hs
/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, the infinite product
$\prod_{p} \zeta_{\mathcal{E}_p}(s)$ equals `riemannZeta s`. -/
theorem tprod_eulerZeta_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, eulerZeta p.1 s) = riemannZeta s :=
  (hasProd_eulerZeta_riemannZeta hs).tprod_eq
/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, the infinite product of local Euler
string zeta functions equals the Dirichlet series $\sum_{n=0}^\infty \frac{1}{(n + 1)^s}$. -/
theorem tprod_eulerZeta_eq_tsum_one_div_nat_add_one_cpow {s : ℂ} (hs : 1 < s.re) :
    (∏' p : Nat.Primes, eulerZeta p.1 s) = ∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ s := by
  rw [tprod_eulerZeta_eq_riemannZeta hs, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  push_cast; rfl
private lemma inv_pnat_cpow_eq_one_div_cpow (N : ℕ+) (s : ℂ) :
    (((N : ℝ)⁻¹ : ℝ) : ℂ) ^ s = 1 / ((N : ℕ) : ℂ) ^ s := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr N.2
  have hinv_pos : 0 < (N : ℝ)⁻¹ := inv_pos.mpr hN_pos
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hinv_pos.ne'),
    ← Complex.ofReal_log hinv_pos.le, Real.log_inv, one_div, ← Complex.cpow_neg,
    ← Complex.ofReal_natCast (N : ℕ),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hN_pos.ne'),
    ← Complex.ofReal_log hN_pos.le]
  congr 1; push_cast; ring
/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, the global scale Dirichlet series
$\sum_{N \in \mathbb{N}_+} (N^{-1})^s$ of the adèlic Euler string components equals
`riemannZeta s`. -/
theorem tsum_adelicEulerComponent_scale_cpow_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    (∑' N : ℕ+, (((N : ℝ)⁻¹ : ℝ) : ℂ) ^ s) = riemannZeta s := by
  simp_rw [inv_pnat_cpow_eq_one_div_cpow _ s]
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ s),
    zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  push_cast; rfl
/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, summing the $s$-th powers of the local
ball-volume products over all components $N \in \mathbb{N}_+$ yields `riemannZeta s`. -/
theorem tsum_tprod_ballVolume_eulerString_cpow_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    (∑' N : ℕ+,
      ((∏' p : Nat.Primes,
        (eulerString p.1).ballVolume (N.1.factorization p.1) : ℝ) : ℂ) ^ s) =
      riemannZeta s := by
  simp_rw [tprod_ballVolume_eulerString_factorization]
  exact tsum_adelicEulerComponent_scale_cpow_eq_riemannZeta hs
/-- The Riemann zeta function `riemannZeta` is meromorphic at every point $z \in \mathbb{C}$. -/
theorem meromorphicAt_riemannZeta (z : ℂ) : MeromorphicAt riemannZeta z := by
  rcases eq_or_ne z 1 with rfl | hz
  · refine TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul ?_ riemannZeta_residue_one
    filter_upwards [self_mem_nhdsWithin] with s hs; exact differentiableAt_riemannZeta hs
  · exact (analyticOn_riemannZeta z hz).meromorphicAt
/-- The residue of `riemannZeta` at $s = 1$ equals $1$. -/
theorem residue_riemannZeta_one : TauCeti.Contour.residue riemannZeta 1 = 1 :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul (meromorphicAt_riemannZeta 1)
    riemannZeta_residue_one
/-- `riemannZeta` has a simple pole (`meromorphicOrderAt = -1`) at $s = 1$. -/
theorem meromorphicOrderAt_riemannZeta_one : meromorphicOrderAt riemannZeta 1 = -1 := by
  have hge := TauCeti.Contour.neg_one_le_meromorphicOrderAt_of_tendsto_sub_mul
    riemannZeta_residue_one
  have hlt0 : meromorphicOrderAt riemannZeta 1 < 0 := by
    by_contra! hnn
    have h0 := TauCeti.Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg hnn
    rw [residue_riemannZeta_one] at h0; exact one_ne_zero h0
  rcases eq_or_ne (meromorphicOrderAt riemannZeta 1) ⊤ with htop | hntop
  · rw [htop] at hlt0; exact absurd le_top hlt0.not_ge
  · lift meromorphicOrderAt riemannZeta 1 to ℤ using hntop with k
    have hk_ge : (-1 : ℤ) ≤ k := by exact_mod_cast hge
    have hk_lt : k < (0 : ℤ) := by exact_mod_cast hlt0
    rw [show k = -1 by omega]; rfl
/-- The set of complex dimensions (`complexDimensions`) of `riemannZeta` is the singleton
$\{1\}$. -/
theorem complexDimensions_riemannZeta : complexDimensions riemannZeta = {1} := by
  ext ω; rw [mem_complexDimensions_iff, Set.mem_singleton_iff]
  rcases eq_or_ne ω 1 with rfl | hne
  · exact iff_of_true (by rw [meromorphicOrderAt_riemannZeta_one]; decide) rfl
  · exact iff_of_false
      (not_lt.mpr (analyticOn_riemannZeta ω hne).meromorphicOrderAt_nonneg) hne

/-! ### Harmonic String Measure, Adèlic Euler--Riemann String, and $\zeta(s)^2$ -/

/-- The harmonic string positive Borel measure $h = \sum_{n \in \mathbb{N}_+} \delta_{\{n\}}$
on $\mathbb{R}$. -/
noncomputable def harmonicStringMeasure : Measure ℝ :=
  Measure.sum (fun n : ℕ+ ↦ Measure.dirac (n : ℝ))
/-- Definitional unfolding of `harmonicStringMeasure`. -/
theorem harmonicStringMeasure_def :
    harmonicStringMeasure = Measure.sum (fun n : ℕ+ ↦ Measure.dirac (n : ℝ)) := rfl
/-- Evaluation of `harmonicStringMeasure` on a measurable set $s \subseteq \mathbb{R}$. -/
@[simp, grind =] theorem harmonicStringMeasure_apply {s : Set ℝ} (hs : MeasurableSet s) :
    harmonicStringMeasure s = ∑' n : ℕ+, Measure.dirac (n : ℝ) s :=
  Measure.sum_apply _ hs
/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, the function $x \mapsto x^{-s}$ is
Bochner integrable on $\mathbb{R}$ with respect to `harmonicStringMeasure`. -/
theorem integrable_cpow_neg_harmonicStringMeasure {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ (-s)) harmonicStringMeasure := by
  rw [harmonicStringMeasure_def]
  refine integrable_sum_measure (fun _ ↦ integrable_dirac (by simp)) ?_
  have hterm : (fun n : ℕ+ ↦ ∫ x : ℝ, ‖(x : ℂ) ^ (-s)‖ ∂Measure.dirac (n : ℝ)) =
      fun n : ℕ+ ↦ (((n : ℕ) : ℝ) ^ s.re)⁻¹ := by
    ext n
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr n.2
    rw [integral_dirac, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos (-s), Complex.neg_re,
      Real.rpow_neg hn_pos.le]
  rw [hterm]
  exact (Real.summable_nat_rpow_inv.mpr hs).comp_injective PNat.coe_injective
/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, the Mellin-type integral
$\int_{\mathbb{R}} x^{-s}\,dh(x)$ against `harmonicStringMeasure` equals `riemannZeta s`. -/
theorem integral_harmonicStringMeasure_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    ∫ x : ℝ, (x : ℂ) ^ (-s) ∂harmonicStringMeasure = riemannZeta s := by
  have hint := integrable_cpow_neg_harmonicStringMeasure hs
  rw [harmonicStringMeasure_def] at hint ⊢
  rw [integral_sum_measure hint]
  have hterm : (fun n : ℕ+ ↦ ∫ x : ℝ, (x : ℂ) ^ (-s) ∂Measure.dirac (n : ℝ)) =
      fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℂ) ^ s := by
    ext n; rw [integral_dirac, Complex.ofReal_natCast, Complex.cpow_neg, one_div]
  rw [hterm, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ s),
    zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  push_cast; rfl

/-- The adèlic Euler--Riemann string $\mathcal{E}_{\mathbb{A}} \subseteq \mathbb{A}_{\mathbb{Q}}$,
defined via $\mathbb{A}_{\mathbb{Q}} \simeq \mathbb{R} \times \mathbb{A}_0$ as the pullback of
$\mathbb{N}_+ \times \mathcal{E}_{\mathbb{A}_0}$. -/
noncomputable def adelicEulerRiemannString : Set (AdeleRing ℤ ℚ) :=
  adeleRingEquivRealProd ⁻¹' ((Set.range fun n : ℕ+ ↦ (n : ℝ)) ×ˢ adelicEulerString)
/-- Definitional unfolding of `adelicEulerRiemannString`. -/
theorem adelicEulerRiemannString_def :
    adelicEulerRiemannString =
      adeleRingEquivRealProd ⁻¹' ((Set.range fun n : ℕ+ ↦ (n : ℝ)) ×ˢ adelicEulerString) := rfl
/-- Membership characterization for `adelicEulerRiemannString`. -/
@[simp, grind =] theorem mem_adelicEulerRiemannString_iff {x : AdeleRing ℤ ℚ} :
    x ∈ adelicEulerRiemannString ↔
      (∃ n : ℕ+, (n : ℝ) = infiniteAdeleRealRingEquiv x.1) ∧ x.2 ∈ adelicEulerString := by
  simp [adelicEulerRiemannString_def]
/-- The global geometric zeta function
$\zeta_{\mathcal{E}_{\mathbb{A}}}(s) = \zeta(s) \cdot \zeta(s)$ of the adèlic Euler--Riemann
string. -/
noncomputable def adelicEulerRiemannZeta (s : ℂ) : ℂ := riemannZeta s * riemannZeta s
/-- Definitional unfolding of `adelicEulerRiemannZeta`. -/
theorem adelicEulerRiemannZeta_def (s : ℂ) :
    adelicEulerRiemannZeta s = riemannZeta s * riemannZeta s := rfl
/-- `adelicEulerRiemannZeta s` equals the square $\zeta(s)^2$ of the Riemann zeta function. -/
theorem adelicEulerRiemannZeta_eq_sq (s : ℂ) :
    adelicEulerRiemannZeta s = riemannZeta s ^ 2 := by rw [adelicEulerRiemannZeta_def, sq]
/-- For every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 1$, the product of the archimedean harmonic
string zeta integral and the nonarchimedean Euler product of $p$-adic Euler string zeta functions
equals `adelicEulerRiemannZeta s`. -/
theorem integral_harmonicStringMeasure_mul_tprod_eulerZeta {s : ℂ} (hs : 1 < s.re) :
    (∫ x : ℝ, (x : ℂ) ^ (-s) ∂harmonicStringMeasure) * (∏' p : Nat.Primes, eulerZeta p.1 s) =
      adelicEulerRiemannZeta s := by
  rw [integral_harmonicStringMeasure_cpow_neg hs, tprod_eulerZeta_eq_riemannZeta hs,
    adelicEulerRiemannZeta_def]
/-- `adelicEulerRiemannZeta` is meromorphic at every point $z \in \mathbb{C}$. -/
theorem meromorphicAt_adelicEulerRiemannZeta (z : ℂ) :
    MeromorphicAt adelicEulerRiemannZeta z :=
  (meromorphicAt_riemannZeta z).mul (meromorphicAt_riemannZeta z)
/-- `adelicEulerRiemannZeta` has a pole of order $2$ (`meromorphicOrderAt = -2`) at $s = 1$. -/
theorem meromorphicOrderAt_adelicEulerRiemannZeta_one :
    meromorphicOrderAt adelicEulerRiemannZeta 1 = -2 := by
  have hm := meromorphicAt_riemannZeta 1
  have hfun : adelicEulerRiemannZeta = riemannZeta * riemannZeta :=
    funext adelicEulerRiemannZeta_def
  rw [hfun, meromorphicOrderAt_mul hm hm, meromorphicOrderAt_riemannZeta_one]; rfl
/-- The set of complex dimensions (`complexDimensions`) of `adelicEulerRiemannZeta` is the
singleton $\{1\}$. -/
theorem complexDimensions_adelicEulerRiemannZeta :
    complexDimensions adelicEulerRiemannZeta = {1} := by
  ext ω; rw [mem_complexDimensions_iff, Set.mem_singleton_iff]
  rcases eq_or_ne ω 1 with rfl | hne
  · exact iff_of_true (by rw [meromorphicOrderAt_adelicEulerRiemannZeta_one]; decide) rfl
  · exact iff_of_false
      (not_lt.mpr ((analyticOn_riemannZeta ω hne).mul
        (analyticOn_riemannZeta ω hne)).meromorphicOrderAt_nonneg) hne

end Papers.arxiv_2012_11535
