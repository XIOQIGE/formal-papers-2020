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
public import Papers.arxiv_2012_11535.AdelicPreliminaries
public import Papers.arxiv_2012_11535.ArchimedeanCantorSmith
public import Papers.arxiv_2012_11535.DigitSubsetString

import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated

/-!
# Adèlic Self-Similar Fractal Strings, Cantor Strings, and Global Zeta Products

This module formalizes the topological connectedness contrast between the finite adèle ring
$\mathbb{A}_0$ and the full adèle ring $\mathbb{A}_{\mathbb{Q}}$ (`arXiv:2012.11535v1`, Section 2,
lines 258--264), the general adèlic product iterated function system and Hausdorff contraction
theory on `AdelicIntSpace` (Subsection 3.1, lines 457--461, and Subsection 4.3, lines 759--785),
the adèlic dimension-$1/2$ diagonal fractal string $\mathcal{L}_{1/2}$ and its infinite zeta
product (Subsection 3.1, lines 447--485), the adèlic Cantor string $\mathcal{CS}_{\mathbb{A}_0}$
and adèlic Cantor set $\mathcal{C}_{\mathbb{A}_0}$ (Subsection 4.3, lines 750--786), and the
adèlic Cantor--Smith string $\mathcal{CS}_{\mathbb{A}}$ and its formal infinite zeta product
(Subsection 4.4, lines 787--822), under standard Lean axioms.

## Main declarations

* `totallyDisconnectedSpace_finiteAdeleRing`, `not_totallyDisconnectedSpace_adeleRing`: total
  disconnectedness of $\mathbb{A}_0$ versus failure of total disconnectedness on
  $\mathbb{A}_{\mathbb{Q}} \simeq \mathbb{R} \times \mathbb{A}_0$.
* `adelicDigitCompact`, `adelicDigitNonemptyCompacts`, `adelicSinglePrimeIFS`,
  `not_contractingWith_adelicSinglePrimeIFS`, `adelicProductIFS`, `adelicHutchinsonOp`,
  `contractingWith_adelicHutchinsonOp`, `iUnion_image_adelicProductIFS_pi`,
  `fixedPoint_adelicHutchinsonOp`, `existsUnique_fixedPoint_adelicHutchinsonOp`: compact digit
  products in $\prod_p \mathbb{Z}_p$, single-prime union invariance and non-contractivity, and
  contraction factor $1 / 2$ of the simultaneous product Hutchinson operator.
* `adelicHalfString`, `adelicHalfAttractor`, `adelicHalfNonemptyCompacts`,
  `hasProd_diagonalHalfZeta_one`, `tprod_diagonalHalfZeta_one`,
  `exists_ne_zero_hasProd_diagonalHalfZeta_iff`, `hasProd_diagonalHalfZeta_zero_of_one_lt_re`:
  adèlic diagonal string $\mathcal{L}_{1/2}$ and exact $s = 1$ convergence characterization of
  $\prod_p \frac{p - 1}{p^{2s - 1} - 1}$.
* `adelicCantorString`, `adelicCantorSet`, `adelicCantorNonemptyCompacts`,
  `fixedPoint_adelicCantorNonemptyCompacts`, `adelicCantor_selfSimilar`: adèlic Cantor string
  $\mathcal{CS}_{\mathbb{A}_0}$ and self-similarity of $\mathcal{C}_{\mathbb{A}_0}$.
* `adelicCantorSmithString`, `adelicCantorSmithSet`, `adelicCantorSmithHutchinsonOp`,
  `fixedPoint_adelicCantorSmithHutchinsonOp`, `oddPrimeCantorZetaFactor`,
  `adelicCantorSmithZeta_eval_one`, `exists_ne_zero_hasProd_oddPrimeCantorZetaFactor_iff`,
  `exists_ne_zero_hasProd_cantorZeta_iff`, `hasProd_oddPrimeCantorZetaFactor_zero_of_one_lt_re`:
  adèlic Cantor--Smith string $\mathcal{CS}_{\mathbb{A}}$, joint self-similarity on
  $\mathbb{R} \times \prod_p \mathbb{Z}_p$, and exact $s = 1$ convergence characterization of its
  global zeta product.

## Source correspondence and errata

* `arXiv:2012.11535v1`, Section 2 (lines 258--264), Subsection 3.1 (lines 447--485),
  Subsection 4.3 (lines 750--786), and Subsection 4.4 (lines 787--822).
* In Subsection 4.3 (lines 765--773), single-prime branch maps acting identically on all primes
  $q \ne p$ satisfy union invariance (`iUnion_image_adelicSinglePrimeIFS`) but are not strictly
  contracting on $\prod_p \mathbb{Z}_p$ (`not_contractingWith_adelicSinglePrimeIFS`), while the
  multiplicative product $\prod_p |\cdot|_p$ is not a metric norm
  (`exists_integralFiniteAdeles_ne_zero_norm_eq_zero_and_not_subadditive`); the simultaneous
  product iterated function system `adelicProductIFS` on the ultrametric space `AdelicIntSpace`
  gives a genuine $1 / 2$-contraction (`contractingWith_adelicHutchinsonOp`) realizing the exact
  Cartesian product identity $\Phi(\prod_p A_p) = \prod_p \Phi_p(A_p)$
  (`iUnion_image_adelicProductIFS_pi`).
-/

@[expose] public section

open Filter Metric Set Topology IsDedekindDomain NumberField
open scoped ENNReal NNReal

namespace Papers.arxiv_2012_11535

section ConnectednessContrast

/-- The ring of finite adèles $\mathbb{A}_0 = \mathrm{FiniteAdeleRing}\,\mathbb{Z}\,\mathbb{Q}$ is
totally disconnected. -/
theorem totallyDisconnectedSpace_finiteAdeleRing :
    TotallyDisconnectedSpace (FiniteAdeleRing ℤ ℚ) := by
  refine ⟨fun s _ hs x hx y hy ↦ finiteAdele_ext_iff.mpr fun p ↦ ?_⟩
  exact (hs.image _ (continuous_finiteAdeleCoord p).continuousOn).subsingleton
    (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- The full adèle ring $\mathbb{A}_{\mathbb{Q}} = \mathrm{AdeleRing}\,\mathbb{Z}\,\mathbb{Q}$ is
not totally disconnected, as its archimedean axis $\mathbb{R} \times \{0\}$ is connected. -/
theorem not_totallyDisconnectedSpace_adeleRing :
    ¬ TotallyDisconnectedSpace (AdeleRing ℤ ℚ) := by
  intro _
  let f : ℝ → AdeleRing ℤ ℚ := fun r ↦ adeleHomeomorphRealProd.symm (r, 0)
  have hf : Continuous f :=
    adeleHomeomorphRealProd.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have h01 := (isPreconnected_univ.image f hf.continuousOn).subsingleton
    (mem_image_of_mem f (mem_univ (0 : ℝ))) (mem_image_of_mem f (mem_univ (1 : ℝ)))
  have heq : (0 : ℝ) = 1 := by
    simpa [f] using congrArg (fun x ↦ (adeleHomeomorphRealProd x).1) h01
  exact zero_ne_one heq

end ConnectednessContrast

section AdelicProductIFS

local instance instNonemptyNatPrimesLocal : Nonempty Nat.Primes := ⟨⟨2, Nat.prime_two⟩⟩

private lemma bddAbove_coord_term (x y : AdelicIntSpace) :
    BddAbove (Set.range fun p : Nat.Primes ↦ (p.1 : ℝ)⁻¹ * ‖x.coord p - y.coord p‖) :=
  ⟨1, Set.forall_mem_range.mpr fun p ↦
    (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast p.2.one_lt.le))
      (PadicInt.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)⟩

private lemma coord_term_le_dist (x y : AdelicIntSpace) (p : Nat.Primes) :
    (p.1 : ℝ)⁻¹ * ‖x.coord p - y.coord p‖ ≤ dist x y :=
  adelicIntSpace_dist_eq x y ▸ le_ciSup (bddAbove_coord_term x y) p

private lemma continuous_adelicCoord (p : Nat.Primes) :
    Continuous (fun x : AdelicIntSpace ↦ x.coord p) :=
  (continuous_apply p).comp adelicIntSpaceHomeomorphPi.continuous

/-- Infinite product $\prod_p K_{p, m_p, S_p} \subseteq \prod_p \mathbb{Z}_p$ of $p$-adic digit
compacta inside `AdelicIntSpace`. -/
def adelicDigitCompact (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) : Set AdelicIntSpace :=
  {x | ∀ p : Nat.Primes, x.coord p ∈ digitSubsetCompact p.1 (m p) (S p)}
/-- Definitional unfolding of `adelicDigitCompact`. -/
theorem adelicDigitCompact_def (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) :
    adelicDigitCompact m S =
      {x | ∀ p : Nat.Primes, x.coord p ∈ digitSubsetCompact p.1 (m p) (S p)} := rfl
/-- Coordinatewise membership characterization for `adelicDigitCompact`. -/
@[simp, grind =] theorem mem_adelicDigitCompact_iff {m : Nat.Primes → ℕ}
    {S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))} {x : AdelicIntSpace} :
    x ∈ adelicDigitCompact m S ↔
      ∀ p : Nat.Primes, x.coord p ∈ digitSubsetCompact p.1 (m p) (S p) := Iff.rfl

/-- `adelicDigitCompact m S` is closed in `AdelicIntSpace`. -/
theorem isClosed_adelicDigitCompact (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) :
    IsClosed (adelicDigitCompact m S) := by
  rw [show adelicDigitCompact m S = ⋂ p : Nat.Primes,
      (fun x : AdelicIntSpace ↦ x.coord p) ⁻¹' digitSubsetCompact p.1 (m p) (S p) from by
        ext x; simp]
  exact isClosed_iInter fun p ↦
    (isClosed_digitSubsetCompact p.1 (m p) (S p)).preimage (continuous_adelicCoord p)

/-- `adelicDigitCompact m S` is compact in `AdelicIntSpace`. -/
theorem isCompact_adelicDigitCompact (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) :
    IsCompact (adelicDigitCompact m S) := (isClosed_adelicDigitCompact m S).isCompact

/-- `adelicDigitCompact m S` is nonempty when $m_p > 0$ and $S_p$ is nonempty for all $p$. -/
theorem nonempty_adelicDigitCompact (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty) :
    (adelicDigitCompact m S).Nonempty :=
  ⟨⟨fun p ↦ (nonempty_digitSubsetCompact p.1 (m p) (hm p) (hS p)).choose⟩,
    fun p ↦ (nonempty_digitSubsetCompact p.1 (m p) (hm p) (hS p)).choose_spec⟩

/-- `adelicDigitCompact m S` bundled in `TopologicalSpace.NonemptyCompacts AdelicIntSpace`. -/
noncomputable def adelicDigitNonemptyCompacts (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty) :
    TopologicalSpace.NonemptyCompacts AdelicIntSpace where
  carrier := adelicDigitCompact m S
  isCompact' := isCompact_adelicDigitCompact m S
  nonempty' := nonempty_adelicDigitCompact m hm S hS
/-- Coercion of `adelicDigitNonemptyCompacts` to `Set AdelicIntSpace`. -/
@[simp, grind =] theorem coe_adelicDigitNonemptyCompacts (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty) :
    (adelicDigitNonemptyCompacts m hm S hS : Set AdelicIntSpace) = adelicDigitCompact m S := rfl

/-- Single-prime iterated function system branch on `AdelicIntSpace`, acting at prime $p$ and
leaving all coordinates $q \ne p$ unchanged. -/
noncomputable def adelicSinglePrimeIFS (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (p : Nat.Primes) (s : S p)
    (x : AdelicIntSpace) : AdelicIntSpace where
  coord q := if h : q = p then h ▸ digitSubsetIFS p.1 (m p) (S p) s (x.coord p) else x.coord q
/-- Definitional unfolding of `adelicSinglePrimeIFS`. -/
theorem adelicSinglePrimeIFS_def (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (p : Nat.Primes) (s : S p)
    (x : AdelicIntSpace) (q : Nat.Primes) :
    (adelicSinglePrimeIFS m S p s x).coord q =
      if h : q = p then h ▸ digitSubsetIFS p.1 (m p) (S p) s (x.coord p) else x.coord q := rfl
/-- Evaluation of `adelicSinglePrimeIFS` at the active prime $p$. -/
@[simp, grind =] theorem adelicSinglePrimeIFS_coord_self (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (p : Nat.Primes) (s : S p)
    (x : AdelicIntSpace) :
    (adelicSinglePrimeIFS m S p s x).coord p =
      digitSubsetIFS p.1 (m p) (S p) s (x.coord p) := by simp [adelicSinglePrimeIFS_def]
/-- Evaluation of `adelicSinglePrimeIFS` at any prime $q \ne p$. -/
@[simp] theorem adelicSinglePrimeIFS_coord_of_ne (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) {q p : Nat.Primes} (h : q ≠ p) (s : S p)
    (x : AdelicIntSpace) :
    (adelicSinglePrimeIFS m S p s x).coord q = x.coord q := by simp [adelicSinglePrimeIFS_def, h]

/-- At each prime $p$, the union of `adelicSinglePrimeIFS m S p s` images fixes
`adelicDigitCompact m S`. -/
theorem iUnion_image_adelicSinglePrimeIFS (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (p : Nat.Primes) :
    (⋃ s : S p, adelicSinglePrimeIFS m S p s '' adelicDigitCompact m S) =
      adelicDigitCompact m S := by
  ext x; simp only [Set.mem_iUnion, Set.mem_image, mem_adelicDigitCompact_iff]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨s, y, hy, rfl⟩ q
    by_cases hqp : q = p
    · subst hqp; rw [adelicSinglePrimeIFS_coord_self, ← iUnion_image_digitSubsetIFS]
      exact Set.mem_iUnion.mpr ⟨s, y.coord q, hy q, rfl⟩
    · rw [adelicSinglePrimeIFS_coord_of_ne m S hqp]; exact hy q
  · have hxp := hx p; rw [← iUnion_image_digitSubsetIFS] at hxp
    obtain ⟨s, zp, hzp, hzp_eq⟩ := Set.mem_iUnion.mp hxp
    let y : AdelicIntSpace := ⟨fun q ↦ if h : q = p then h ▸ zp else x.coord q⟩
    refine ⟨s, y, fun q ↦ ?_, AdelicIntSpace.ext <| funext fun q ↦ ?_⟩
    · by_cases hqp : q = p
      · subst hqp; simpa [y] using hzp
      · simpa [y, hqp] using hx q
    · by_cases hqp : q = p
      · subst hqp; simpa [y] using hzp_eq
      · simp [y, hqp]

/-- Double union over all primes $p$ and branches $s \in S_p$ of `adelicSinglePrimeIFS` fixes
`adelicDigitCompact m S`. -/
theorem iUnion₂_image_adelicSinglePrimeIFS (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) :
    (⋃ (p : Nat.Primes) (s : S p), adelicSinglePrimeIFS m S p s '' adelicDigitCompact m S) =
      adelicDigitCompact m S := by
  simp_rw [iUnion_image_adelicSinglePrimeIFS, iUnion_const]

/-- No single-prime branch `adelicSinglePrimeIFS m S p s` is strictly contracting on
`AdelicIntSpace`, since varying a prime $q \ne p$ leaves the positive distance unchanged. -/
theorem not_contractingWith_adelicSinglePrimeIFS (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (p : Nat.Primes) (s : S p) (K : ℝ≥0) :
    ¬ ContractingWith K (adelicSinglePrimeIFS m S p s) := by
  classical
  intro ⟨hK1, hlip⟩
  let q : Nat.Primes := if p.1 = 2 then ⟨3, Nat.prime_three⟩ else ⟨2, Nat.prime_two⟩
  have hqp : q ≠ p := fun heq ↦ by
    have hval := congrArg Subtype.val heq
    by_cases hp2 : p.1 = 2 <;> simp [q, hp2] at hval
    omega
  let x : AdelicIntSpace := ⟨fun _ ↦ 0⟩
  let y : AdelicIntSpace := ⟨fun r ↦ if r = q then 1 else 0⟩
  have hxy_ne : x ≠ y := fun h ↦ by
    have hc := congrArg (fun z : AdelicIntSpace ↦ z.coord q) h; simp [x, y] at hc
  have hdiff : ∀ r : Nat.Primes,
      (adelicSinglePrimeIFS m S p s x).coord r - (adelicSinglePrimeIFS m S p s y).coord r =
        x.coord r - y.coord r := fun r ↦ by
    by_cases hrp : r = p
    · subst hrp; simp [x, y, hqp.symm]
    · simp [hrp]
  have hdist_eq : dist (adelicSinglePrimeIFS m S p s x) (adelicSinglePrimeIFS m S p s y) =
      dist x y := by simp_rw [adelicIntSpace_dist_eq, hdiff]
  have hle := hlip.dist_le_mul x y; rw [hdist_eq] at hle
  have hpos : 0 < dist x y := dist_pos.mpr hxy_ne
  have hKlt : (K : ℝ) < 1 := NNReal.coe_lt_one.mpr hK1
  nlinarith

/-- Simultaneous product iterated function system branch on `AdelicIntSpace`, applying
`digitSubsetIFS p.1 (m p) (S p) (σ p)` at every prime $p$. -/
noncomputable def adelicProductIFS (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (σ : ∀ p : Nat.Primes, S p)
    (x : AdelicIntSpace) : AdelicIntSpace where
  coord p := digitSubsetIFS p.1 (m p) (S p) (σ p) (x.coord p)
/-- Definitional unfolding of `adelicProductIFS`. -/
theorem adelicProductIFS_def (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (σ : ∀ p : Nat.Primes, S p)
    (x : AdelicIntSpace) :
    adelicProductIFS m S σ x =
      ⟨fun p ↦ digitSubsetIFS p.1 (m p) (S p) (σ p) (x.coord p)⟩ := rfl
/-- Coordinate evaluation of `adelicProductIFS`. -/
@[simp, grind =] theorem adelicProductIFS_coord (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (σ : ∀ p : Nat.Primes, S p)
    (x : AdelicIntSpace) (p : Nat.Primes) :
    (adelicProductIFS m S σ x).coord p = digitSubsetIFS p.1 (m p) (S p) (σ p) (x.coord p) := rfl

private lemma zpow_neg_le_half_of_prime (p : Nat.Primes) {k : ℕ} (hk : 0 < k) :
    (p.1 : ℝ) ^ (-(k : ℤ)) ≤ 1 / 2 := by
  have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.2.two_le
  rw [zpow_neg, zpow_natCast, one_div]
  exact inv_anti₀ two_pos (hp2.trans (le_self_pow₀ (by linarith) hk.ne'))

/-- When $m_p > 0$ for all primes $p$, every branch `adelicProductIFS m S σ` is $(1 / 2)$-Lipschitz
on `AdelicIntSpace`. -/
theorem lipschitzWith_adelicProductIFS (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (σ : ∀ p : Nat.Primes, S p) :
    LipschitzWith (1 / 2) (adelicProductIFS m S σ) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [adelicIntSpace_dist_eq]; refine ciSup_le fun p ↦ ?_
  have hsim := isContractingSimilarity_digitSubsetIFS p.1 (m p) (hm p) (S p) (σ p)
  have hnorm : ‖(adelicProductIFS m S σ x).coord p - (adelicProductIFS m S σ y).coord p‖ =
      (p.1 : ℝ) ^ (-(m p : ℤ)) * ‖x.coord p - y.coord p‖ := by
    simpa only [adelicProductIFS_coord, dist_eq_norm] using hsim.dist_eq (x.coord p) (y.coord p)
  rw [hnorm]
  calc (p.1 : ℝ)⁻¹ * ((p.1 : ℝ) ^ (-(m p : ℤ)) * ‖x.coord p - y.coord p‖)
      = (p.1 : ℝ) ^ (-(m p : ℤ)) * ((p.1 : ℝ)⁻¹ * ‖x.coord p - y.coord p‖) := by ring
    _ ≤ (1 / 2 : ℝ) * ((p.1 : ℝ)⁻¹ * ‖x.coord p - y.coord p‖) :=
        mul_le_mul_of_nonneg_right (zpow_neg_le_half_of_prime p (hm p))
          (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg p.1)) (norm_nonneg _))
    _ ≤ ↑(1 / 2 : ℝ≥0) * dist x y := by
        push_cast; exact mul_le_mul_of_nonneg_left (coord_term_le_dist x y p) (by positivity)

/-- Every branch `adelicProductIFS m S σ` is a strict $(1 / 2)$-contraction on `AdelicIntSpace`
when $m_p > 0$ for all $p$. -/
theorem contractingWith_adelicProductIFS (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (σ : ∀ p : Nat.Primes, S p) :
    ContractingWith (1 / 2) (adelicProductIFS m S σ) :=
  ⟨by norm_num, lipschitzWith_adelicProductIFS m hm S σ⟩

/-- Compactness of the infinite product branch space $\prod_p S_p$ via Tychonoff's theorem. -/
theorem compactSpace_adelicBranchSpace (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) :
    CompactSpace (∀ p : Nat.Primes, S p) := inferInstance

/-- Nonemptiness of $\prod_p S_p$ when each $S_p$ is nonempty. -/
theorem nonempty_adelicBranchSpace (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty) :
    Nonempty (∀ p : Nat.Primes, S p) :=
  ⟨fun p ↦ ⟨(hS p).choose, (hS p).choose_spec⟩⟩

/-- Joint continuity of $(\sigma, x) \mapsto \mathrm{adelicProductIFS}\,m\,S\,\sigma\,x$ on
$(\prod_p S_p) \times \mathrm{AdelicIntSpace}$. -/
theorem continuous_uncurry_adelicProductIFS (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) :
    Continuous (fun σx : (∀ p : Nat.Primes, S p) × AdelicIntSpace ↦
      adelicProductIFS m S σx.1 σx.2) := by
  refine adelicIntSpaceHomeomorphPi.symm.continuous.comp (continuous_pi fun p ↦ ?_)
  change Continuous (fun σx : (∀ q : Nat.Primes, S q) × AdelicIntSpace ↦
    ((σx.1 p).1.1 : ℤ_[p.1]) + (p.1 : ℤ_[p.1]) ^ m p * σx.2.coord p)
  exact ((continuous_of_discreteTopology : Continuous fun s : S p ↦ (s.1.1 : ℤ_[p.1])).comp
    ((continuous_apply p).comp continuous_fst)).add
      (continuous_const.mul ((continuous_adelicCoord p).comp continuous_snd))

/-- The adèlic Hutchinson union operator on `TopologicalSpace.NonemptyCompacts AdelicIntSpace`
associated with `adelicProductIFS m S`. -/
noncomputable def adelicHutchinsonOp (m : Nat.Primes → ℕ) (_hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty)
    (B : TopologicalSpace.NonemptyCompacts AdelicIntSpace) :
    TopologicalSpace.NonemptyCompacts AdelicIntSpace where
  carrier := ⋃ σ : (∀ p : Nat.Primes, S p), adelicProductIFS m S σ '' (B : Set AdelicIntSpace)
  isCompact' := by
    have heq : (⋃ σ : (∀ p : Nat.Primes, S p),
        adelicProductIFS m S σ '' (B : Set AdelicIntSpace)) =
        (fun σx : (∀ p : Nat.Primes, S p) × AdelicIntSpace ↦ adelicProductIFS m S σx.1 σx.2) ''
          (Set.univ ×ˢ (B : Set AdelicIntSpace)) := by ext y; simp [Set.mem_image]
    rw [heq]
    exact (isCompact_univ.prod B.isCompact).image (continuous_uncurry_adelicProductIFS m S)
  nonempty' :=
    let ⟨σ₀⟩ := nonempty_adelicBranchSpace m S hS
    (B.nonempty.image (adelicProductIFS m S σ₀)).mono (Set.subset_iUnion _ σ₀)
/-- Definitional unfolding of the carrier of `adelicHutchinsonOp`. -/
theorem adelicHutchinsonOp_def (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty)
    (B : TopologicalSpace.NonemptyCompacts AdelicIntSpace) :
    (adelicHutchinsonOp m hm S hS B : Set AdelicIntSpace) =
      ⋃ σ : (∀ p : Nat.Primes, S p), adelicProductIFS m S σ '' (B : Set AdelicIntSpace) := rfl
/-- Coercion of `adelicHutchinsonOp` to `Set AdelicIntSpace`. -/
@[simp, grind =] theorem coe_adelicHutchinsonOp (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty)
    (B : TopologicalSpace.NonemptyCompacts AdelicIntSpace) :
    (adelicHutchinsonOp m hm S hS B : Set AdelicIntSpace) =
      ⋃ σ : (∀ p : Nat.Primes, S p), adelicProductIFS m S σ '' (B : Set AdelicIntSpace) := rfl

/-- `adelicHutchinsonOp` is a strict contraction with factor $1 / 2$ in the Hausdorff metric on
`TopologicalSpace.NonemptyCompacts AdelicIntSpace`. -/
theorem contractingWith_adelicHutchinsonOp (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty) :
    ContractingWith (1 / 2) (adelicHutchinsonOp m hm S hS) := by
  refine ⟨by norm_num, fun A B ↦ ?_⟩
  rw [TopologicalSpace.NonemptyCompacts.edist_eq, coe_adelicHutchinsonOp, coe_adelicHutchinsonOp]
  exact Metric.hausdorffEDist_iUnion_le.trans <| iSup_le fun σ ↦
    (lipschitzWith_adelicProductIFS m hm S σ).hausdorffEDist_image_le A.nonempty B.nonempty

/-- Exact Cartesian product action $\Phi(\prod_p A_p) = \prod_p \Phi_p(A_p)$ of `adelicProductIFS`
on coordinatewise product sets in `AdelicIntSpace`. -/
theorem iUnion_image_adelicProductIFS_pi (m : Nat.Primes → ℕ)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (A : ∀ p : Nat.Primes, Set ℤ_[p.1]) :
    (⋃ σ : (∀ p : Nat.Primes, S p),
        adelicProductIFS m S σ '' {x : AdelicIntSpace | ∀ p, x.coord p ∈ A p}) =
      {x : AdelicIntSpace |
        ∀ p, x.coord p ∈ ⋃ s : S p, digitSubsetIFS p.1 (m p) (S p) s '' A p} := by
  ext x; simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨σ, y, hy, hxy⟩ p ↦ hxy ▸ ⟨σ p, y.coord p, hy p, rfl⟩, fun hx ↦ ?_⟩
  choose σ y hy_mem hy_eq using hx
  exact ⟨σ, ⟨y⟩, hy_mem, AdelicIntSpace.ext <| funext hy_eq⟩

/-- `adelicDigitNonemptyCompacts m hm S hS` is invariant under `adelicHutchinsonOp m hm S hS`. -/
@[simp] theorem adelicHutchinsonOp_adelicDigitNonemptyCompacts (m : Nat.Primes → ℕ)
    (hm : ∀ p, 0 < m p) (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p)))
    (hS : ∀ p, (S p).Nonempty) :
    adelicHutchinsonOp m hm S hS (adelicDigitNonemptyCompacts m hm S hS) =
      adelicDigitNonemptyCompacts m hm S hS := by
  apply TopologicalSpace.NonemptyCompacts.ext
  rw [coe_adelicHutchinsonOp, coe_adelicDigitNonemptyCompacts, adelicDigitCompact_def,
    iUnion_image_adelicProductIFS_pi]
  simp_rw [iUnion_image_digitSubsetIFS]

/-- The Banach fixed point of `adelicHutchinsonOp m hm S hS` coincides with
`adelicDigitNonemptyCompacts m hm S hS`. -/
theorem fixedPoint_adelicHutchinsonOp (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty) :
    ContractingWith.fixedPoint (adelicHutchinsonOp m hm S hS)
        (contractingWith_adelicHutchinsonOp m hm S hS) =
      adelicDigitNonemptyCompacts m hm S hS :=
  (ContractingWith.fixedPoint_unique (contractingWith_adelicHutchinsonOp m hm S hS)
    (adelicHutchinsonOp_adelicDigitNonemptyCompacts m hm S hS)).symm

/-- Existence and uniqueness of a nonempty compact subset of `AdelicIntSpace` fixed by
`adelicHutchinsonOp m hm S hS`. -/
theorem existsUnique_fixedPoint_adelicHutchinsonOp (m : Nat.Primes → ℕ) (hm : ∀ p, 0 < m p)
    (S : ∀ p : Nat.Primes, Finset (Fin (p.1 ^ m p))) (hS : ∀ p, (S p).Nonempty) :
    ∃! K : TopologicalSpace.NonemptyCompacts AdelicIntSpace,
      adelicHutchinsonOp m hm S hS K = K :=
  ⟨adelicDigitNonemptyCompacts m hm S hS,
    adelicHutchinsonOp_adelicDigitNonemptyCompacts m hm S hS,
    fun _ hK ↦ (ContractingWith.fixedPoint_unique
      (contractingWith_adelicHutchinsonOp m hm S hS) hK).trans
        (fixedPoint_adelicHutchinsonOp m hm S hS)⟩

end AdelicProductIFS

section ZetaProductHelpers

private lemma tendsto_coe_primes_real_atTop :
    Tendsto (fun p : Nat.Primes ↦ (p.1 : ℝ)) Filter.cofinite atTop :=
  Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_cofinite.mpr <|
    ((Set.finite_le_nat ⌊max b 0⌋₊).preimage Subtype.coe_injective.injOn).subset fun p hp ↦ by
      simp only [not_le] at hp; exact Nat.le_floor (hp.le.trans (le_max_left b 0))

private lemma natCast_cpow_eq_exp {p : ℕ} (hp : 0 < p) (w : ℂ) :
    (p : ℂ) ^ w = Complex.exp ((Real.log (p : ℝ) : ℂ) * w) := by
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne'), ← Complex.ofReal_natCast p,
    ← Complex.ofReal_log (Nat.cast_nonneg p)]

private lemma natCast_cpow_ne_zero {p : ℕ} (hp : 0 < p) (w : ℂ) : (p : ℂ) ^ w ≠ 0 := by
  rw [natCast_cpow_eq_exp hp]; exact Complex.exp_ne_zero _

private lemma natCast_cpow_add {p : ℕ} (hp : 0 < p) (u v : ℂ) :
    (p : ℂ) ^ (u + v) = (p : ℂ) ^ u * (p : ℂ) ^ v := by
  rw [natCast_cpow_eq_exp hp, natCast_cpow_eq_exp hp, natCast_cpow_eq_exp hp, mul_add,
    Complex.exp_add]

private lemma tendsto_prime_cpow_zero_of_re_neg {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun p : Nat.Primes ↦ (p.1 : ℂ) ^ w) Filter.cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hneg := tendsto_rpow_neg_atTop (neg_pos.mpr hw); rw [neg_neg] at hneg
  refine (hneg.comp tendsto_coe_primes_real_atTop).congr fun p ↦ ?_
  rw [Function.comp_apply, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.2.pos)]

private lemma tendsto_prime_inv_zero :
    Tendsto (fun p : Nat.Primes ↦ ((p.1 : ℂ))⁻¹) Filter.cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact (tendsto_inv_atTop_zero.comp tendsto_coe_primes_real_atTop).congr fun p ↦ by
    simp [Function.comp_apply]

private lemma hasProd_zero_of_tendsto_cofinite_zero {ι : Type*} [Infinite ι] {f : ι → ℂ}
    (hf : Tendsto f Filter.cofinite (𝓝 0)) : HasProd f 0 := by
  classical
  have hfin : {i : ι | 1 ≤ ‖f i‖}.Finite :=
    (Filter.eventually_cofinite.mp
      (hf.eventually (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one))).subset fun i hi hlt ↦
        not_lt_of_ge hi (by simpa [dist_zero_right] using hlt)
  let S₀ : Finset ι := hfin.toFinset
  have hle1 : ∀ i : ι, i ∉ S₀ → ‖f i‖₊ ≤ 1 := fun i hi ↦
    NNReal.coe_le_coe.mp (le_of_not_ge fun hge ↦ hi (hfin.mem_toFinset.mpr hge))
  let M : ℝ := (∏ i ∈ S₀, ‖f i‖) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hev1 : ∀ᶠ i : ι in Filter.cofinite, ‖f i‖ < ε / M := by
    simpa only [Metric.mem_ball, dist_zero_right] using
      hf.eventually (Metric.ball_mem_nhds (0 : ℂ) (div_pos hε hM_pos))
  have hev2 : ∀ᶠ i : ι in Filter.cofinite, i ∉ S₀ :=
    Filter.eventually_cofinite.mpr (S₀.finite_toSet.subset fun _ h ↦ not_not.mp h)
  obtain ⟨q, hq_lt, hq_not⟩ := (hev1.and hev2).exists
  let T : Finset ι := insert q S₀
  refine Filter.eventually_atTop.mpr ⟨T, fun s hs ↦ ?_⟩
  rw [dist_zero_right, norm_prod, ← Finset.union_sdiff_of_subset hs,
    Finset.prod_union Finset.disjoint_sdiff, Finset.prod_insert hq_not]
  have hrest_nn : ∏ i ∈ s \ T, ‖f i‖₊ ≤ 1 := Finset.prod_le_one fun i hi ↦
    hle1 i fun hiS ↦ (Finset.mem_sdiff.mp hi).2 (Finset.subset_insert q S₀ hiS)
  have hrest : ∏ i ∈ s \ T, ‖f i‖ ≤ 1 := by
    simpa only [NNReal.coe_prod, NNReal.coe_one, coe_nnNorm] using NNReal.coe_le_coe.mpr hrest_nn
  have hS0_le : ∏ i ∈ S₀, ‖f i‖ ≤ M := le_add_of_nonneg_right zero_le_one
  calc (‖f q‖ * ∏ i ∈ S₀, ‖f i‖) * ∏ i ∈ s \ T, ‖f i‖
      ≤ (‖f q‖ * M) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hS0_le (norm_nonneg _)) hrest
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)
    _ < (ε / M) * M := by rw [mul_one]; exact mul_lt_mul_of_pos_right hq_lt hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

end ZetaProductHelpers

section AdelicHalfString

/-- The adèlic diagonal fractal string $\mathcal{L}_{1/2} = \prod_p \mathcal{L}_p$ inside
`FiniteAdeleRing ℤ ℚ`. -/
def adelicHalfString : Set (FiniteAdeleRing ℤ ℚ) :=
  {x | ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (diagonalHalfString p.1).support}
/-- Definitional unfolding of `adelicHalfString`. -/
theorem adelicHalfString_def :
    adelicHalfString =
      {x | ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (diagonalHalfString p.1).support} := rfl
/-- Coordinatewise membership characterization for `adelicHalfString`. -/
@[simp, grind =] theorem mem_adelicHalfString_iff {x : FiniteAdeleRing ℤ ℚ} :
    x ∈ adelicHalfString ↔
      ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (diagonalHalfString p.1).support := Iff.rfl

/-- `adelicHalfString` is contained in `FiniteAdeleRing.integralAdeles ℤ ℚ`. -/
theorem adelicHalfString_subset_integralFiniteAdeles :
    adelicHalfString ⊆
      (FiniteAdeleRing.integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)) := fun _ hx ↦
  mem_integralAdeles_rat_iff.mpr fun p ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      support_digitSubsetString_subset_unitBall p.1 2 (diagonalDigitSet p.1)
        (nonempty_diagonalDigitSet p.1) (card_diagonalDigitSet_lt p.1) (hx p)

/-- Compact diagonal attractor inside `FiniteAdeleRing ℤ ℚ`. -/
def adelicHalfAttractor : Set (FiniteAdeleRing ℤ ℚ) :=
  {x ∈ FiniteAdeleRing.integralAdeles ℤ ℚ | ∀ p : Nat.Primes,
    ∃ z : ℤ_[p.1], (z : ℚ_[p.1]) = finiteAdeleCoord x p ∧
      z ∈ digitSubsetCompact p.1 2 (diagonalDigitSet p.1)}
/-- Definitional unfolding of `adelicHalfAttractor`. -/
theorem adelicHalfAttractor_def :
    adelicHalfAttractor =
      {x ∈ FiniteAdeleRing.integralAdeles ℤ ℚ | ∀ p : Nat.Primes,
        ∃ z : ℤ_[p.1], (z : ℚ_[p.1]) = finiteAdeleCoord x p ∧
          z ∈ digitSubsetCompact p.1 2 (diagonalDigitSet p.1)} := rfl
/-- Membership characterization for `adelicHalfAttractor`. -/
@[simp, grind =] theorem mem_adelicHalfAttractor_iff {x : FiniteAdeleRing ℤ ℚ} :
    x ∈ adelicHalfAttractor ↔
      x ∈ FiniteAdeleRing.integralAdeles ℤ ℚ ∧ ∀ p : Nat.Primes,
        ∃ z : ℤ_[p.1], (z : ℚ_[p.1]) = finiteAdeleCoord x p ∧
          z ∈ digitSubsetCompact p.1 2 (diagonalDigitSet p.1) := Iff.rfl

/-- Nonempty compact diagonal attractor in `AdelicIntSpace`. -/
noncomputable def adelicHalfNonemptyCompacts :
    TopologicalSpace.NonemptyCompacts AdelicIntSpace :=
  adelicDigitNonemptyCompacts (fun _ ↦ 2) (fun _ ↦ two_pos) (fun p ↦ diagonalDigitSet p.1)
    (fun p ↦ nonempty_diagonalDigitSet p.1)

/-- `adelicHalfNonemptyCompacts` maps onto `adelicHalfAttractor` under
`adelicIntSpaceHomeomorphIntegralFiniteAdeles`. -/
theorem image_adelicHalfNonemptyCompacts :
    (Subtype.val ∘ adelicIntSpaceHomeomorphIntegralFiniteAdeles) ''
        (adelicHalfNonemptyCompacts : Set AdelicIntSpace) = adelicHalfAttractor := by
  ext y; simp only [Set.mem_image, Function.comp_apply, adelicHalfNonemptyCompacts,
    coe_adelicDigitNonemptyCompacts, mem_adelicDigitCompact_iff, mem_adelicHalfAttractor_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(adelicIntSpaceHomeomorphIntegralFiniteAdeles x).2, fun p ↦ ⟨x.coord p, by simp, hx p⟩⟩
  · rintro ⟨hy_int, hy_coord⟩
    let x := adelicIntSpaceHomeomorphIntegralFiniteAdeles.symm ⟨y, hy_int⟩
    refine ⟨x, fun p ↦ ?_, congrArg Subtype.val
      (adelicIntSpaceHomeomorphIntegralFiniteAdeles.apply_symm_apply ⟨y, hy_int⟩)⟩
    obtain ⟨z, hz_eq, hz_mem⟩ := hy_coord p
    have hxc : (x.coord p : ℚ_[p.1]) = finiteAdeleCoord y p := by simp [x]
    rwa [Subtype.coe_injective (hxc.trans hz_eq.symm)]

/-- `adelicHalfAttractor` is compact in `FiniteAdeleRing ℤ ℚ`. -/
theorem isCompact_adelicHalfAttractor : IsCompact adelicHalfAttractor :=
  image_adelicHalfNonemptyCompacts ▸ adelicHalfNonemptyCompacts.isCompact.image
    (continuous_subtype_val.comp adelicIntSpaceHomeomorphIntegralFiniteAdeles.continuous)

/-- `adelicHalfAttractor` is nonempty. -/
theorem nonempty_adelicHalfAttractor : adelicHalfAttractor.Nonempty :=
  image_adelicHalfNonemptyCompacts ▸ adelicHalfNonemptyCompacts.nonempty.image _

/-- `adelicHalfString` and `adelicHalfAttractor` are disjoint in `FiniteAdeleRing ℤ ℚ`. -/
theorem disjoint_adelicHalfString_adelicHalfAttractor :
    Disjoint adelicHalfString adelicHalfAttractor := by
  rw [Set.disjoint_left]; intro x hxS hxA
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨z, hz_eq, hz_mem⟩ := hxA.2 p₂
  have hz_supp : z ∈ ((↑) : ℤ_[p₂.1] → ℚ_[p₂.1]) ⁻¹' (diagonalHalfString p₂.1).support := by
    change (z : ℚ_[p₂.1]) ∈ (diagonalHalfString p₂.1).support
    rw [hz_eq]; exact hxS p₂
  rw [diagonalHalfString_def, preimage_coe_support_digitSubsetString] at hz_supp
  exact hz_supp hz_mem

/-- `adelicHalfNonemptyCompacts` is the Banach fixed point of the diagonal adèlic Hutchinson
operator on `AdelicIntSpace`. -/
theorem fixedPoint_adelicHalfNonemptyCompacts :
    ContractingWith.fixedPoint
        (adelicHutchinsonOp (fun _ ↦ 2) (fun _ ↦ two_pos) (fun p ↦ diagonalDigitSet p.1)
          (fun p ↦ nonempty_diagonalDigitSet p.1))
        (contractingWith_adelicHutchinsonOp (fun _ ↦ 2) (fun _ ↦ two_pos)
          (fun p ↦ diagonalDigitSet p.1) (fun p ↦ nonempty_diagonalDigitSet p.1)) =
      adelicHalfNonemptyCompacts := fixedPoint_adelicHutchinsonOp _ _ _ _

/-- Coordinatewise self-similar union decomposition of `adelicHalfString` at every prime $p$. -/
theorem adelicHalfString_coord_decomp (x : FiniteAdeleRing ℤ ℚ) :
    x ∈ adelicHalfString ↔
      ∀ p : Nat.Primes, ∃ z : ℤ_[p.1], (z : ℚ_[p.1]) = finiteAdeleCoord x p ∧
        z ∈ (⋃ c : {c : Fin (p.1 ^ 2) // c ∉ diagonalDigitSet p.1},
              Metric.closedBall (c.1.1 : ℤ_[p.1]) ((p.1 : ℝ) ^ (-((2 : ℕ) : ℤ)))) ∪
            (⋃ s : diagonalDigitSet p.1,
              digitSubsetIFS p.1 2 (diagonalDigitSet p.1) s ''
                (((↑) : ℤ_[p.1] → ℚ_[p.1]) ⁻¹' (diagonalHalfString p.1).support)) := by
  rw [mem_adelicHalfString_iff]; refine forall_congr' fun p ↦ ?_
  have hpre : ((↑) : ℤ_[p.1] → ℚ_[p.1]) ⁻¹' (diagonalHalfString p.1).support =
      (⋃ c : {c : Fin (p.1 ^ 2) // c ∉ diagonalDigitSet p.1},
        Metric.closedBall (c.1.1 : ℤ_[p.1]) ((p.1 : ℝ) ^ (-((2 : ℕ) : ℤ)))) ∪
      (⋃ s : diagonalDigitSet p.1,
        digitSubsetIFS p.1 2 (diagonalDigitSet p.1) s ''
          (((↑) : ℤ_[p.1] → ℚ_[p.1]) ⁻¹' (diagonalHalfString p.1).support)) := by
    simpa only [← diagonalHalfString_def] using
      preimage_coe_support_digitSubsetString_eq_union p.1 2 (diagonalDigitSet p.1)
        (nonempty_diagonalDigitSet p.1) (card_diagonalDigitSet_lt p.1)
  refine ⟨fun hxp ↦ ?_, fun ⟨z, hz_eq, hz_mem⟩ ↦ ?_⟩
  · have hle : ‖finiteAdeleCoord x p‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        support_digitSubsetString_subset_unitBall p.1 2 (diagonalDigitSet p.1)
          (nonempty_diagonalDigitSet p.1) (card_diagonalDigitSet_lt p.1) hxp
    exact ⟨⟨finiteAdeleCoord x p, hle⟩, rfl, hpre ▸ hxp⟩
  · have hz_pre : z ∈ ((↑) : ℤ_[p.1] → ℚ_[p.1]) ⁻¹' (diagonalHalfString p.1).support :=
      hpre.symm ▸ hz_mem
    exact hz_eq ▸ hz_pre

/-- At $s = 1$, every local diagonal zeta factor $\frac{p^2 - p}{p^{2s} - p}$ equals $1$. -/
@[simp] theorem diagonalHalfZeta_one (p : Nat.Primes) :
    digitSubsetZeta p.1 2 p.1 1 = 1 := by
  rw [digitSubsetZeta_def, mul_one, Complex.cpow_natCast]
  have hp2 : (p.1 : ℝ) < (p.1 : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    nlinarith
  have hne : ((p.1 ^ 2 : ℂ) - (p.1 : ℂ)) ≠ 0 := by
    rw [show ((p.1 ^ 2 : ℂ) - (p.1 : ℂ)) = (((p.1 : ℝ) ^ 2 - (p.1 : ℝ) : ℝ) : ℂ) by
      push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp2.ne')
  exact div_self hne

/-- Unconditional convergence $\prod_p \zeta_{\mathcal{L}_p}(1) = 1$ at $s = 1$. -/
theorem hasProd_diagonalHalfZeta_one :
    HasProd (fun p : Nat.Primes ↦ digitSubsetZeta p.1 2 p.1 1) 1 := by
  simpa only [diagonalHalfZeta_one] using hasProd_one

/-- Evaluation $\prod'_p \zeta_{\mathcal{L}_p}(1) = 1$ at $s = 1$. -/
theorem tprod_diagonalHalfZeta_one :
    (∏' p : Nat.Primes, digitSubsetZeta p.1 2 p.1 1) = 1 :=
  hasProd_diagonalHalfZeta_one.tprod_eq

/-- The global infinite product $\prod_p \zeta_{\mathcal{L}_p}(s)$ converges to a nonzero complex
number if and only if $s = 1$. -/
theorem exists_ne_zero_hasProd_diagonalHalfZeta_iff (s : ℂ) :
    (∃ z : ℂ, z ≠ 0 ∧ HasProd (fun p : Nat.Primes ↦ digitSubsetZeta p.1 2 p.1 s) z) ↔ s = 1 := by
  refine ⟨fun ⟨z, hz_ne, hz⟩ ↦ ?_, fun hs ↦ hs ▸ ⟨1, one_ne_zero, hasProd_diagonalHalfZeta_one⟩⟩
  have hf1 := tendsto_cofinite_one_of_hasProd_ne_zero hz_ne hz
  have hinv : Tendsto (fun p : Nat.Primes ↦ (digitSubsetZeta p.1 2 p.1 s)⁻¹)
      Filter.cofinite (𝓝 1) := by simpa only [inv_one] using hf1.inv₀ one_ne_zero
  have h1m : Tendsto (fun p : Nat.Primes ↦ (1 : ℂ) - ((p.1 : ℂ))⁻¹) Filter.cofinite (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_prime_inv_zero
  have hprod := (hinv.mul h1m).add tendsto_prime_inv_zero; rw [mul_one, add_zero] at hprod
  have hcpow : Tendsto (fun p : Nat.Primes ↦ (p.1 : ℂ) ^ ((2 : ℂ) * (s - 1)))
      Filter.cofinite (𝓝 1) := by
    refine hprod.congr fun p ↦ ?_
    have hp_ne : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
    have hp2_lt : (p.1 : ℝ) < (p.1 : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
      nlinarith
    have hnum_ne : ((p.1 ^ 2 : ℂ) - (p.1 : ℂ)) ≠ 0 := by
      rw [show ((p.1 ^ 2 : ℂ) - (p.1 : ℂ)) = (((p.1 : ℝ) ^ 2 - (p.1 : ℝ) : ℝ) : ℂ) by
        push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hp2_lt.ne')
    have hpow_split : (p.1 : ℂ) ^ (((2 : ℕ) : ℂ) * s) =
        (p.1 : ℂ) ^ ((2 : ℂ) * (s - 1)) * (p.1 ^ 2 : ℂ) := by
      have hadd := natCast_cpow_add p.2.pos ((2 : ℂ) * (s - 1)) ((2 : ℕ) : ℂ)
      rw [Complex.cpow_natCast, show (2 : ℂ) * (s - 1) + ((2 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * s by
        push_cast; ring] at hadd
      exact hadd
    have h1m_eq : (1 : ℂ) - ((p.1 : ℂ))⁻¹ = ((p.1 ^ 2 : ℂ) - (p.1 : ℂ)) / (p.1 ^ 2 : ℂ) := by
      field_simp [hp_ne]
    rw [digitSubsetZeta_def, inv_div, hpow_split, h1m_eq, div_mul_div_cancel₀ hnum_ne]
    field_simp [hp_ne]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp (tendsto_prime_cpow_one_iff.mp hcpow)).resolve_left
    two_ne_zero)

/-- For $\mathrm{Re}(s) > 1$, the partial products of $\prod_p \zeta_{\mathcal{L}_p}(s)$ converge
to $0$. -/
theorem hasProd_diagonalHalfZeta_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ digitSubsetZeta p.1 2 p.1 s) 0 := by
  have _ : Infinite Nat.Primes := Nat.Primes.infinite
  refine hasProd_zero_of_tendsto_cofinite_zero ?_
  have ht1 : Tendsto (fun p : Nat.Primes ↦ (p.1 : ℂ) ^ ((2 : ℂ) - 2 * s))
      Filter.cofinite (𝓝 0) := tendsto_prime_cpow_zero_of_re_neg (by simp; linarith)
  have ht2 : Tendsto (fun p : Nat.Primes ↦ (p.1 : ℂ) ^ ((1 : ℂ) - 2 * s))
      Filter.cofinite (𝓝 0) := tendsto_prime_cpow_zero_of_re_neg (by simp; linarith)
  have hdiv := (ht1.sub ht2).div (tendsto_const_nhds.sub ht2) (by norm_num : (1 : ℂ) - 0 ≠ 0)
  rw [sub_zero, zero_div] at hdiv
  refine hdiv.congr fun p ↦ ?_
  change ((p.1 : ℂ) ^ ((2 : ℂ) - 2 * s) - (p.1 : ℂ) ^ ((1 : ℂ) - 2 * s)) /
    (1 - (p.1 : ℂ) ^ ((1 : ℂ) - 2 * s)) = digitSubsetZeta p.1 2 p.1 s
  rw [digitSubsetZeta_def]
  have hp_s_ne : (p.1 : ℂ) ^ (((2 : ℕ) : ℂ) * s) ≠ 0 := natCast_cpow_ne_zero p.2.pos _
  have h1 : (p.1 : ℂ) ^ ((2 : ℂ) - 2 * s) * (p.1 : ℂ) ^ (((2 : ℕ) : ℂ) * s) = (p.1 ^ 2 : ℂ) := by
    rw [← natCast_cpow_add p.2.pos, show (2 : ℂ) - 2 * s + ((2 : ℕ) : ℂ) * s = ((2 : ℕ) : ℂ) by
      push_cast; ring, Complex.cpow_natCast]
  have h2 : (p.1 : ℂ) ^ ((1 : ℂ) - 2 * s) * (p.1 : ℂ) ^ (((2 : ℕ) : ℂ) * s) = (p.1 : ℂ) := by
    rw [← natCast_cpow_add p.2.pos, show (1 : ℂ) - 2 * s + ((2 : ℕ) : ℂ) * s = 1 by
      push_cast; ring, Complex.cpow_one]
  rw [← mul_div_mul_right ((p.1 : ℂ) ^ ((2 : ℂ) - 2 * s) - (p.1 : ℂ) ^ ((1 : ℂ) - 2 * s))
    (1 - (p.1 : ℂ) ^ ((1 : ℂ) - 2 * s)) hp_s_ne, sub_mul, sub_mul, one_mul, h1, h2]

end AdelicHalfString

section AdelicCantor

/-- The adèlic Cantor string $\mathcal{CS}_{\mathbb{A}_0} = \prod_p \mathcal{CS}_p$ inside
`FiniteAdeleRing ℤ ℚ`. -/
def adelicCantorString : Set (FiniteAdeleRing ℤ ℚ) :=
  {x | ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (cantorString p.1).support}
/-- Definitional unfolding of `adelicCantorString`. -/
theorem adelicCantorString_def :
    adelicCantorString =
      {x | ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (cantorString p.1).support} := rfl
/-- Coordinatewise membership characterization for `adelicCantorString`. -/
@[simp, grind =] theorem mem_adelicCantorString_iff {x : FiniteAdeleRing ℤ ℚ} :
    x ∈ adelicCantorString ↔
      ∀ p : Nat.Primes, finiteAdeleCoord x p ∈ (cantorString p.1).support := Iff.rfl

/-- `adelicCantorString` is contained in `FiniteAdeleRing.integralAdeles ℤ ℚ`. -/
theorem adelicCantorString_subset_integralFiniteAdeles :
    adelicCantorString ⊆
      (FiniteAdeleRing.integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)) := fun _ hx ↦
  mem_integralAdeles_rat_iff.mpr fun p ↦ by
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      support_digitSubsetString_subset_unitBall p.1 1 (cantorDigitSet p.1)
        (nonempty_cantorDigitSet p.1) (card_cantorDigitSet_lt p.1) (hx p)

/-- The adèlic Cantor set $\mathcal{C}_{\mathbb{A}_0} = \prod_p \mathcal{C}_p$ inside
`FiniteAdeleRing ℤ ℚ`. -/
def adelicCantorSet : Set (FiniteAdeleRing ℤ ℚ) :=
  {x | ∀ p : Nat.Primes, ∃ z ∈ padicCantorSet p.1, (z : ℚ_[p.1]) = finiteAdeleCoord x p}
/-- Definitional unfolding of `adelicCantorSet`. -/
theorem adelicCantorSet_def :
    adelicCantorSet =
      {x | ∀ p : Nat.Primes, ∃ z ∈ padicCantorSet p.1, (z : ℚ_[p.1]) = finiteAdeleCoord x p} := rfl
/-- Membership characterization for `adelicCantorSet`. -/
@[simp, grind =] theorem mem_adelicCantorSet_iff {x : FiniteAdeleRing ℤ ℚ} :
    x ∈ adelicCantorSet ↔
      ∀ p : Nat.Primes, ∃ z ∈ padicCantorSet p.1, (z : ℚ_[p.1]) = finiteAdeleCoord x p := Iff.rfl

/-- `adelicCantorSet` is contained in `FiniteAdeleRing.integralAdeles ℤ ℚ`. -/
theorem adelicCantorSet_subset_integralFiniteAdeles :
    adelicCantorSet ⊆
      (FiniteAdeleRing.integralAdeles ℤ ℚ : Set (FiniteAdeleRing ℤ ℚ)) := fun _ hx ↦
  mem_integralAdeles_rat_iff.mpr fun p ↦ by
    obtain ⟨z, _, hz_eq⟩ := hx p; rw [← hz_eq]; exact PadicInt.norm_le_one z

/-- Nonempty compact adèlic Cantor set in `AdelicIntSpace`. -/
noncomputable def adelicCantorNonemptyCompacts :
    TopologicalSpace.NonemptyCompacts AdelicIntSpace :=
  adelicDigitNonemptyCompacts (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (fun p ↦ cantorDigitSet p.1)
    (fun p ↦ nonempty_cantorDigitSet p.1)
/-- Coercion of `adelicCantorNonemptyCompacts` to `Set AdelicIntSpace`. -/
@[simp, grind =] theorem coe_adelicCantorNonemptyCompacts :
    (adelicCantorNonemptyCompacts : Set AdelicIntSpace) =
      adelicDigitCompact (fun _ ↦ 1) (fun p ↦ cantorDigitSet p.1) := rfl

/-- `adelicCantorNonemptyCompacts` maps onto `adelicCantorSet` under
`adelicIntSpaceHomeomorphIntegralFiniteAdeles`. -/
theorem image_adelicCantorNonemptyCompacts :
    (Subtype.val ∘ adelicIntSpaceHomeomorphIntegralFiniteAdeles) ''
        (adelicCantorNonemptyCompacts : Set AdelicIntSpace) = adelicCantorSet := by
  ext y; simp only [Set.mem_image, Function.comp_apply, coe_adelicCantorNonemptyCompacts,
    mem_adelicDigitCompact_iff, mem_adelicCantorSet_iff, padicCantorSet_def]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩ p; exact ⟨x.coord p, hx p, by simp⟩
  · have hy_int : y ∈ FiniteAdeleRing.integralAdeles ℤ ℚ :=
      adelicCantorSet_subset_integralFiniteAdeles hy
    let x := adelicIntSpaceHomeomorphIntegralFiniteAdeles.symm ⟨y, hy_int⟩
    refine ⟨x, fun p ↦ ?_, congrArg Subtype.val
      (adelicIntSpaceHomeomorphIntegralFiniteAdeles.apply_symm_apply ⟨y, hy_int⟩)⟩
    obtain ⟨z, hz_mem, hz_eq⟩ := hy p
    have hxc : (x.coord p : ℚ_[p.1]) = finiteAdeleCoord y p := by simp [x]
    rwa [Subtype.coe_injective (hxc.trans hz_eq.symm)]

/-- `adelicCantorSet` is compact in `FiniteAdeleRing ℤ ℚ`. -/
theorem isCompact_adelicCantorSet : IsCompact adelicCantorSet :=
  image_adelicCantorNonemptyCompacts ▸ adelicCantorNonemptyCompacts.isCompact.image
    (continuous_subtype_val.comp adelicIntSpaceHomeomorphIntegralFiniteAdeles.continuous)

/-- `adelicCantorSet` is nonempty. -/
theorem nonempty_adelicCantorSet : adelicCantorSet.Nonempty :=
  image_adelicCantorNonemptyCompacts ▸ adelicCantorNonemptyCompacts.nonempty.image _

/-- `adelicCantorString` and `adelicCantorSet` are disjoint in `FiniteAdeleRing ℤ ℚ`. -/
theorem disjoint_adelicCantorString_adelicCantorSet :
    Disjoint adelicCantorString adelicCantorSet := by
  rw [Set.disjoint_left]; intro x hxS hxC
  let p₂ : Nat.Primes := ⟨2, Nat.prime_two⟩
  obtain ⟨z, hz_mem, hz_eq⟩ := hxC p₂
  have hz_supp : z ∈ ((↑) : ℤ_[p₂.1] → ℚ_[p₂.1]) ⁻¹' (cantorString p₂.1).support := by
    change (z : ℚ_[p₂.1]) ∈ (cantorString p₂.1).support
    rw [hz_eq]; exact hxS p₂
  rw [preimage_coe_support_cantorString] at hz_supp
  exact hz_supp hz_mem

/-- `adelicCantorNonemptyCompacts` is the unique fixed point of the even-digit adèlic Hutchinson
operator on `AdelicIntSpace`. -/
theorem fixedPoint_adelicCantorNonemptyCompacts :
    ContractingWith.fixedPoint
        (adelicHutchinsonOp (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (fun p ↦ cantorDigitSet p.1)
          (fun p ↦ nonempty_cantorDigitSet p.1))
        (contractingWith_adelicHutchinsonOp (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)
          (fun p ↦ cantorDigitSet p.1) (fun p ↦ nonempty_cantorDigitSet p.1)) =
      adelicCantorNonemptyCompacts := fixedPoint_adelicHutchinsonOp _ _ _ _

/-- Single-prime even-digit iterated function system union invariance on
`adelicCantorNonemptyCompacts` at every prime $p$. -/
theorem iUnion_image_adelicSinglePrimeIFS_cantor (p : Nat.Primes) :
    (⋃ s : cantorDigitSet p.1,
        adelicSinglePrimeIFS (fun _ ↦ 1) (fun q ↦ cantorDigitSet q.1) p s ''
          (adelicCantorNonemptyCompacts : Set AdelicIntSpace)) =
      (adelicCantorNonemptyCompacts : Set AdelicIntSpace) := by
  rw [coe_adelicCantorNonemptyCompacts]
  exact iUnion_image_adelicSinglePrimeIFS (fun _ ↦ 1) (fun q ↦ cantorDigitSet q.1) p

/-- Double union over all primes and even digits fixes `adelicCantorNonemptyCompacts`. -/
theorem iUnion₂_image_adelicSinglePrimeIFS_cantor :
    (⋃ (p : Nat.Primes) (s : cantorDigitSet p.1),
        adelicSinglePrimeIFS (fun _ ↦ 1) (fun q ↦ cantorDigitSet q.1) p s ''
          (adelicCantorNonemptyCompacts : Set AdelicIntSpace)) =
      (adelicCantorNonemptyCompacts : Set AdelicIntSpace) := by
  rw [coe_adelicCantorNonemptyCompacts]
  exact iUnion₂_image_adelicSinglePrimeIFS (fun _ ↦ 1) (fun q ↦ cantorDigitSet q.1)

/-- Coordinatewise self-similar union decomposition of `adelicCantorString` at every prime $p$. -/
theorem adelicCantorString_coord_decomp (x : FiniteAdeleRing ℤ ℚ) :
    x ∈ adelicCantorString ↔
      ∀ p : Nat.Primes, ∃ z : ℤ_[p.1], (z : ℚ_[p.1]) = finiteAdeleCoord x p ∧
        z ∈ (⋃ c : {c : Fin (p.1 ^ 1) // c ∉ cantorDigitSet p.1},
              Metric.closedBall (c.1.1 : ℤ_[p.1]) ((p.1 : ℝ) ^ (-((1 : ℕ) : ℤ)))) ∪
            (⋃ s : cantorDigitSet p.1,
              digitSubsetIFS p.1 1 (cantorDigitSet p.1) s ''
                (((↑) : ℤ_[p.1] → ℚ_[p.1]) ⁻¹' (cantorString p.1).support)) := by
  rw [mem_adelicCantorString_iff]; refine forall_congr' fun p ↦ ?_
  have hpre : ((↑) : ℤ_[p.1] → ℚ_[p.1]) ⁻¹' (cantorString p.1).support =
      (⋃ c : {c : Fin (p.1 ^ 1) // c ∉ cantorDigitSet p.1},
        Metric.closedBall (c.1.1 : ℤ_[p.1]) ((p.1 : ℝ) ^ (-((1 : ℕ) : ℤ)))) ∪
      (⋃ s : cantorDigitSet p.1,
        digitSubsetIFS p.1 1 (cantorDigitSet p.1) s ''
          (((↑) : ℤ_[p.1] → ℚ_[p.1]) ⁻¹' (cantorString p.1).support)) := by
    simpa only [← cantorString_def] using
      preimage_coe_support_digitSubsetString_eq_union p.1 1 (cantorDigitSet p.1)
        (nonempty_cantorDigitSet p.1) (card_cantorDigitSet_lt p.1)
  refine ⟨fun hxp ↦ ?_, fun ⟨z, hz_eq, hz_mem⟩ ↦ ?_⟩
  · have hle : ‖finiteAdeleCoord x p‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using
        support_digitSubsetString_subset_unitBall p.1 1 (cantorDigitSet p.1)
          (nonempty_cantorDigitSet p.1) (card_cantorDigitSet_lt p.1) hxp
    exact ⟨⟨finiteAdeleCoord x p, hle⟩, rfl, hpre ▸ hxp⟩
  · have hz_pre : z ∈ ((↑) : ℤ_[p.1] → ℚ_[p.1]) ⁻¹' (cantorString p.1).support :=
      hpre.symm ▸ hz_mem
    exact hz_eq ▸ hz_pre

/-- Complete self-similarity characterization of the adèlic Cantor set and adèlic Cantor string:
`adelicCantorNonemptyCompacts` is the unique compact nonempty fixed point of the
$(1 / 2)$-contractive even-digit adèlic Hutchinson operator, satisfies single-prime union
invariance at every prime, and `adelicCantorString` decomposes self-similarly at every prime. -/
theorem adelicCantor_selfSimilar :
    (∃! K : TopologicalSpace.NonemptyCompacts AdelicIntSpace,
      adelicHutchinsonOp (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (fun p ↦ cantorDigitSet p.1)
        (fun p ↦ nonempty_cantorDigitSet p.1) K = K) ∧
    adelicHutchinsonOp (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (fun p ↦ cantorDigitSet p.1)
        (fun p ↦ nonempty_cantorDigitSet p.1) adelicCantorNonemptyCompacts =
      adelicCantorNonemptyCompacts ∧
    (∀ p : Nat.Primes,
      (⋃ s : cantorDigitSet p.1,
          adelicSinglePrimeIFS (fun _ ↦ 1) (fun q ↦ cantorDigitSet q.1) p s ''
            (adelicCantorNonemptyCompacts : Set AdelicIntSpace)) =
        (adelicCantorNonemptyCompacts : Set AdelicIntSpace)) ∧
    ∀ x : FiniteAdeleRing ℤ ℚ, x ∈ adelicCantorString ↔
      ∀ p : Nat.Primes, ∃ z : ℤ_[p.1], (z : ℚ_[p.1]) = finiteAdeleCoord x p ∧
        z ∈ (⋃ c : {c : Fin (p.1 ^ 1) // c ∉ cantorDigitSet p.1},
              Metric.closedBall (c.1.1 : ℤ_[p.1]) ((p.1 : ℝ) ^ (-((1 : ℕ) : ℤ)))) ∪
            (⋃ s : cantorDigitSet p.1,
              digitSubsetIFS p.1 1 (cantorDigitSet p.1) s ''
                (((↑) : ℤ_[p.1] → ℚ_[p.1]) ⁻¹' (cantorString p.1).support)) :=
  ⟨existsUnique_fixedPoint_adelicHutchinsonOp _ _ _ _,
    adelicHutchinsonOp_adelicDigitNonemptyCompacts _ _ _ _,
    iUnion_image_adelicSinglePrimeIFS_cantor, adelicCantorString_coord_decomp⟩

end AdelicCantor

section AdelicCantorSmith

/-- The adèlic Cantor--Smith string
$\mathcal{CS}_{\mathbb{A}} = \mathcal{CS}_m \times \mathcal{CS}_{\mathbb{A}_0}$ inside
`AdeleRing ℤ ℚ` via `adeleRingEquivRealProd`. -/
noncomputable def adelicCantorSmithString (m : ℕ) : Set (AdeleRing ℤ ℚ) :=
  adeleRingEquivRealProd ⁻¹' (smithCantorString m ×ˢ adelicCantorString)
/-- Definitional unfolding of `adelicCantorSmithString`. -/
theorem adelicCantorSmithString_def (m : ℕ) :
    adelicCantorSmithString m =
      adeleRingEquivRealProd ⁻¹' (smithCantorString m ×ˢ adelicCantorString) := rfl
/-- Membership characterization for `adelicCantorSmithString`. -/
@[simp, grind =] theorem mem_adelicCantorSmithString_iff {m : ℕ} {x : AdeleRing ℤ ℚ} :
    x ∈ adelicCantorSmithString m ↔
      infiniteAdeleRealRingEquiv x.1 ∈ smithCantorString m ∧ x.2 ∈ adelicCantorString := Iff.rfl

/-- The adèlic Cantor--Smith compact set $\mathcal{C}_m \times \mathcal{C}_{\mathbb{A}_0}$ inside
`AdeleRing ℤ ℚ` via `adeleRingEquivRealProd`. -/
noncomputable def adelicCantorSmithSet (m : ℕ) : Set (AdeleRing ℤ ℚ) :=
  adeleRingEquivRealProd ⁻¹' (smithCantorSet m ×ˢ adelicCantorSet)
/-- Definitional unfolding of `adelicCantorSmithSet`. -/
theorem adelicCantorSmithSet_def (m : ℕ) :
    adelicCantorSmithSet m =
      adeleRingEquivRealProd ⁻¹' (smithCantorSet m ×ˢ adelicCantorSet) := rfl
/-- Membership characterization for `adelicCantorSmithSet`. -/
@[simp, grind =] theorem mem_adelicCantorSmithSet_iff {m : ℕ} {x : AdeleRing ℤ ℚ} :
    x ∈ adelicCantorSmithSet m ↔
      infiniteAdeleRealRingEquiv x.1 ∈ smithCantorSet m ∧ x.2 ∈ adelicCantorSet := Iff.rfl

/-- `adelicCantorSmithSet m` is compact in `AdeleRing ℤ ℚ`. -/
theorem isCompact_adelicCantorSmithSet (m : ℕ) : IsCompact (adelicCantorSmithSet m) := by
  have heq : adelicCantorSmithSet m =
      adeleHomeomorphRealProd.symm '' (smithCantorSet m ×ˢ adelicCantorSet) := by
    ext x; simp only [adelicCantorSmithSet_def, Set.mem_preimage, Set.mem_image]
    refine ⟨fun hx ↦ ⟨adeleRingEquivRealProd x, hx, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · exact adeleHomeomorphRealProd.symm_apply_apply x
    · rw [← hyx]; change adeleHomeomorphRealProd (adeleHomeomorphRealProd.symm y) ∈ _
      rwa [adeleHomeomorphRealProd.apply_symm_apply]
  rw [heq]
  exact ((isCompact_and_subset_smithCantorSet m).1.prod isCompact_adelicCantorSet).image
    adeleHomeomorphRealProd.symm.continuous

/-- For $m > 2$, `adelicCantorSmithSet m` is nonempty. -/
theorem nonempty_adelicCantorSmithSet {m : ℕ} (hm : 2 < m) :
    (adelicCantorSmithSet m).Nonempty := by
  obtain ⟨r, hr⟩ := (zero_and_one_mem_smithCantorSet hm).2.2
  obtain ⟨a, ha⟩ := nonempty_adelicCantorSet
  exact ⟨adeleRingEquivRealProd.symm (r, a), by
    simpa only [adelicCantorSmithSet_def, Set.mem_preimage, RingEquiv.apply_symm_apply] using
      ⟨hr, ha⟩⟩

/-- `adelicCantorSmithString m` and `adelicCantorSmithSet m` are disjoint in `AdeleRing ℤ ℚ`. -/
theorem disjoint_adelicCantorSmithString_set (m : ℕ) :
    Disjoint (adelicCantorSmithString m) (adelicCantorSmithSet m) := by
  rw [Set.disjoint_left]; exact fun _ hxS hxC ↦ hxS.1.2 hxC.1

/-- Combined archimedean--nonarchimedean product iterated function system branch on
$\mathbb{R} \times \mathrm{AdelicIntSpace}$ for the Cantor--Smith set. -/
noncomputable def adelicCantorSmithIFS (m : ℕ)
    (dσ : smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1))
    (rx : ℝ × AdelicIntSpace) : ℝ × AdelicIntSpace :=
  (smithCantorIFS m dσ.1 rx.1,
    adelicProductIFS (fun _ ↦ 1) (fun p ↦ cantorDigitSet p.1) dσ.2 rx.2)
/-- Definitional unfolding of `adelicCantorSmithIFS`. -/
theorem adelicCantorSmithIFS_def (m : ℕ)
    (dσ : smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1)) (rx : ℝ × AdelicIntSpace) :
    adelicCantorSmithIFS m dσ rx =
      (smithCantorIFS m dσ.1 rx.1,
        adelicProductIFS (fun _ ↦ 1) (fun p ↦ cantorDigitSet p.1) dσ.2 rx.2) := rfl
/-- Evaluation of `adelicCantorSmithIFS` on pairs. -/
@[simp, grind =] theorem adelicCantorSmithIFS_apply (m : ℕ)
    (dσ : smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1)) (r : ℝ) (x : AdelicIntSpace) :
    adelicCantorSmithIFS m dσ (r, x) =
      (smithCantorIFS m dσ.1 r,
        adelicProductIFS (fun _ ↦ 1) (fun p ↦ cantorDigitSet p.1) dσ.2 x) := rfl

/-- For $m > 2$, every branch of `adelicCantorSmithIFS m` is $(1 / 2)$-Lipschitz on
$\mathbb{R} \times \mathrm{AdelicIntSpace}$. -/
theorem lipschitzWith_adelicCantorSmithIFS {m : ℕ} (hm : 2 < m)
    (dσ : smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1)) :
    LipschitzWith (1 / 2) (adelicCantorSmithIFS m dσ) := by
  refine LipschitzWith.of_dist_le_mul fun rx₁ rx₂ ↦ ?_
  rw [Prod.dist_eq, Prod.dist_eq, adelicCantorSmithIFS_def, adelicCantorSmithIFS_def]
  have h1 : dist (smithCantorIFS m dσ.1 rx₁.1) (smithCantorIFS m dσ.1 rx₂.1) ≤
      (1 / 2 : ℝ) * dist rx₁.1 rx₂.1 := by
    rw [(isContractingSimilarity_smithCantorIFS (by omega : 1 < m) dσ.1).dist_eq, one_div]
    exact mul_le_mul_of_nonneg_right
      (inv_anti₀ two_pos (by exact_mod_cast hm.le : (2 : ℝ) ≤ (m : ℝ))) dist_nonneg
  have h2 : dist (adelicProductIFS (fun _ ↦ 1) (fun p ↦ cantorDigitSet p.1) dσ.2 rx₁.2)
      (adelicProductIFS (fun _ ↦ 1) (fun p ↦ cantorDigitSet p.1) dσ.2 rx₂.2) ≤
      (1 / 2 : ℝ) * dist rx₁.2 rx₂.2 := by
    simpa using (lipschitzWith_adelicProductIFS (fun _ ↦ 1) (fun _ ↦ Nat.one_pos)
      (fun p ↦ cantorDigitSet p.1) dσ.2).dist_le_mul rx₁.2 rx₂.2
  refine (max_le_max h1 h2).trans_eq ?_
  push_cast; exact (mul_max_of_nonneg _ _ (by positivity)).symm

/-- Joint continuity of `adelicCantorSmithIFS m` on the product of its compact branch space and
$\mathbb{R} \times \mathrm{AdelicIntSpace}$. -/
theorem continuous_uncurry_adelicCantorSmithIFS (m : ℕ) :
    Continuous (fun q : (smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1)) ×
        (ℝ × AdelicIntSpace) ↦ adelicCantorSmithIFS m q.1 q.2) := by
  have h1 : Continuous (fun q : (smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1)) ×
      (ℝ × AdelicIntSpace) ↦ ((q.1.1.1.1 : ℝ) + q.2.1) / (m : ℝ)) :=
    ((continuous_of_discreteTopology (f := fun d : smithDigit m ↦ (d.1.1 : ℝ)).comp
      (continuous_fst.comp continuous_fst)).add
        (continuous_fst.comp continuous_snd)).div_const (m : ℝ)
  have hpair : Continuous (fun q : (smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1)) ×
      (ℝ × AdelicIntSpace) ↦ (q.1.2, q.2.2)) :=
    (continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
  have h2 := (continuous_uncurry_adelicProductIFS (fun _ ↦ 1) (fun p ↦ cantorDigitSet p.1)).comp
    hpair
  exact h1.prodMk h2

/-- Combined Hutchinson operator on `TopologicalSpace.NonemptyCompacts (ℝ × AdelicIntSpace)` for
the adèlic Cantor--Smith iterated function system when $m > 2$. -/
noncomputable def adelicCantorSmithHutchinsonOp {m : ℕ} (hm : 2 < m)
    (B : TopologicalSpace.NonemptyCompacts (ℝ × AdelicIntSpace)) :
    TopologicalSpace.NonemptyCompacts (ℝ × AdelicIntSpace) where
  carrier := ⋃ dσ : smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1),
    adelicCantorSmithIFS m dσ '' (B : Set (ℝ × AdelicIntSpace))
  isCompact' := by
    have : Finite (smithDigit m) := Subtype.finite
    have heq : (⋃ dσ : smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1),
        adelicCantorSmithIFS m dσ '' (B : Set (ℝ × AdelicIntSpace))) =
        (fun q : (smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1)) ×
          (ℝ × AdelicIntSpace) ↦ adelicCantorSmithIFS m q.1 q.2) ''
            (Set.univ ×ˢ (B : Set (ℝ × AdelicIntSpace))) := by ext y; simp [Set.mem_image]
    rw [heq]
    exact (isCompact_univ.prod B.isCompact).image (continuous_uncurry_adelicCantorSmithIFS m)
  nonempty' :=
    let d₀ : smithDigit m := ⟨⟨0, by omega⟩, Nat.zero_ne_one⟩
    let ⟨σ₀⟩ := nonempty_adelicBranchSpace (fun _ ↦ 1) (fun p ↦ cantorDigitSet p.1)
      (fun p ↦ nonempty_cantorDigitSet p.1)
    (B.nonempty.image (adelicCantorSmithIFS m (d₀, σ₀))).mono (Set.subset_iUnion _ (d₀, σ₀))
/-- Definitional unfolding of the carrier of `adelicCantorSmithHutchinsonOp`. -/
theorem adelicCantorSmithHutchinsonOp_def {m : ℕ} (hm : 2 < m)
    (B : TopologicalSpace.NonemptyCompacts (ℝ × AdelicIntSpace)) :
    (adelicCantorSmithHutchinsonOp hm B : Set (ℝ × AdelicIntSpace)) =
      ⋃ dσ : smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1),
        adelicCantorSmithIFS m dσ '' (B : Set (ℝ × AdelicIntSpace)) := rfl
/-- Coercion of `adelicCantorSmithHutchinsonOp` to `Set (ℝ × AdelicIntSpace)`. -/
@[simp, grind =] theorem coe_adelicCantorSmithHutchinsonOp {m : ℕ} (hm : 2 < m)
    (B : TopologicalSpace.NonemptyCompacts (ℝ × AdelicIntSpace)) :
    (adelicCantorSmithHutchinsonOp hm B : Set (ℝ × AdelicIntSpace)) =
      ⋃ dσ : smithDigit m × (∀ p : Nat.Primes, cantorDigitSet p.1),
        adelicCantorSmithIFS m dσ '' (B : Set (ℝ × AdelicIntSpace)) := rfl

/-- For $m > 2$, `adelicCantorSmithHutchinsonOp hm` is a strict $(1 / 2)$-contraction on
`TopologicalSpace.NonemptyCompacts (ℝ × AdelicIntSpace)`. -/
theorem contractingWith_adelicCantorSmithHutchinsonOp {m : ℕ} (hm : 2 < m) :
    ContractingWith (1 / 2) (adelicCantorSmithHutchinsonOp hm) := by
  refine ⟨by norm_num, fun A B ↦ ?_⟩
  rw [TopologicalSpace.NonemptyCompacts.edist_eq, coe_adelicCantorSmithHutchinsonOp,
    coe_adelicCantorSmithHutchinsonOp]
  exact Metric.hausdorffEDist_iUnion_le.trans <| iSup_le fun dσ ↦
    (lipschitzWith_adelicCantorSmithIFS hm dσ).hausdorffEDist_image_le A.nonempty B.nonempty

/-- The Cantor--Smith product compactum $\mathcal{C}_m \times \mathcal{C}_{\mathbb{A}_0}$ bundled
in `TopologicalSpace.NonemptyCompacts (ℝ × AdelicIntSpace)` for $m > 2$. -/
noncomputable def adelicCantorSmithNonemptyCompacts {m : ℕ} (hm : 2 < m) :
    TopologicalSpace.NonemptyCompacts (ℝ × AdelicIntSpace) where
  carrier := smithCantorSet m ×ˢ (adelicCantorNonemptyCompacts : Set AdelicIntSpace)
  isCompact' := (isCompact_and_subset_smithCantorSet m).1.prod
    adelicCantorNonemptyCompacts.isCompact
  nonempty' := (zero_and_one_mem_smithCantorSet hm).2.2.prod adelicCantorNonemptyCompacts.nonempty
/-- Coercion of `adelicCantorSmithNonemptyCompacts` to `Set (ℝ × AdelicIntSpace)`. -/
@[simp, grind =] theorem coe_adelicCantorSmithNonemptyCompacts {m : ℕ} (hm : 2 < m) :
    (adelicCantorSmithNonemptyCompacts hm : Set (ℝ × AdelicIntSpace)) =
      smithCantorSet m ×ˢ (adelicCantorNonemptyCompacts : Set AdelicIntSpace) := rfl

/-- `adelicCantorSmithNonemptyCompacts hm` maps onto `adelicCantorSmithSet m` under the canonical
embedding into `AdeleRing ℤ ℚ`. -/
theorem image_adelicCantorSmithNonemptyCompacts {m : ℕ} (hm : 2 < m) :
    (fun rx : ℝ × AdelicIntSpace ↦ adeleRingEquivRealProd.symm
        (rx.1, (adelicIntSpaceHomeomorphIntegralFiniteAdeles rx.2 : FiniteAdeleRing ℤ ℚ))) ''
      (adelicCantorSmithNonemptyCompacts hm : Set (ℝ × AdelicIntSpace)) =
    adelicCantorSmithSet m := by
  rw [coe_adelicCantorSmithNonemptyCompacts, adelicCantorSmithSet_def,
    ← image_adelicCantorNonemptyCompacts]
  ext x; simp only [Set.mem_image, Prod.exists, Set.mem_prod, Function.comp_apply,
    Set.mem_preimage]
  constructor
  · rintro ⟨r, z, ⟨hr, hz⟩, rfl⟩
    simpa only [RingEquiv.apply_symm_apply] using ⟨hr, z, hz, rfl⟩
  · rintro ⟨hr, z, hz, hzx⟩
    refine ⟨(adeleRingEquivRealProd x).1, z, ⟨hr, hz⟩, ?_⟩
    rw [hzx]; exact adeleRingEquivRealProd.symm_apply_apply x

/-- `adelicCantorSmithNonemptyCompacts hm` is invariant under `adelicCantorSmithHutchinsonOp hm`. -/
@[simp] theorem adelicCantorSmithHutchinsonOp_fixed {m : ℕ} (hm : 2 < m) :
    adelicCantorSmithHutchinsonOp hm (adelicCantorSmithNonemptyCompacts hm) =
      adelicCantorSmithNonemptyCompacts hm := by
  apply TopologicalSpace.NonemptyCompacts.ext
  rw [coe_adelicCantorSmithHutchinsonOp, coe_adelicCantorSmithNonemptyCompacts]
  have hcantor : (⋃ σ : (∀ p : Nat.Primes, cantorDigitSet p.1),
      adelicProductIFS (fun _ ↦ 1) (fun p ↦ cantorDigitSet p.1) σ ''
        (adelicCantorNonemptyCompacts : Set AdelicIntSpace)) =
      (adelicCantorNonemptyCompacts : Set AdelicIntSpace) :=
    congrArg SetLike.coe (adelicHutchinsonOp_adelicDigitNonemptyCompacts (fun _ ↦ 1)
      (fun _ ↦ Nat.one_pos) (fun p ↦ cantorDigitSet p.1) (fun p ↦ nonempty_cantorDigitSet p.1))
  ext ⟨r, x⟩
  simp only [Set.mem_iUnion, Set.mem_image, Prod.exists, adelicCantorSmithIFS_apply, Prod.mk.injEq,
    Set.mem_prod]
  constructor
  · rintro ⟨d, σ, r₀, x₀, ⟨hr₀, hx₀⟩, rfl, rfl⟩
    exact ⟨iUnion_image_smithCantorIFS (by omega : 0 < m) ▸ Set.mem_iUnion.mpr ⟨d, r₀, hr₀, rfl⟩,
      hcantor ▸ Set.mem_iUnion.mpr ⟨σ, x₀, hx₀, rfl⟩⟩
  · rintro ⟨hr, hx⟩
    rw [← iUnion_image_smithCantorIFS (by omega : 0 < m)] at hr; rw [← hcantor] at hx
    obtain ⟨d, r₀, hr₀, rfl⟩ := Set.mem_iUnion.mp hr
    obtain ⟨σ, x₀, hx₀, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨d, σ, r₀, x₀, ⟨hr₀, hx₀⟩, rfl, rfl⟩

/-- For $m > 2$, the unique Banach fixed point of `adelicCantorSmithHutchinsonOp hm` is
`adelicCantorSmithNonemptyCompacts hm`. -/
theorem fixedPoint_adelicCantorSmithHutchinsonOp {m : ℕ} (hm : 2 < m) :
    ContractingWith.fixedPoint (adelicCantorSmithHutchinsonOp hm)
        (contractingWith_adelicCantorSmithHutchinsonOp hm) =
      adelicCantorSmithNonemptyCompacts hm :=
  (ContractingWith.fixedPoint_unique (contractingWith_adelicCantorSmithHutchinsonOp hm)
    (adelicCantorSmithHutchinsonOp_fixed hm)).symm

/-- Existence and uniqueness of a nonempty compact subset of $\mathbb{R} \times
\mathrm{AdelicIntSpace}$ fixed by `adelicCantorSmithHutchinsonOp hm`. -/
theorem existsUnique_fixedPoint_adelicCantorSmithHutchinsonOp {m : ℕ} (hm : 2 < m) :
    ∃! K : TopologicalSpace.NonemptyCompacts (ℝ × AdelicIntSpace),
      adelicCantorSmithHutchinsonOp hm K = K :=
  ⟨adelicCantorSmithNonemptyCompacts hm, adelicCantorSmithHutchinsonOp_fixed hm,
    fun _ hK ↦ (ContractingWith.fixedPoint_unique
      (contractingWith_adelicCantorSmithHutchinsonOp hm) hK).trans
        (fixedPoint_adelicCantorSmithHutchinsonOp hm)⟩

/-- Local odd-prime Cantor zeta factor $\frac{p - 1}{2p^s - p - 1}$ for $p > 2$. -/
noncomputable def oddPrimeCantorZetaFactor (p : {p : Nat.Primes // 2 < p.1}) (s : ℂ) : ℂ :=
  ((p.1.1 : ℂ) - 1) / (2 * (p.1.1 : ℂ) ^ s - (p.1.1 : ℂ) - 1)
/-- Definitional unfolding of `oddPrimeCantorZetaFactor`. -/
theorem oddPrimeCantorZetaFactor_def (p : {p : Nat.Primes // 2 < p.1}) (s : ℂ) :
    oddPrimeCantorZetaFactor p s =
      ((p.1.1 : ℂ) - 1) / (2 * (p.1.1 : ℂ) ^ s - (p.1.1 : ℂ) - 1) := rfl

/-- Exact agreement between `oddPrimeCantorZetaFactor p s` and
`digitSubsetZeta p.1.1 1 (cantorDigitSet p.1.1).card s` for every odd prime $p > 2$. -/
theorem oddPrimeCantorZetaFactor_eq_digitSubsetZeta (p : {p : Nat.Primes // 2 < p.1}) (s : ℂ) :
    oddPrimeCantorZetaFactor p s = digitSubsetZeta p.1.1 1 (cantorDigitSet p.1.1).card s := by
  have hodd : Odd p.1.1 := p.1.2.odd_of_ne_two (by omega)
  have hcard : ((cantorDigitSet p.1.1).card : ℂ) = ((p.1.1 : ℂ) + 1) / 2 := by
    rw [card_cantorDigitSet_of_two_lt p.1.1 p.2]
    rcases hodd with ⟨k, hk⟩; have hdiv : (p.1.1 + 1) / 2 = k + 1 := by omega
    rw [hdiv, hk]; push_cast; ring
  rw [oddPrimeCantorZetaFactor_def, digitSubsetZeta_def, hcard]
  simp only [pow_one, Nat.cast_one, one_mul]
  rw [← mul_div_mul_right ((p.1.1 : ℂ) - ((p.1.1 : ℂ) + 1) / 2)
    ((p.1.1 : ℂ) ^ s - ((p.1.1 : ℂ) + 1) / 2) (two_ne_zero : (2 : ℂ) ≠ 0)]
  congr 1 <;> ring

/-- At $p = 2$, $\frac{1}{2^s - 1}$ agrees with `digitSubsetZeta 2 1 (cantorDigitSet 2).card s`. -/
theorem two_cantorZetaFactor_eq_digitSubsetZeta (s : ℂ) :
    (1 : ℂ) / ((2 : ℂ) ^ s - 1) = digitSubsetZeta 2 1 (cantorDigitSet 2).card s := by
  rw [digitSubsetZeta_def, card_cantorDigitSet_two]; norm_num

/-- At $s = 1$, Smith's Cantor zeta function `smithCantorZeta m` evaluates to $1$. -/
@[simp] theorem smithCantorZeta_one (m : ℕ) : smithCantorZeta m 1 = 1 := by
  simp [smithCantorZeta_def]

/-- At $s = 1$, every odd-prime Cantor zeta factor `oddPrimeCantorZetaFactor p` evaluates to $1$. -/
@[simp] theorem oddPrimeCantorZetaFactor_one (p : {p : Nat.Primes // 2 < p.1}) :
    oddPrimeCantorZetaFactor p 1 = 1 := by
  rw [oddPrimeCantorZetaFactor_def, Complex.cpow_one,
    show 2 * (p.1.1 : ℂ) - (p.1.1 : ℂ) - 1 = (p.1.1 : ℂ) - 1 by ring]
  have hp2 : (2 : ℝ) < (p.1.1 : ℝ) := by exact_mod_cast p.2
  have hne : ((p.1.1 : ℂ) - 1) ≠ 0 := by
    rw [show ((p.1.1 : ℂ) - 1) = (((p.1.1 : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))
  exact div_self hne

/-- Unconditional convergence $\prod_{p > 2} \frac{p - 1}{2p - p - 1} = 1$ at $s = 1$. -/
theorem hasProd_oddPrimeCantorZetaFactor_one :
    HasProd (fun p : {p : Nat.Primes // 2 < p.1} ↦ oddPrimeCantorZetaFactor p 1) 1 := by
  simpa only [oddPrimeCantorZetaFactor_one] using hasProd_one

/-- Evaluation $\prod'_{p > 2} \mathrm{oddPrimeCantorZetaFactor}\,p\,1 = 1$. -/
theorem tprod_oddPrimeCantorZetaFactor_one :
    (∏' p : {p : Nat.Primes // 2 < p.1}, oddPrimeCantorZetaFactor p 1) = 1 :=
  hasProd_oddPrimeCantorZetaFactor_one.tprod_eq

/-- Evaluation of the full adèlic Cantor--Smith zeta product at $s = 1$. -/
theorem adelicCantorSmithZeta_eval_one (m : ℕ) :
    smithCantorZeta m 1 * ((1 : ℂ) / ((2 : ℂ) ^ (1 : ℂ) - 1)) *
        (∏' p : {p : Nat.Primes // 2 < p.1}, oddPrimeCantorZetaFactor p 1) = 1 := by
  rw [smithCantorZeta_one, tprod_oddPrimeCantorZetaFactor_one]; norm_num

private lemma infinite_oddPrimes : Infinite {p : Nat.Primes // 2 < p.1} := by
  rw [← infinite_univ_iff]; intro hfin
  refine Nat.Primes.infinite.not_finite (finite_univ_iff.mp
    (((hfin.image Subtype.val).insert ⟨2, Nat.prime_two⟩).subset fun p _ ↦ ?_))
  rcases eq_or_lt_of_le p.2.two_le with heq | hlt
  · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext heq.symm))
  · exact Set.mem_insert_iff.mpr (Or.inr ⟨⟨p, hlt⟩, mem_univ _, rfl⟩)

private lemma tendsto_cofinite_oddPrimes_iff {α : Type*} {f : Nat.Primes → α} {l : Filter α} :
    Tendsto (fun q : {p : Nat.Primes // 2 < p.1} ↦ f q.1) Filter.cofinite l ↔
      Tendsto f Filter.cofinite l := by
  refine ⟨fun h U hU ↦ ?_, fun h ↦ h.comp Subtype.val_injective.tendsto_cofinite⟩
  have hfin : {q : {p : Nat.Primes // 2 < p.1} | f q.1 ∉ U}.Finite :=
    Filter.eventually_cofinite.mp (h hU)
  refine Filter.eventually_cofinite.mpr
    (((hfin.image Subtype.val).insert ⟨2, Nat.prime_two⟩).subset fun p hp ↦ ?_)
  rcases eq_or_lt_of_le p.2.two_le with heq | hlt
  · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext heq.symm))
  · exact Set.mem_insert_iff.mpr (Or.inr ⟨⟨p, hlt⟩, hp, rfl⟩)

private lemma eq_one_of_tendsto_oddPrimeCantorZetaFactor {s : ℂ}
    (hf : Tendsto (fun p : {p : Nat.Primes // 2 < p.1} ↦ oddPrimeCantorZetaFactor p s)
      Filter.cofinite (𝓝 1)) : s = 1 := by
  let g : Nat.Primes → ℂ := fun p ↦ ((p.1 : ℂ) - 1) / (2 * (p.1 : ℂ) ^ s - (p.1 : ℂ) - 1)
  have hall : Tendsto g Filter.cofinite (𝓝 1) :=
    (tendsto_cofinite_oddPrimes_iff (f := g)).mp hf
  have hinv : Tendsto (fun p : Nat.Primes ↦ (g p)⁻¹) Filter.cofinite (𝓝 1) := by
    simpa only [inv_one] using hall.inv₀ one_ne_zero
  have h1m : Tendsto (fun p : Nat.Primes ↦ (1 : ℂ) - ((p.1 : ℂ))⁻¹) Filter.cofinite (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_prime_inv_zero
  have h1p : Tendsto (fun p : Nat.Primes ↦ (1 : ℂ) + ((p.1 : ℂ))⁻¹) Filter.cofinite (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_prime_inv_zero
  have h2cpow := ((hinv.mul h1m).add h1p).const_mul ((2 : ℂ)⁻¹)
  rw [mul_one, show ((1 : ℂ) + 1) = 2 by norm_num, inv_mul_cancel₀ two_ne_zero] at h2cpow
  have hcpow : Tendsto (fun p : Nat.Primes ↦ (p.1 : ℂ) ^ (s - 1)) Filter.cofinite (𝓝 1) := by
    refine h2cpow.congr fun p ↦ ?_
    have hp_ne : (p.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by exact_mod_cast p.2.one_lt
    have hp1_ne : ((p.1 : ℂ) - 1) ≠ 0 := by
      rw [show ((p.1 : ℂ) - 1) = (((p.1 : ℝ) - 1 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))
    have hpow_split : (p.1 : ℂ) ^ s = (p.1 : ℂ) ^ (s - 1) * (p.1 : ℂ) := by
      have hadd := natCast_cpow_add p.2.pos (s - 1) 1
      rwa [sub_add_cancel, Complex.cpow_one] at hadd
    have h1m_eq : (1 : ℂ) - ((p.1 : ℂ))⁻¹ = ((p.1 : ℂ) - 1) / (p.1 : ℂ) := by field_simp [hp_ne]
    dsimp only [g]
    rw [inv_div, hpow_split, h1m_eq, div_mul_div_cancel₀ hp1_ne]
    field_simp [hp_ne]; ring
  exact sub_eq_zero.mp (tendsto_prime_cpow_one_iff.mp hcpow)

/-- The odd-prime Cantor zeta product $\prod_{p > 2} \frac{p - 1}{2p^s - p - 1}$ converges to a
nonzero complex number if and only if $s = 1$. -/
theorem exists_ne_zero_hasProd_oddPrimeCantorZetaFactor_iff (s : ℂ) :
    (∃ z : ℂ, z ≠ 0 ∧
      HasProd (fun p : {p : Nat.Primes // 2 < p.1} ↦ oddPrimeCantorZetaFactor p s) z) ↔
      s = 1 :=
  ⟨fun ⟨_, hz_ne, hz⟩ ↦
    eq_one_of_tendsto_oddPrimeCantorZetaFactor (tendsto_cofinite_one_of_hasProd_ne_zero hz_ne hz),
    fun hs ↦ hs ▸ ⟨1, one_ne_zero, hasProd_oddPrimeCantorZetaFactor_one⟩⟩

/-- At $s = 1$, every local Cantor zeta factor `digitSubsetZeta p.1 1 (cantorDigitSet p.1).card 1`
equals $1$. -/
@[simp] theorem cantorZeta_one (p : Nat.Primes) :
    digitSubsetZeta p.1 1 (cantorDigitSet p.1).card 1 = 1 := by
  rw [digitSubsetZeta_def]; simp only [pow_one, Nat.cast_one, one_mul, Complex.cpow_one]
  have h : (cantorDigitSet p.1).card < p.1 := by
    simpa only [pow_one] using card_cantorDigitSet_lt p.1
  have hlt : ((cantorDigitSet p.1).card : ℝ) < (p.1 : ℝ) := by exact_mod_cast h
  have hne : ((p.1 : ℂ) - ((cantorDigitSet p.1).card : ℂ)) ≠ 0 := by
    rw [show ((p.1 : ℂ) - ((cantorDigitSet p.1).card : ℂ)) =
      (((p.1 : ℝ) - ((cantorDigitSet p.1).card : ℝ) : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))
  exact div_self hne

/-- The full adèlic Cantor zeta product $\prod_p \zeta_{\mathcal{CS}_p}(s)$ converges to a nonzero
complex number if and only if $s = 1$. -/
theorem exists_ne_zero_hasProd_cantorZeta_iff (s : ℂ) :
    (∃ z : ℂ, z ≠ 0 ∧
      HasProd (fun p : Nat.Primes ↦ digitSubsetZeta p.1 1 (cantorDigitSet p.1).card s) z) ↔
      s = 1 := by
  refine ⟨fun ⟨_, hz_ne, hz⟩ ↦ ?_,
    fun hs ↦ hs ▸ ⟨1, one_ne_zero, by simpa only [cantorZeta_one] using hasProd_one⟩⟩
  have hf := tendsto_cofinite_oddPrimes_iff
    (f := fun p : Nat.Primes ↦ digitSubsetZeta p.1 1 (cantorDigitSet p.1).card s).mpr
    (tendsto_cofinite_one_of_hasProd_ne_zero hz_ne hz)
  exact eq_one_of_tendsto_oddPrimeCantorZetaFactor
    (hf.congr fun q ↦ (oddPrimeCantorZetaFactor_eq_digitSubsetZeta q s).symm)

/-- For $m > 2$ and any $s \in \mathbb{C}$, the adèlic Cantor--Smith zeta product has nonzero
archimedean, $2$-adic, and convergent odd-prime infinite-product factors if and only if $s = 1$. -/
theorem exists_ne_zero_hasProd_adelicCantorSmithZeta_iff {m : ℕ} (_hm : 2 < m) (s : ℂ) :
    (∃ z : ℂ, z ≠ 0 ∧ smithCantorZeta m s ≠ 0 ∧ ((1 : ℂ) / ((2 : ℂ) ^ s - 1)) ≠ 0 ∧
      HasProd (fun p : {p : Nat.Primes // 2 < p.1} ↦ oddPrimeCantorZetaFactor p s) z) ↔
      s = 1 := by
  refine ⟨fun ⟨z, hz, _, _, hp⟩ ↦
    (exists_ne_zero_hasProd_oddPrimeCantorZetaFactor_iff s).mp ⟨z, hz, hp⟩, fun hs ↦ ?_⟩
  subst hs; exact ⟨1, one_ne_zero, by simp, by norm_num, hasProd_oddPrimeCantorZetaFactor_one⟩

private lemma tendsto_oddPrimeCantorZetaFactor_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun p : {p : Nat.Primes // 2 < p.1} ↦ oddPrimeCantorZetaFactor p s)
      Filter.cofinite (𝓝 0) := by
  let g : Nat.Primes → ℂ := fun p ↦ ((p.1 : ℂ) - 1) / (2 * (p.1 : ℂ) ^ s - (p.1 : ℂ) - 1)
  refine (tendsto_cofinite_oddPrimes_iff (f := g)).mpr ?_
  have ht1 : Tendsto (fun p : Nat.Primes ↦ (p.1 : ℂ) ^ ((1 : ℂ) - s)) Filter.cofinite (𝓝 0) :=
    tendsto_prime_cpow_zero_of_re_neg (by simp; linarith)
  have ht2 : Tendsto (fun p : Nat.Primes ↦ (p.1 : ℂ) ^ (-s)) Filter.cofinite (𝓝 0) :=
    tendsto_prime_cpow_zero_of_re_neg (by simp; linarith)
  have hdiv := (ht1.sub ht2).div ((tendsto_const_nhds.sub ht1).sub ht2)
    (by norm_num : (2 : ℂ) - 0 - 0 ≠ 0)
  rw [sub_zero, zero_div] at hdiv
  refine hdiv.congr fun p ↦ ?_
  change ((p.1 : ℂ) ^ ((1 : ℂ) - s) - (p.1 : ℂ) ^ (-s)) /
    (2 - (p.1 : ℂ) ^ ((1 : ℂ) - s) - (p.1 : ℂ) ^ (-s)) = g p
  dsimp only [g]
  have hp_s_ne : (p.1 : ℂ) ^ s ≠ 0 := natCast_cpow_ne_zero p.2.pos s
  have h1 : (p.1 : ℂ) ^ ((1 : ℂ) - s) * (p.1 : ℂ) ^ s = (p.1 : ℂ) := by
    rw [← natCast_cpow_add p.2.pos, show (1 : ℂ) - s + s = 1 by ring, Complex.cpow_one]
  have h2 : (p.1 : ℂ) ^ (-s) * (p.1 : ℂ) ^ s = 1 := by
    rw [← natCast_cpow_add p.2.pos, neg_add_cancel, Complex.cpow_zero]
  rw [← mul_div_mul_right ((p.1 : ℂ) ^ ((1 : ℂ) - s) - (p.1 : ℂ) ^ (-s))
    (2 - (p.1 : ℂ) ^ ((1 : ℂ) - s) - (p.1 : ℂ) ^ (-s)) hp_s_ne,
    sub_mul, sub_mul, sub_mul, h1, h2]

/-- For $\mathrm{Re}(s) > 1$, the odd-prime Cantor zeta partial products converge to $0$. -/
theorem hasProd_oddPrimeCantorZetaFactor_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : {p : Nat.Primes // 2 < p.1} ↦ oddPrimeCantorZetaFactor p s) 0 := by
  have _ : Infinite {p : Nat.Primes // 2 < p.1} := infinite_oddPrimes
  exact hasProd_zero_of_tendsto_cofinite_zero
    (tendsto_oddPrimeCantorZetaFactor_zero_of_one_lt_re hs)

/-- For $\mathrm{Re}(s) > 1$, the full adèlic Cantor zeta product over `Nat.Primes` has partial
products converging to $0$. -/
theorem hasProd_cantorZeta_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ digitSubsetZeta p.1 1 (cantorDigitSet p.1).card s) 0 := by
  have _ : Infinite Nat.Primes := Nat.Primes.infinite
  refine hasProd_zero_of_tendsto_cofinite_zero ?_
  rw [← tendsto_cofinite_oddPrimes_iff
    (f := fun p : Nat.Primes ↦ digitSubsetZeta p.1 1 (cantorDigitSet p.1).card s)]
  exact (tendsto_oddPrimeCantorZetaFactor_zero_of_one_lt_re hs).congr fun q ↦
    oddPrimeCantorZetaFactor_eq_digitSubsetZeta q s

end AdelicCantorSmith

end Papers.arxiv_2012_11535
