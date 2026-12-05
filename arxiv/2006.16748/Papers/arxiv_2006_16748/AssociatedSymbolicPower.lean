module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Symbolic powers in weighted oriented graphs", arXiv:2006.16748v1,
   https://arxiv.org/abs/2006.16748. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RingTheory.Ideal.PrimaryDecomposition
public import PaperLib.RingTheory.MvPolynomial.AssociatedPrimes
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal
public import PaperLib.RingTheory.StanleyReisner.EdgeIdeal
public import Mathlib.Order.Irreducible

/-!
# Associated-Prime Symbolic Powers, Monomial Saturation, and Meet-Irreducibility

This module develops the commutative-algebraic and combinatorial foundations on symbolic powers of
ideals via associated primes, primary decompositions and saturations of pure variable-power ideals,
symbolic powers of simple-graph edge ideals and squarefree monomial ideals, and meet-irreducible
ideals used throughout the formalization of `arXiv:2006.16748v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_16748.symbolicPower`, `Papers.arxiv_2006_16748.symbolicPower_def`,
  `Papers.arxiv_2006_16748.symbolicPower_eq_iInf_saturationBy`,
  `Papers.arxiv_2006_16748.mem_symbolicPower_iff`,
  `Papers.arxiv_2006_16748.pow_le_symbolicPower`,
  `Papers.arxiv_2006_16748.symbolicPower_zero`,
  `Papers.arxiv_2006_16748.symbolicPower_mul_le`,
  `Papers.arxiv_2006_16748.isMonomialIdeal_symbolicPower`: symbolic power
  $I^{(m)} = \bigcap_{\mathfrak{p} \in \mathrm{Ass}(I)} (I^m R_{\mathfrak{p}} \cap R)$ and its
  saturation, multiplicative-grading, and monomiality properties.
- `Papers.arxiv_2006_16748.isSaturatedBy_primeCompl_idealOfVars`,
  `Papers.arxiv_2006_16748.symbolicPower_eq_pow_of_idealOfVars_mem_associatedPrimes`,
  `Papers.arxiv_2006_16748.isSaturatedBy_primeCompl_purePowerIdeal_pow`,
  `Papers.arxiv_2006_16748.saturationBy_purePowerIdeal_pow_eq_top_of_not_subset`,
  `Papers.arxiv_2006_16748.isMinimalPrimaryDecomposition_finset_inf_purePowerIdeal`,
  `Papers.arxiv_2006_16748.associatedPrimes_finset_inf_purePowerIdeal`,
  `Papers.arxiv_2006_16748.mem_minimalPrimes_finset_inf_purePowerIdeal`,
  `Papers.arxiv_2006_16748.symbolicPower_eq_finset_inf_purePowerIdeal_pow`: monomial saturation
  criteria and symbolic-power intersection formula for pure variable-power primary decompositions
  with pairwise incomparable supports.
- `Papers.arxiv_2006_16748.edgeIdeal_eq_iInf_minimalVertexCover`,
  `Papers.arxiv_2006_16748.edgeIdeal_eq_finset_inf_minimalVertexCover`,
  `Papers.arxiv_2006_16748.symbolicPower_edgeIdeal_eq_iInf_minimalVertexCover_pow`,
  `Papers.arxiv_2006_16748.monomial_mem_coordVarIdeal_pow_iff`,
  `Papers.arxiv_2006_16748.monomial_mem_symbolicPower_squarefree_iff`,
  `Papers.arxiv_2006_16748.monomial_mem_symbolicPower_edgeIdeal_iff`: minimal vertex cover
  decompositions and exponent-sum membership criteria for symbolic powers of squarefree monomial
  ideals and edge ideals.
- `Papers.arxiv_2006_16748.infIrred_purePowerIdeal`: lattice meet-irreducibility (`InfIrred`) of
  pure variable-power ideals over integral domains.

## Source correspondence

Corresponds to Section 1 and Section 2 of `main.tex`
(`arXiv:2006.16748v1`):

- `main.tex` line 207 (symbolic power definition) and Cooper–Embree–Hà–Hoefel Lemmas 3.3 and 3.7:
  `symbolicPower`, `symbolicPower_eq_iInf_saturationBy`, `mem_symbolicPower_iff`,
  `isSaturatedBy_primeCompl_idealOfVars`,
  `symbolicPower_eq_pow_of_idealOfVars_mem_associatedPrimes`,
  `isSaturatedBy_primeCompl_purePowerIdeal_pow`,
  `isMinimalPrimaryDecomposition_finset_inf_purePowerIdeal`,
  `associatedPrimes_finset_inf_purePowerIdeal`,
  `symbolicPower_eq_finset_inf_purePowerIdeal_pow`.
- `\label{o.s.1}` (`main.tex` line 230): `edgeIdeal_eq_iInf_minimalVertexCover`,
  `edgeIdeal_eq_finset_inf_minimalVertexCover`,
  `symbolicPower_edgeIdeal_eq_iInf_minimalVertexCover_pow`.
- `\label{o.s.2}` (`main.tex` line 234): `monomial_mem_coordVarIdeal_pow_iff`,
  `monomial_mem_symbolicPower_squarefree_iff`,
  `monomial_mem_symbolicPower_edgeIdeal_iff`.
- Pure variable-power irreducibility (supporting `\label{s.v.2}` and `\label{sym.lemma.2}`):
  `infIrred_purePowerIdeal`.
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

/-! ### 1. Symbolic powers via associated primes -/

section SymbolicPower

/-- The `m`-th symbolic power $I^{(m)} = \bigcap_{\mathfrak{p} \in \mathrm{Ass}(I)}
(I^m R_{\mathfrak{p}} \cap R)$ of an ideal `I` in a commutative ring `R`, defined as the
intersection over all associated primes `p ∈ I.associatedPrimes` of the contraction of the
localized power `(I ^ m) R_p` back to `R`. -/
noncomputable def symbolicPower {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) : Ideal R :=
  ⨅ p : I.associatedPrimes,
    ((I ^ m).map (algebraMap R (Localization.AtPrime p.1))).comap
      (algebraMap R (Localization.AtPrime p.1))

/-- Definitional unfolding of `symbolicPower` as an indexed infimum over `I.associatedPrimes` of
localized-power contractions. -/
theorem symbolicPower_def {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    symbolicPower I m =
      ⨅ p : I.associatedPrimes,
        ((I ^ m).map (algebraMap R (Localization.AtPrime p.1))).comap
          (algebraMap R (Localization.AtPrime p.1)) :=
  rfl

/-- Characterization of `symbolicPower I m` as the intersection over `p ∈ I.associatedPrimes` of
the prime-complement saturations `(I ^ m).saturationBy p.1.primeCompl`. -/
theorem symbolicPower_eq_iInf_saturationBy {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    symbolicPower I m =
      ⨅ p : I.associatedPrimes, (I ^ m).saturationBy p.1.primeCompl := by
  rw [symbolicPower_def]
  exact iInf_congr fun p ↦
    Ideal.comap_map_algebraMap_eq_saturationBy p.1.primeCompl (Localization.AtPrime p.1) (I ^ m)

/-- Elementwise membership criterion for `symbolicPower I m`: `x ∈ symbolicPower I m` if and only
if for every `p ∈ I.associatedPrimes`, there exists `s ∉ p` with `s * x ∈ I ^ m`. -/
@[simp, grind =]
theorem mem_symbolicPower_iff {R : Type*} [CommRing R] {I : Ideal R} {m : ℕ} {x : R} :
    x ∈ symbolicPower I m ↔ ∀ p ∈ I.associatedPrimes, ∃ s ∉ p, s * x ∈ I ^ m := by
  rw [symbolicPower_eq_iInf_saturationBy, Ideal.mem_iInf]
  refine ⟨fun h p hp ↦ ?_, fun h p ↦ ?_⟩
  · simpa only [Submodule.mem_saturationBy_iff, Ideal.mem_primeCompl_iff, smul_eq_mul] using
      h ⟨p, hp⟩
  · simpa only [Submodule.mem_saturationBy_iff, Ideal.mem_primeCompl_iff, smul_eq_mul] using
      h p.1 p.2

/-- Ordinary powers are contained in symbolic powers: `I ^ m ≤ symbolicPower I m`. -/
theorem pow_le_symbolicPower {R : Type*} [CommRing R] (I : Ideal R) (m : ℕ) :
    I ^ m ≤ symbolicPower I m := by
  rw [symbolicPower_eq_iInf_saturationBy]
  exact le_iInf fun p ↦ (I ^ m).le_saturationBy p.1.primeCompl

/-- The zeroth symbolic power of any ideal is the unit ideal `⊤`. -/
@[simp, grind =]
theorem symbolicPower_zero {R : Type*} [CommRing R] (I : Ideal R) :
    symbolicPower I 0 = ⊤ := by
  refine eq_top_iff.mpr ?_
  have h0 : (⊤ : Ideal R) ≤ I ^ 0 := by rw [pow_zero, Ideal.one_eq_top]
  exact h0.trans (pow_le_symbolicPower I 0)

/-- Symbolic powers form a graded multiplicative filtration:
`symbolicPower I a * symbolicPower I b ≤ symbolicPower I (a + b)`. -/
theorem symbolicPower_mul_le {R : Type*} [CommRing R] (I : Ideal R) (a b : ℕ) :
    symbolicPower I a * symbolicPower I b ≤ symbolicPower I (a + b) := by
  rw [Ideal.mul_le]
  intro x hx y hy
  rw [mem_symbolicPower_iff] at hx hy ⊢
  intro p hp
  obtain ⟨s, hsp, hsx⟩ := hx p hp
  obtain ⟨t, htp, hty⟩ := hy p hp
  refine ⟨s * t, hp.1.mul_notMem hsp htp, ?_⟩
  have hmul : s * t * (x * y) = (s * x) * (t * y) := by ring
  rw [hmul, pow_add]
  exact Ideal.mul_mem_mul hsx hty

private noncomputable def filterNotMemIdeal {σ R : Type*} [CommRing R]
    (S : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) : MvPolynomial σ R := by
  classical
  exact (f.support.filter fun d ↦ MvPolynomial.monomial d (1 : R) ∉ S).sum fun d ↦
    MvPolynomial.monomial d (f.coeff d)

private lemma sub_filterNotMemIdeal_mem {σ R : Type*} [CommRing R]
    (S : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) : f - filterNotMemIdeal S f ∈ S := by
  classical
  have hsplit : f = filterNotMemIdeal S f +
      ((f.support.filter fun d ↦ MvPolynomial.monomial d (1 : R) ∈ S).sum fun d ↦
        MvPolynomial.monomial d (f.coeff d)) := by
    conv_lhs => rw [f.as_sum]
    change _ = ((f.support.filter fun d ↦ MvPolynomial.monomial d (1 : R) ∉ S).sum fun d ↦
      MvPolynomial.monomial d (f.coeff d)) + _
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hgood : ((f.support.filter fun d ↦ MvPolynomial.monomial d (1 : R) ∈ S).sum fun d ↦
      MvPolynomial.monomial d (f.coeff d)) ∈ S := by
    refine S.sum_mem fun d hd ↦ ?_
    have heq : MvPolynomial.monomial d (f.coeff d) =
        MvPolynomial.C (f.coeff d) * MvPolynomial.monomial d (1 : R) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    exact heq ▸ S.mul_mem_left _ (Finset.mem_filter.mp hd).2
  exact (sub_eq_of_eq_add' hsplit) ▸ hgood

private lemma filterNotMemIdeal_mem_of_mem {σ R : Type*} [CommRing R]
    (S : Ideal (MvPolynomial σ R)) {f : MvPolynomial σ R} (hf : f ∈ S) :
    filterNotMemIdeal S f ∈ S := by
  have heq : filterNotMemIdeal S f = f - (f - filterNotMemIdeal S f) := by ring
  exact heq ▸ S.sub_mem hf (sub_filterNotMemIdeal_mem S f)

private lemma coeff_filterNotMemIdeal {σ R : Type*} [CommRing R]
    (S : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (filterNotMemIdeal S f).coeff d =
      @ite R (MvPolynomial.monomial d (1 : R) ∉ S) (Classical.propDecidable _) (f.coeff d) 0 := by
  classical
  rw [filterNotMemIdeal, MvPolynomial.coeff_sum]
  by_cases hdS : MvPolynomial.monomial d (1 : R) ∉ S
  · rw [ite_eq_left hdS]
    by_cases hdf : d ∈ f.support
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hbd; rw [MvPolynomial.coeff_monomial, ite_eq_right hbd]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hdf, hdS⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hdf]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right fun hbd : b = d ↦ hdf (hbd ▸ (Finset.mem_filter.mp hb).1)
  · rw [ite_eq_right hdS]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right fun hbd : b = d ↦ hdS (hbd ▸ (Finset.mem_filter.mp hb).2)

private lemma mem_support_filterNotMemIdeal_iff {σ R : Type*} [CommRing R]
    (S : Ideal (MvPolynomial σ R)) (f : MvPolynomial σ R) (d : σ →₀ ℕ) :
    d ∈ (filterNotMemIdeal S f).support ↔
      d ∈ f.support ∧ MvPolynomial.monomial d (1 : R) ∉ S := by
  classical
  rw [MvPolynomial.mem_support_iff, coeff_filterNotMemIdeal]
  by_cases hdS : MvPolynomial.monomial d (1 : R) ∉ S
  · rw [ite_eq_left hdS]; simp [hdS, MvPolynomial.mem_support_iff]
  · rw [ite_eq_right hdS]; simp [hdS]

private lemma coeff_filter_slice {σ R : Type*} [DecidableEq σ] [CommSemiring R]
    (f : MvPolynomial σ R) (P : σ → Prop) [DecidablePred P] (u m : σ →₀ ℕ) :
    ((f.support.filter fun d : σ →₀ ℕ ↦ d.filter P = u).sum fun d ↦
      MvPolynomial.monomial d (f.coeff d)).coeff m =
      if m.filter P = u then f.coeff m else 0 := by
  rw [MvPolynomial.coeff_sum]
  split_ifs with hmu
  · by_cases hm : m ∈ f.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm; rw [MvPolynomial.coeff_monomial, ite_eq_right hdm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨hm, hmu⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      exact ite_eq_right fun heq : d = m ↦ hm (heq ▸ (Finset.mem_filter.mp hd).1)
  · refine Finset.sum_eq_zero fun d hd ↦ ?_
    rw [MvPolynomial.coeff_monomial]
    exact ite_eq_right fun heq : d = m ↦ hmu (heq ▸ (Finset.mem_filter.mp hd).2)

/-- Core slice-isolation lemma: if `s ∉ coordVarIdeal R C` and `g ≠ 0` in `MvPolynomial V R` over
an integral domain `R`, then for any `m₀ ∈ g.support` minimizing `(d.filter (· ∈ C)).degree`, there
exist `a₁ ∈ s.support` with `a₁.filter (· ∈ C) = 0` and `b₁ ∈ g.support` with
`b₁.filter (· ∈ C) = m₀.filter (· ∈ C)` such that `a₁ + b₁ ∈ (s * g).support`. -/
private lemma exists_mem_support_mul_of_notMem_coordVarIdeal {V R : Type*} [CommRing R]
    [IsDomain R] {C : Set V} {s g : MvPolynomial V R}
    (hs : s ∉ MvPolynomial.coordVarIdeal R C) (hg_ne : g.support.Nonempty) :
    ∃ a₁ b₁ : V →₀ ℕ,
      (∀ v ∈ C, a₁ v = 0) ∧ b₁ ∈ g.support ∧
      (∀ v ∈ C, (a₁ + b₁) v = b₁ v) ∧ a₁ + b₁ ∈ (s * g).support := by
  classical
  let P : V → Prop := fun v ↦ v ∈ C
  obtain ⟨m₀, hm₀_supp, hm₀_min⟩ :=
    g.support.exists_min_image (fun d ↦ (d.filter P).degree) hg_ne
  let u₀ := m₀.filter P
  rw [MvPolynomial.mem_coordVarIdeal_iff R] at hs
  push Not at hs
  obtain ⟨a₀, ha₀_supp, ha₀_zero⟩ := hs
  have ha₀_filt : a₀.filter P = 0 := Finsupp.ext fun v ↦ by
    by_cases hv : P v
    · rw [Finsupp.filter_apply_pos P a₀ hv, Finsupp.zero_apply]; exact ha₀_zero v hv
    · rw [Finsupp.filter_apply_neg P a₀ hv, Finsupp.zero_apply]
  let s₀ : MvPolynomial V R :=
    (s.support.filter fun d ↦ d.filter P = 0).sum fun d ↦ MvPolynomial.monomial d (s.coeff d)
  let g₀ : MvPolynomial V R :=
    (g.support.filter fun d ↦ d.filter P = u₀).sum fun d ↦ MvPolynomial.monomial d (g.coeff d)
  have hs₀_ne : s₀ ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp ha₀_supp <| by
    have hc := congrArg (fun q : MvPolynomial V R ↦ q.coeff a₀) h0
    rwa [coeff_filter_slice, ite_eq_left ha₀_filt] at hc
  have hg₀_ne : g₀ ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp hm₀_supp <| by
    have hc := congrArg (fun q : MvPolynomial V R ↦ q.coeff m₀) h0
    rwa [coeff_filter_slice, ite_eq_left rfl] at hc
  obtain ⟨c, hc_supp⟩ :=
    Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hs₀_ne hg₀_ne))
  obtain ⟨a₁, ha₁_s₀, b₁, hb₁_g₀, hc_add⟩ :=
    Finset.mem_add.mp (MvPolynomial.support_mul s₀ g₀ hc_supp)
  have ha₁_filt : a₁.filter P = 0 := by
    by_contra hne
    have hc1 := MvPolynomial.mem_support_iff.mp ha₁_s₀
    rw [coeff_filter_slice, ite_eq_right hne] at hc1; exact hc1 rfl
  have hb₁_filt : b₁.filter P = u₀ := by
    by_contra hne
    have hc2 := MvPolynomial.mem_support_iff.mp hb₁_g₀
    rw [coeff_filter_slice, ite_eq_right hne] at hc2; exact hc2 rfl
  have hb₁_g : b₁ ∈ g.support := by
    have hc2 := MvPolynomial.mem_support_iff.mp hb₁_g₀
    rw [coeff_filter_slice, ite_eq_left hb₁_filt] at hc2
    exact MvPolynomial.mem_support_iff.mpr hc2
  have hc_filt : c.filter P = u₀ := by
    rw [← hc_add]; ext v
    by_cases hv : P v
    · have h1 := congrArg (· v) ha₁_filt
      have h2 := congrArg (· v) hb₁_filt
      simp only [Finsupp.filter_apply_pos P _ hv, Finsupp.add_apply, Finsupp.zero_apply] at h1 h2 ⊢
      omega
    · rw [Finsupp.filter_apply_neg P _ hv]
      exact (Finsupp.filter_apply_neg P m₀ hv).symm
  have hcoeff_eq : (s * g).coeff c = (s₀ * g₀).coeff c := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    have hpq_eq : pq.1 + pq.2 = c := Finset.mem_antidiagonal.mp hpq
    by_cases hp0 : s.coeff pq.1 = 0
    · change s.coeff pq.1 * g.coeff pq.2 = s₀.coeff pq.1 * g₀.coeff pq.2
      rw [coeff_filter_slice, hp0, zero_mul]; split_ifs <;> exact (zero_mul _).symm
    by_cases hq0 : g.coeff pq.2 = 0
    · change s.coeff pq.1 * g.coeff pq.2 = s₀.coeff pq.1 * g₀.coeff pq.2
      rw [coeff_filter_slice (f := g), hq0, mul_zero]; split_ifs <;> exact (mul_zero _).symm
    have hfilt_sum : pq.1.filter P + pq.2.filter P = u₀ := by
      rw [← hc_filt, ← hpq_eq]; ext v
      by_cases hv : P v <;> simp [hv]
    have hdeg_sum : (pq.1.filter P).degree + (pq.2.filter P).degree = u₀.degree := by
      rw [← map_add, hfilt_sum]
    have hdeg_min : u₀.degree ≤ (pq.2.filter P).degree :=
      hm₀_min pq.2 (MvPolynomial.mem_support_iff.mpr hq0)
    have hp_deg0 : (pq.1.filter P).degree = 0 := by omega
    have hp_filt : pq.1.filter P = 0 := by rwa [Finsupp.degree_eq_zero_iff] at hp_deg0
    have hq_filt : pq.2.filter P = u₀ := by rwa [hp_filt, zero_add] at hfilt_sum
    change s.coeff pq.1 * g.coeff pq.2 = s₀.coeff pq.1 * g₀.coeff pq.2
    rw [coeff_filter_slice, coeff_filter_slice, ite_eq_left hp_filt, ite_eq_left hq_filt]
  have ha₁_zero : ∀ v ∈ C, a₁ v = 0 := fun v hv ↦ by
    have h1 := congrArg (· v) ha₁_filt
    rwa [Finsupp.filter_apply_pos P a₁ hv, Finsupp.zero_apply] at h1
  refine ⟨a₁, b₁, ha₁_zero, hb₁_g, fun v hv ↦ by simp [ha₁_zero v hv], ?_⟩
  rw [hc_add]
  exact MvPolynomial.mem_support_iff.mpr (hcoeff_eq ▸ MvPolynomial.mem_support_iff.mp hc_supp)

private lemma isMonomialIdeal_saturationBy_coordVarIdeal {V K : Type*} [Field K]
    {J : Ideal (MvPolynomial V K)} (hJ : MvPolynomial.IsMonomialIdeal J) (C : Set V)
    [hP : (MvPolynomial.coordVarIdeal K C).IsPrime] :
    MvPolynomial.IsMonomialIdeal (J.saturationBy (MvPolynomial.coordVarIdeal K C).primeCompl) := by
  let S : Ideal (MvPolynomial V K) :=
    J.saturationBy (MvPolynomial.coordVarIdeal K C).primeCompl
  rw [MvPolynomial.isMonomialIdeal_iff]
  intro f hf m hm
  by_contra hm_not
  let g := filterNotMemIdeal S f
  have hmg : m ∈ g.support := (mem_support_filterNotMemIdeal_iff S f m).mpr ⟨hm, hm_not⟩
  obtain ⟨s, hs, hsg⟩ := Submodule.mem_saturationBy_iff.mp (filterNotMemIdeal_mem_of_mem S hf)
  rw [smul_eq_mul] at hsg
  obtain ⟨a₁, b₁, ha₁_zero, hb₁_g, _, hab_supp⟩ :=
    exists_mem_support_mul_of_notMem_coordVarIdeal hs ⟨m, hmg⟩
  have hab_J : MvPolynomial.monomial (a₁ + b₁) (1 : K) ∈ J :=
    hJ.mem_iff.mp hsg (a₁ + b₁) hab_supp
  have ha₁_notC :
      MvPolynomial.monomial a₁ (1 : K) ∈ (MvPolynomial.coordVarIdeal K C).primeCompl := by
    change MvPolynomial.monomial a₁ (1 : K) ∉ MvPolynomial.coordVarIdeal K C
    rw [MvPolynomial.mem_coordVarIdeal_iff K]
    push Not
    refine ⟨a₁, ?_, ha₁_zero⟩
    classical
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    exact Finset.mem_singleton_self a₁
  have hb₁_S : MvPolynomial.monomial b₁ (1 : K) ∈ S := by
    refine Submodule.mem_saturationBy_iff.mpr ⟨MvPolynomial.monomial a₁ (1 : K), ha₁_notC, ?_⟩
    rw [smul_eq_mul, MvPolynomial.monomial_mul_monomial, mul_one]
    exact hab_J
  exact ((mem_support_filterNotMemIdeal_iff S f b₁).mp hb₁_g).2 hb₁_S

/-- Over a field `K` and a finite variable set `V`, every symbolic power `symbolicPower I m` of a
monomial ideal `I` is a monomial ideal. -/
theorem isMonomialIdeal_symbolicPower {V K : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (m : ℕ) :
    MvPolynomial.IsMonomialIdeal (symbolicPower I m) := by
  rw [symbolicPower_eq_iInf_saturationBy]
  refine MvPolynomial.isMonomialIdeal_iInf fun p ↦ ?_
  obtain ⟨⟨T, hT⟩, _⟩ := hI.exists_monomial_colon_eq_of_mem_associatedPrimes p.2
  have hp_eq : p.1 = MvPolynomial.coordVarIdeal K T := hT
  have : (MvPolynomial.coordVarIdeal K T).IsPrime := MvPolynomial.isPrime_coordVarIdeal K T
  have hsub : p.1.primeCompl = (MvPolynomial.coordVarIdeal K T).primeCompl := by
    ext x
    simp [hp_eq]
  rw [hsub]
  exact isMonomialIdeal_saturationBy_coordVarIdeal (hI.pow m) T

end SymbolicPower

/-! ### 2. Monomial saturation and pure variable-power decompositions -/

section MonomialSaturation

/-- Over a field `K`, every monomial ideal `J` in `MvPolynomial V K` is saturated with respect to
the prime complement of the homogeneous maximal ideal `idealOfVars V K`. -/
theorem isSaturatedBy_primeCompl_idealOfVars {V K : Type*} [Field K]
    {J : Ideal (MvPolynomial V K)} (hJ : MvPolynomial.IsMonomialIdeal J)
    [hP : (MvPolynomial.idealOfVars V K).IsPrime] :
    J.IsSaturatedBy (MvPolynomial.idealOfVars V K).primeCompl := by
  rw [Submodule.isSaturatedBy_def]
  intro s hs f hsf
  rw [smul_eq_mul] at hsf
  by_contra hf_not
  let g := filterNotMemIdeal J f
  have hsg_J : s * g ∈ J := by
    have heq : s * g = s * f - s * (f - g) := by ring
    exact heq ▸ J.sub_mem hsf (J.mul_mem_left s (sub_filterNotMemIdeal_mem J f))
  have hg_ne : g.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hf_not (hJ.mem_iff.mpr fun d hd ↦ ?_)
    by_contra hd_not
    exact Finset.notMem_empty d
      (hemp ▸ (mem_support_filterNotMemIdeal_iff J f d).mpr ⟨hd, hd_not⟩)
  have hs_not : s ∉ MvPolynomial.coordVarIdeal K (Set.univ : Set V) := by
    rwa [MvPolynomial.coordVarIdeal_univ]
  obtain ⟨a₁, b₁, ha₁_zero, hb₁_g, _, hab_supp⟩ :=
    exists_mem_support_mul_of_notMem_coordVarIdeal hs_not hg_ne
  have ha₁_eq : a₁ = 0 := Finsupp.ext fun v ↦ ha₁_zero v (Set.mem_univ v)
  subst ha₁_eq
  rw [zero_add] at hab_supp
  exact ((mem_support_filterNotMemIdeal_iff J f b₁).mp hb₁_g).2 (hJ.mem_iff.mp hsg_J b₁ hab_supp)

/-- Over a field `K`, if `I` is a monomial ideal in `MvPolynomial V K` whose associated primes
contain `idealOfVars V K`, then `symbolicPower I m = I ^ m` for every `m : ℕ`. -/
theorem symbolicPower_eq_pow_of_idealOfVars_mem_associatedPrimes {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hm_ass : MvPolynomial.idealOfVars V K ∈ I.associatedPrimes) (m : ℕ) :
    symbolicPower I m = I ^ m := by
  refine le_antisymm ?_ (pow_le_symbolicPower I m)
  rw [symbolicPower_eq_iInf_saturationBy]
  let p₀ : I.associatedPrimes := ⟨MvPolynomial.idealOfVars V K, hm_ass⟩
  have hle := iInf_le (fun p : I.associatedPrimes ↦ (I ^ m).saturationBy p.1.primeCompl) p₀
  have hP₀ : (MvPolynomial.idealOfVars V K).IsPrime := hm_ass.1
  have hsat : (I ^ m).IsSaturatedBy p₀.1.primeCompl :=
    isSaturatedBy_primeCompl_idealOfVars (hI.pow m)
  exact hle.trans (Submodule.isSaturatedBy_iff_saturationBy_eq_self.mp hsat).le

private lemma filter_mem_purePowerIdeal_pow_iff {V K : Type*} [DecidableEq V] [Field K]
    (a : V →₀ ℕ) (m : ℕ) (d : V →₀ ℕ) :
    MvPolynomial.monomial d (1 : K) ∈ (MvPolynomial.purePowerIdeal K a) ^ m ↔
      MvPolynomial.monomial (d.filter (· ∈ a.support)) (1 : K) ∈
        (MvPolynomial.purePowerIdeal K a) ^ m := by
  have hmon : MvPolynomial.IsMonomialIdeal (MvPolynomial.purePowerIdeal K a) :=
    MvPolynomial.isMonomialIdeal_purePowerIdeal K a
  have hfilt_le : d.filter (· ∈ a.support) ≤ d := fun v ↦ by
    by_cases hv : v ∈ a.support
    · rw [Finsupp.filter_apply_pos _ d hv]
    · rw [Finsupp.filter_apply_neg _ d hv]; exact Nat.zero_le _
  rw [← MvPolynomial.mem_monomialUpperSet_iff, ← MvPolynomial.mem_monomialUpperSet_iff,
    hmon.mem_monomialUpperSet_pow_iff, hmon.mem_monomialUpperSet_pow_iff]
  refine ⟨fun ⟨g, hg, hle⟩ ↦ ?_, fun ⟨g, hg, hle⟩ ↦ ⟨g, hg, hle.trans hfilt_le⟩⟩
  refine ⟨fun j ↦ (g j).filter (· ∈ a.support), fun j ↦ ?_, fun v ↦ ?_⟩
  · obtain ⟨i, hi, hai⟩ := MvPolynomial.mem_monomialUpperSet_purePowerIdeal_iff.mp (hg j)
    refine MvPolynomial.mem_monomialUpperSet_purePowerIdeal_iff.mpr ⟨i, hi, ?_⟩
    rwa [Finsupp.filter_apply_pos _ _ hi]
  · by_cases hv : v ∈ a.support
    · have hv_le := hle v
      have h1 : (∑ j, (g j).filter (· ∈ a.support)) v = ∑ j, ((g j).filter (· ∈ a.support)) v :=
        map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
      have h2 : (∑ j, g j) v = ∑ j, g j v :=
        map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
      rw [h1, Finsupp.filter_apply_pos _ d hv]
      rw [h2] at hv_le
      exact (Finset.sum_congr rfl fun j _ ↦ Finsupp.filter_apply_pos _ (g j) hv).trans_le hv_le
    · have h1 : (∑ j, (g j).filter (· ∈ a.support)) v = ∑ j, ((g j).filter (· ∈ a.support)) v :=
        map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) _ Finset.univ
      rw [h1, Finsupp.filter_apply_neg _ d hv,
        Finset.sum_eq_zero fun j _ ↦ Finsupp.filter_apply_neg _ (g j) hv]

/-- Over a field `K`, every power `(purePowerIdeal K a) ^ m` of a pure variable-power ideal is
saturated with respect to the prime complement of `coordVarIdeal K a.support`. -/
theorem isSaturatedBy_primeCompl_purePowerIdeal_pow {V K : Type*} [Field K] (a : V →₀ ℕ) (m : ℕ)
    [hP : (MvPolynomial.coordVarIdeal K (a.support : Set V)).IsPrime] :
    ((MvPolynomial.purePowerIdeal K a) ^ m).IsSaturatedBy
      (MvPolynomial.coordVarIdeal K (a.support : Set V)).primeCompl := by
  classical
  set J : Ideal (MvPolynomial V K) := (MvPolynomial.purePowerIdeal K a) ^ m
  have hJ : MvPolynomial.IsMonomialIdeal J :=
    (MvPolynomial.isMonomialIdeal_purePowerIdeal K a).pow m
  rw [Submodule.isSaturatedBy_def]
  intro s hs f hsf
  rw [smul_eq_mul] at hsf
  by_contra hf_not
  let g := filterNotMemIdeal J f
  have hsg_J : s * g ∈ J := by
    have heq : s * g = s * f - s * (f - g) := by ring
    exact heq ▸ J.sub_mem hsf (J.mul_mem_left s (sub_filterNotMemIdeal_mem J f))
  have hg_ne : g.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hf_not (hJ.mem_iff.mpr fun d hd ↦ ?_)
    by_contra hd_not
    exact Finset.notMem_empty d
      (hemp ▸ (mem_support_filterNotMemIdeal_iff J f d).mpr ⟨hd, hd_not⟩)
  obtain ⟨a₁, b₁, _, hb₁_g, hab_eq, hab_supp⟩ :=
    exists_mem_support_mul_of_notMem_coordVarIdeal hs hg_ne
  have hab_J : MvPolynomial.monomial (a₁ + b₁) (1 : K) ∈ J :=
    hJ.mem_iff.mp hsg_J (a₁ + b₁) hab_supp
  have hfilt_eq : (a₁ + b₁).filter (· ∈ a.support) = b₁.filter (· ∈ a.support) :=
    Finsupp.ext fun v ↦ by
      by_cases hv : v ∈ a.support
      · rw [Finsupp.filter_apply_pos _ _ hv, Finsupp.filter_apply_pos _ _ hv, hab_eq v hv]
      · rw [Finsupp.filter_apply_neg _ _ hv, Finsupp.filter_apply_neg _ _ hv]
  rw [filter_mem_purePowerIdeal_pow_iff a m (a₁ + b₁), hfilt_eq,
    ← filter_mem_purePowerIdeal_pow_iff a m b₁] at hab_J
  exact ((mem_support_filterNotMemIdeal_iff J f b₁).mp hb₁_g).2 hab_J

private lemma coordVarIdeal_le_iff_subset {V R : Type*} [CommSemiring R] [Nontrivial R]
    {S T : Set V} :
    MvPolynomial.coordVarIdeal R S ≤ MvPolynomial.coordVarIdeal R T ↔ S ⊆ T := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ MvPolynomial.coordVarIdeal_mono R h⟩
  classical
  have hv_S : (MvPolynomial.X v : MvPolynomial V R) ∈ MvPolynomial.coordVarIdeal R S := by
    rw [MvPolynomial.coordVarIdeal_def]
    exact Ideal.subset_span ⟨v, hv, rfl⟩
  have hv_mem : (MvPolynomial.X v : MvPolynomial V R) ∈ MvPolynomial.coordVarIdeal R T := h hv_S
  rw [MvPolynomial.mem_coordVarIdeal_iff R] at hv_mem
  obtain ⟨u, huT, hne⟩ := hv_mem (Finsupp.single v 1)
    (by rw [MvPolynomial.X, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]; simp)
  have huv : u = v := by
    by_contra huv
    exact hne (Finsupp.single_eq_of_ne huv)
  exact huv ▸ huT

private lemma coordVarIdeal_eq_iff_eq {V R : Type*} [CommSemiring R] [Nontrivial R]
    {S T : Set V} :
    MvPolynomial.coordVarIdeal R S = MvPolynomial.coordVarIdeal R T ↔ S = T :=
  ⟨fun h ↦ Set.Subset.antisymm (coordVarIdeal_le_iff_subset.mp h.le)
      (coordVarIdeal_le_iff_subset.mp h.ge),
    fun h ↦ h ▸ rfl⟩

private lemma X_notMem_coordVarIdeal_of_notMem {V R : Type*} [CommSemiring R] [Nontrivial R]
    {S : Set V} {v : V} (hv : v ∉ S) :
    (MvPolynomial.X v : MvPolynomial V R) ∉ MvPolynomial.coordVarIdeal R S := by
  intro hv_in
  have hle : MvPolynomial.coordVarIdeal R ({v} : Set V) ≤ MvPolynomial.coordVarIdeal R S := by
    rw [MvPolynomial.coordVarIdeal_def, Set.image_singleton, Ideal.span_singleton_le_iff_mem]
    exact hv_in
  exact hv ((coordVarIdeal_le_iff_subset.mp hle) (Set.mem_singleton v))

/-- If `b.support` is not contained in `a.support`, then saturating `(purePowerIdeal K b) ^ m` by
the prime complement of `coordVarIdeal K a.support` yields the unit ideal `⊤`. -/
theorem saturationBy_purePowerIdeal_pow_eq_top_of_not_subset {V K : Type*} [Field K]
    {a b : V →₀ ℕ} (hnot : ¬ (b.support : Set V) ⊆ (a.support : Set V)) (m : ℕ)
    [hP : (MvPolynomial.coordVarIdeal K (a.support : Set V)).IsPrime] :
    ((MvPolynomial.purePowerIdeal K b) ^ m).saturationBy
      (MvPolynomial.coordVarIdeal K (a.support : Set V)).primeCompl = ⊤ := by
  obtain ⟨v, hvb, hva⟩ := Set.not_subset.mp hnot
  refine eq_top_iff.mpr fun f _ ↦ ?_
  have hv_mem : MvPolynomial.X v ^ b v ∈ MvPolynomial.purePowerIdeal K b :=
    Ideal.subset_span ⟨v, hvb, rfl⟩
  have hs_primeCompl : ((MvPolynomial.X v ^ b v) ^ m : MvPolynomial V K) ∈
      (MvPolynomial.coordVarIdeal K (a.support : Set V)).primeCompl :=
    (MvPolynomial.coordVarIdeal K (a.support : Set V)).primeCompl.pow_mem
      ((MvPolynomial.coordVarIdeal K (a.support : Set V)).primeCompl.pow_mem
        (X_notMem_coordVarIdeal_of_notMem hva) (b v)) m
  refine Submodule.mem_saturationBy_iff.mpr ⟨(MvPolynomial.X v ^ b v) ^ m, hs_primeCompl, ?_⟩
  rw [smul_eq_mul]
  exact Ideal.mul_mem_right f _ (Ideal.pow_mem_pow hv_mem m)

/-- **Irredundant primary decomposition for pure variable-power ideals with incomparable supports.**
Over a field `K`, if the supports `(a i).support` for `i ∈ t` are pairwise incomparable, then
`t.image (purePowerIdeal K ∘ a)` is a minimal primary decomposition of
`t.inf (fun i ↦ purePowerIdeal K (a i))`. -/
theorem isMinimalPrimaryDecomposition_finset_inf_purePowerIdeal {V K ι : Type*} [Field K]
    {t : Finset ι} {a : ι → (V →₀ ℕ)}
    (hincomp : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ ((a i).support : Set V) ⊆ ((a j).support : Set V)) :
    (t.inf fun i ↦ MvPolynomial.purePowerIdeal K (a i)).IsMinimalPrimaryDecomposition
      (t.image fun i ↦ MvPolynomial.purePowerIdeal K (a i)) := by
  let _ : DecidableEq ι := Classical.decEq ι
  let Q : ι → Ideal (MvPolynomial V K) := fun i ↦ MvPolynomial.purePowerIdeal K (a i)
  have hinf_eq : (t.image Q).inf id = t.inf Q := Finset.inf_image (s := t) (f := Q) (g := id)
  refine Ideal.isMinimalPrimaryDecomposition_iff_ideal.mpr ⟨hinf_eq, ?_, ?_, ?_⟩
  · intro J hJ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hJ
    exact MvPolynomial.isPrimary_purePowerIdeal K (a i)
  · intro J₁ hJ₁ J₂ hJ₂ hne hrad
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hJ₁)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hJ₂)
    have hij : i ≠ j := fun h ↦ hne (congrArg Q h)
    rw [MvPolynomial.radical_purePowerIdeal, MvPolynomial.radical_purePowerIdeal,
      coordVarIdeal_eq_iff_eq] at hrad
    exact hincomp i hi j hj hij hrad.subset
  · intro J hJ hle
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hJ
    have hle' : (t.erase i).inf Q ≤ Q i := fun x hx ↦ hle (by
      rw [Submodule.mem_finsetInf] at hx ⊢
      intro L hL
      have hne : L ≠ Q i := Finset.ne_of_mem_erase hL
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hL)
      exact hx j (Finset.mem_erase.mpr ⟨fun hji ↦ hne (congrArg Q hji), hj⟩))
    have hex (g : t.erase i) : ∃ v ∈ (a g.1).support, v ∉ (a i).support :=
      Set.not_subset.mp
        (hincomp g.1 (Finset.mem_of_mem_erase g.2) i hi (Finset.ne_of_mem_erase g.2))
    choose v hv_mem hv_not using hex
    let F : t.erase i → MvPolynomial V K := fun x ↦ MvPolynomial.X (v x) ^ a x.1 (v x)
    let s : MvPolynomial V K := ∏ g ∈ (t.erase i).attach, F g
    have hs_inf : s ∈ (t.erase i).inf Q := by
      rw [Submodule.mem_finsetInf]
      intro j hj
      let g : t.erase i := ⟨j, hj⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem F (Finset.mem_attach _ g)
      have hvQ : F g ∈ Q j := Ideal.subset_span ⟨v g, hv_mem g, rfl⟩
      change s ∈ Q j
      have hs_eq : s = F g * c := hc
      exact hs_eq ▸ (Q j).mul_mem_right c hvQ
    have hs_Pi : s ∈ MvPolynomial.coordVarIdeal K ((a i).support : Set V) := by
      rw [← MvPolynomial.radical_purePowerIdeal]
      exact Ideal.le_radical (hle' hs_inf)
    have hprime : (MvPolynomial.coordVarIdeal K ((a i).support : Set V)).IsPrime :=
      MvPolynomial.isPrime_coordVarIdeal K ((a i).support : Set V)
    have hs_not_Pi : s ∉ MvPolynomial.coordVarIdeal K ((a i).support : Set V) :=
      (MvPolynomial.coordVarIdeal K ((a i).support : Set V)).primeCompl.prod_mem fun g _ ↦
        (MvPolynomial.coordVarIdeal K ((a i).support : Set V)).primeCompl.pow_mem
          (X_notMem_coordVarIdeal_of_notMem (hv_not g)) _
    exact hs_not_Pi hs_Pi

/-- **Associated primes of an irredundant pure variable-power intersection.** Over a field `K`, if
`(a i).support` for `i ∈ t` are pairwise incomparable, then the associated primes of
`t.inf (fun i ↦ purePowerIdeal K (a i))` are `{coordVarIdeal K (a i).support | i ∈ t}`. -/
theorem associatedPrimes_finset_inf_purePowerIdeal {V K ι : Type*} [Field K] {t : Finset ι}
    {a : ι → (V →₀ ℕ)}
    (hincomp : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ ((a i).support : Set V) ⊆ ((a j).support : Set V)) :
    (t.inf fun i ↦ MvPolynomial.purePowerIdeal K (a i)).associatedPrimes =
      (fun i ↦ MvPolynomial.coordVarIdeal K ((a i).support : Set V)) '' (t : Set ι) := by
  classical
  have ht := isMinimalPrimaryDecomposition_finset_inf_purePowerIdeal (K := K) hincomp
  rw [← Ideal.image_radical_eq_associatedPrimes_ideal ht, Finset.coe_image, Set.image_image]
  ext P
  simp only [Set.mem_image, Finset.mem_coe, MvPolynomial.radical_purePowerIdeal]

/-- Every associated prime `coordVarIdeal K (a i).support` (`i ∈ t`) of a pure variable-power
intersection with pairwise incomparable supports is a minimal prime of the intersection. -/
theorem mem_minimalPrimes_finset_inf_purePowerIdeal {V K ι : Type*} [Field K] {t : Finset ι}
    {a : ι → (V →₀ ℕ)}
    (hincomp : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ ((a i).support : Set V) ⊆ ((a j).support : Set V))
    {i : ι} (hi : i ∈ t) :
    MvPolynomial.coordVarIdeal K ((a i).support : Set V) ∈
      (t.inf fun j ↦ MvPolynomial.purePowerIdeal K (a j)).minimalPrimes := by
  classical
  set I := t.inf fun j ↦ MvPolynomial.purePowerIdeal K (a j)
  set Pᵢ := MvPolynomial.coordVarIdeal K ((a i).support : Set V)
  have hPᵢ_prime : Pᵢ.IsPrime := MvPolynomial.isPrime_coordVarIdeal K ((a i).support : Set V)
  have hI_le_Pᵢ : I ≤ Pᵢ :=
    (Finset.inf_le hi).trans (MvPolynomial.isPPrimary_purePowerIdeal K (a i)).le
  refine ⟨⟨hPᵢ_prime, hI_le_Pᵢ⟩, fun Q ⟨hQ_prime, hIQ⟩ hQPᵢ ↦ ?_⟩
  by_contra hnot_le
  have hnot_sub : ¬ ((a i).support : Set V) ⊆ {w : V | MvPolynomial.X w ∈ Q} := fun hsub ↦ by
    apply hnot_le
    change MvPolynomial.coordVarIdeal K ((a i).support : Set V) ≤ Q
    rw [MvPolynomial.coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨w, hw, rfl⟩
    exact hsub hw
  obtain ⟨v, hv_ai, hv_notQ⟩ := Set.not_subset.mp hnot_sub
  have hex (g : t.erase i) : ∃ u ∈ (a g.1).support, u ∉ (a i).support :=
    Set.not_subset.mp
      (hincomp g.1 (Finset.mem_of_mem_erase g.2) i hi (Finset.ne_of_mem_erase g.2))
  choose u hu_mem hu_not using hex
  let F : t.erase i → MvPolynomial V K := fun x ↦ MvPolynomial.X (u x) ^ a x.1 (u x)
  let p : MvPolynomial V K :=
    (MvPolynomial.X v ^ a i v) * ∏ g ∈ (t.erase i).attach, F g
  have hp_I : p ∈ I := by
    rw [Submodule.mem_finsetInf]
    intro j hj
    by_cases hji : j = i
    · subst hji
      exact (MvPolynomial.purePowerIdeal K (a j)).mul_mem_right _
        (Ideal.subset_span ⟨v, hv_ai, rfl⟩)
    · let g : t.erase i := ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem F (Finset.mem_attach _ g)
      have hmul : p = F g * (MvPolynomial.X v ^ a i v * c) := by
        change (MvPolynomial.X v ^ a i v) * _ = _
        rw [hc]; ring
      exact hmul ▸ (MvPolynomial.purePowerIdeal K (a j)).mul_mem_right _
        (Ideal.subset_span ⟨u g, hu_mem g, rfl⟩)
  rcases hQ_prime.mul_mem_iff_mem_or_mem.mp (hIQ hp_I) with hv_pow | hprod_Q
  · exact hv_notQ (hQ_prime.mem_of_pow_mem (a i v) hv_pow)
  · obtain ⟨g, _, hug_pow⟩ := hQ_prime.prod_mem_iff.mp hprod_Q
    exact X_notMem_coordVarIdeal_of_notMem (hu_not g)
      (hQPᵢ (hQ_prime.mem_of_pow_mem _ hug_pow))

/-- **Symbolic powers of pure variable-power intersections with incomparable supports.** Over a
field `K`, if `(a i).support` for `i ∈ t` are pairwise incomparable and
`I = t.inf (fun i ↦ purePowerIdeal K (a i))`, then for every `m : ℕ`,
`symbolicPower I m = t.inf (fun i ↦ (purePowerIdeal K (a i)) ^ m)`. -/
theorem symbolicPower_eq_finset_inf_purePowerIdeal_pow {V K ι : Type*} [Field K] {t : Finset ι}
    {a : ι → (V →₀ ℕ)}
    (hincomp : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ¬ ((a i).support : Set V) ⊆ ((a j).support : Set V))
    (m : ℕ) :
    symbolicPower (t.inf fun i ↦ MvPolynomial.purePowerIdeal K (a i)) m =
      t.inf fun i ↦ (MvPolynomial.purePowerIdeal K (a i)) ^ m := by
  classical
  set I := t.inf fun i ↦ MvPolynomial.purePowerIdeal K (a i)
  let Q : ι → Ideal (MvPolynomial V K) := fun i ↦ MvPolynomial.purePowerIdeal K (a i)
  have hass := associatedPrimes_finset_inf_purePowerIdeal (K := K) hincomp
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf_iff]
    intro i hi
    let Pᵢ := MvPolynomial.coordVarIdeal K ((a i).support : Set V)
    have hPᵢ_ass : Pᵢ ∈ I.associatedPrimes := by rw [hass]; exact ⟨i, hi, rfl⟩
    have hPᵢ_prime : Pᵢ.IsPrime := hPᵢ_ass.1
    let p₀ : I.associatedPrimes := ⟨Pᵢ, hPᵢ_ass⟩
    rw [symbolicPower_eq_iInf_saturationBy]
    have hsat_Q : (Q i ^ m).IsSaturatedBy p₀.1.primeCompl :=
      isSaturatedBy_primeCompl_purePowerIdeal_pow (a i) m
    exact (iInf_le _ p₀).trans
      ((Submodule.saturationBy_le_iff hsat_Q).mpr (Ideal.pow_right_mono (Finset.inf_le hi) m))
  · intro x hx
    rw [mem_symbolicPower_iff]
    intro P hP
    rw [hass] at hP
    obtain ⟨i, hi, rfl⟩ := hP
    set Pᵢ := MvPolynomial.coordVarIdeal K ((a i).support : Set V)
    have hPᵢ_prime : Pᵢ.IsPrime := MvPolynomial.isPrime_coordVarIdeal K ((a i).support : Set V)
    have hx_Qi : x ∈ Q i ^ m := (Submodule.mem_finsetInf.mp hx) i hi
    have hex (g : t.erase i) : ∃ v ∈ (a g.1).support, v ∉ (a i).support :=
      Set.not_subset.mp
        (hincomp g.1 (Finset.mem_of_mem_erase g.2) i hi (Finset.ne_of_mem_erase g.2))
    choose v hv_mem hv_not using hex
    let F : t.erase i → MvPolynomial V K := fun z ↦ MvPolynomial.X (v z) ^ a z.1 (v z)
    let s : MvPolynomial V K := ∏ g ∈ (t.erase i).attach, F g
    have hs_not_Pi : s ∈ Pᵢ.primeCompl :=
      Pᵢ.primeCompl.prod_mem fun g _ ↦
        Pᵢ.primeCompl.pow_mem (X_notMem_coordVarIdeal_of_notMem (hv_not g)) _
    have hspan_mul : Ideal.span ({s} : Set (MvPolynomial V K)) * Q i ≤ I := by
      rw [Ideal.mul_le]
      intro r hr y hy
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hr
      rw [Submodule.mem_finsetInf]
      intro j hj
      by_cases hji : j = i
      · subst hji; exact (Q j).mul_mem_left (s * c) hy
      · let g : t.erase i := ⟨j, Finset.mem_erase.mpr ⟨hji, hj⟩⟩
        obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem F (Finset.mem_attach _ g)
        have hmul : s * c * y = F g * (d * c * y) := by
          change (∏ z ∈ (t.erase i).attach, F z) * c * y = _
          rw [hd]; ring
        exact hmul ▸ (Q j).mul_mem_right _ (Ideal.subset_span ⟨v g, hv_mem g, rfl⟩)
    have hpow_mul : Ideal.span ({s ^ m} : Set (MvPolynomial V K)) * (Q i ^ m) ≤ I ^ m := by
      have hspan_pow : Ideal.span ({s} : Set (MvPolynomial V K)) ^ m =
          Ideal.span ({s ^ m} : Set (MvPolynomial V K)) := Ideal.span_singleton_pow s m
      rw [← hspan_pow, ← mul_pow]
      exact Ideal.pow_right_mono hspan_mul m
    refine ⟨s ^ m, Pᵢ.primeCompl.pow_mem hs_not_Pi m, ?_⟩
    exact hpow_mul (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self (s ^ m)) hx_Qi)

end MonomialSaturation

/-! ### 3. Edge ideals, squarefree symbolic powers, and exponent-sum criteria -/

section EdgeIdealAndSquarefree

private lemma purePowerIdeal_finset_indicator_eq_coordVarIdeal {V R : Type*} [CommSemiring R]
    (C : Finset V) :
    MvPolynomial.purePowerIdeal R (C.sum fun v ↦ Finsupp.single v 1) =
      MvPolynomial.coordVarIdeal R (C : Set V) := by
  classical
  have hsupp : (C.sum fun v ↦ Finsupp.single v (1 : ℕ)).support = C :=
    MvPolynomial.support_finset_sum_single_one C
  have happly (v : V) (hv : v ∈ C) : (C.sum fun u ↦ Finsupp.single u (1 : ℕ)) v = 1 := by
    rw [Finset.sum_apply', Finset.sum_eq_single v]
    · simp
    · intro u _ huv; exact Finsupp.single_eq_of_ne huv.symm
    · exact fun hnot ↦ False.elim (hnot hv)
  rw [MvPolynomial.purePowerIdeal_def, MvPolynomial.coordVarIdeal_def]
  congr 1; ext p
  simp only [hsupp, Finset.mem_coe, Set.mem_image]
  exact ⟨fun ⟨v, hv, hp⟩ ↦ ⟨v, hv, by rwa [happly v hv, pow_one] at hp⟩,
    fun ⟨v, hv, hp⟩ ↦ ⟨v, hv, by rw [happly v hv, pow_one, hp]⟩⟩

private lemma exists_subset_isMinimalVertexCover_of_finite {V : Type*} [Finite V]
    {G : SimpleGraph V} {C : Set V} (hC : G.IsVertexCover C) :
    ∃ D : Set V, D ⊆ C ∧ G.IsMinimalVertexCover D := by
  have hnot : (C.toFinite.toFinset : Set V) ∉ G.indepLowerSet.alexanderDual := by
    rw [Set.Finite.coe_toFinset, SimpleGraph.notMem_alexanderDual_indepLowerSet_iff]
    exact hC
  obtain ⟨T, hTC, hTmin⟩ := LowerSet.exists_subset_isMinimalNonFace hnot
  refine ⟨(T : Set V), ?_, SimpleGraph.isMinimalNonFace_alexanderDual_indepLowerSet_iff.mp hTmin⟩
  have hsub : (T : Set V) ⊆ (C.toFinite.toFinset : Set V) := Finset.coe_subset.mpr hTC
  rwa [Set.Finite.coe_toFinset] at hsub

/-- Over `[Finite V]`, the edge ideal `G.edgeIdeal R` equals the intersection of the coordinate
variable ideals `coordVarIdeal R C` over all minimal vertex covers `C` of `G`. -/
theorem edgeIdeal_eq_iInf_minimalVertexCover {V R : Type*} [CommSemiring R] [Finite V]
    (G : SimpleGraph V) :
    G.edgeIdeal R =
      ⨅ (C : Set V) (_ : G.IsMinimalVertexCover C), MvPolynomial.coordVarIdeal R C := by
  rw [G.edgeIdeal_eq_iInf_span_X_isVertexCover R]
  refine le_antisymm (le_iInf₂ fun C hC ↦ ?_) (le_iInf₂ fun C hC ↦ ?_)
  · exact (iInf₂_le C hC.isVertexCover).trans_eq (MvPolynomial.coordVarIdeal_def R C).symm
  · obtain ⟨D, hDC, hDmin⟩ := exists_subset_isMinimalVertexCover_of_finite hC
    exact (iInf₂_le D hDmin).trans ((MvPolynomial.coordVarIdeal_mono R hDC).trans_eq
      (MvPolynomial.coordVarIdeal_def R C))

/-- Over `[Fintype V]`, `G.edgeIdeal R` equals the finite intersection of
`coordVarIdeal R (C : Set V)` over the `Finset` of finite minimal vertex covers of `G`. -/
theorem edgeIdeal_eq_finset_inf_minimalVertexCover {V R : Type*} [CommSemiring R] [Fintype V]
    (G : SimpleGraph V)
    [DecidablePred fun C : Finset V ↦ G.IsMinimalVertexCover (C : Set V)] :
    G.edgeIdeal R =
      (Finset.univ.filter fun C : Finset V ↦ G.IsMinimalVertexCover (C : Set V)).inf
        fun C ↦ MvPolynomial.coordVarIdeal R (C : Set V) := by
  classical
  rw [edgeIdeal_eq_iInf_minimalVertexCover, Finset.inf_eq_iInf]
  refine le_antisymm (le_iInf fun C ↦ le_iInf fun hC ↦ ?_) (le_iInf fun C ↦ le_iInf fun hC ↦ ?_)
  · exact iInf₂_le (C : Set V) (Finset.mem_filter.mp hC).2
  · have hmem : C.toFinset ∈
        Finset.univ.filter (fun D : Finset V ↦ G.IsMinimalVertexCover (D : Set V)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hC⟩
    exact (iInf_le _ C.toFinset).trans ((iInf_le _ hmem).trans_eq (by rw [Set.coe_toFinset]))

/-- **Symbolic powers of simple-graph edge ideals via minimal vertex covers.** Over a field `K` and
a finite vertex set `V`, the `m`-th symbolic power of `G.edgeIdeal K` equals the intersection over
all minimal vertex covers `C` of `G` of `(coordVarIdeal K C) ^ m`. -/
theorem symbolicPower_edgeIdeal_eq_iInf_minimalVertexCover_pow {V K : Type*} [Field K] [Finite V]
    (G : SimpleGraph V) (m : ℕ) :
    symbolicPower (G.edgeIdeal K) m =
      ⨅ (C : Set V) (_ : G.IsMinimalVertexCover C), (MvPolynomial.coordVarIdeal K C) ^ m := by
  classical
  cases nonempty_fintype V
  let t : Finset (Finset V) :=
    Finset.univ.filter fun C : Finset V ↦ G.IsMinimalVertexCover (C : Set V)
  let a : Finset V → (V →₀ ℕ) := fun C ↦ C.sum fun v ↦ Finsupp.single v 1
  have hsupp (C : Finset V) : ((a C).support : Set V) = (C : Set V) := by
    rw [MvPolynomial.support_finset_sum_single_one]
  have hpure (C : Finset V) :
      MvPolynomial.purePowerIdeal K (a C) = MvPolynomial.coordVarIdeal K (C : Set V) :=
    purePowerIdeal_finset_indicator_eq_coordVarIdeal C
  have hincomp : ∀ C₁ ∈ t, ∀ C₂ ∈ t, C₁ ≠ C₂ →
      ¬ ((a C₁).support : Set V) ⊆ ((a C₂).support : Set V) := by
    intro C₁ hC₁ C₂ hC₂ hne hsub
    rw [hsupp, hsupp] at hsub
    obtain ⟨h1_cov, _⟩ := SimpleGraph.isMinimalVertexCover_iff.mp (Finset.mem_filter.mp hC₁).2
    obtain ⟨_, h2_min⟩ := SimpleGraph.isMinimalVertexCover_iff.mp (Finset.mem_filter.mp hC₂).2
    exact hne (Finset.coe_inj.mp (Set.Subset.antisymm hsub (h2_min h1_cov hsub)))
  have hedge : G.edgeIdeal K = t.inf fun C ↦ MvPolynomial.purePowerIdeal K (a C) := by
    rw [edgeIdeal_eq_finset_inf_minimalVertexCover]
    exact Finset.inf_congr rfl fun C _ ↦ (hpure C).symm
  rw [hedge, symbolicPower_eq_finset_inf_purePowerIdeal_pow hincomp m, Finset.inf_eq_iInf]
  refine le_antisymm (le_iInf fun C ↦ le_iInf fun hC ↦ ?_) (le_iInf fun C ↦ le_iInf fun hC ↦ ?_)
  · have hmem : C.toFinset ∈ t :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hC⟩
    refine (iInf_le _ C.toFinset).trans ((iInf_le _ hmem).trans_eq ?_)
    rw [hpure, Set.coe_toFinset]
  · exact (iInf₂_le (C : Set V) (Finset.mem_filter.mp hC).2).trans_eq
      (congrArg (· ^ m) (hpure C)).symm

/-- **Monomial membership in powers of coordinate variable ideals.** Over a nontrivial commutative
semiring `R`, `monomial d 1 ∈ (coordVarIdeal R C) ^ m` if and only if the sum of the exponents of
`d` on `C` is at least `m`. -/
theorem monomial_mem_coordVarIdeal_pow_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {C : Set V} [DecidablePred (· ∈ C)] {m : ℕ} {d : V →₀ ℕ} :
    MvPolynomial.monomial d (1 : R) ∈ (MvPolynomial.coordVarIdeal R C) ^ m ↔
      m ≤ (d.support.filter (· ∈ C)).sum (fun v ↦ d v) := by
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidableEq R := Classical.decEq R
  have hmon : MvPolynomial.IsMonomialIdeal (MvPolynomial.coordVarIdeal R C) :=
    MvPolynomial.isMonomialIdeal_coordVarIdeal R C
  have hupper {u : V →₀ ℕ} :
      u ∈ MvPolynomial.monomialUpperSet (MvPolynomial.coordVarIdeal R C) ↔
        ∃ v ∈ C, u v ≠ 0 := by
    rw [MvPolynomial.mem_monomialUpperSet_iff, MvPolynomial.mem_coordVarIdeal_iff R,
      MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
    simp
  constructor
  · intro hd_mem
    obtain ⟨g, hg, hle⟩ :=
      hmon.mem_monomialUpperSet_pow_iff.mp (MvPolynomial.mem_monomialUpperSet_iff.mpr hd_mem)
    have h1 : ∀ j : Fin m, 1 ≤ (d.support.filter (· ∈ C)).sum (fun v ↦ g j v) := fun j ↦ by
      obtain ⟨v, hvC, hv_ne⟩ := hupper.mp (hg j)
      have hv_pos : 1 ≤ g j v := Nat.one_le_iff_ne_zero.mpr hv_ne
      have hvd_pos : 1 ≤ d v :=
        hv_pos.trans ((map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) g Finset.univ ▸
          Finset.single_le_sum (fun i _ ↦ Nat.zero_le (g i v)) (Finset.mem_univ j)).trans (hle v))
      have hv_filt : v ∈ d.support.filter (· ∈ C) :=
        Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), hvC⟩
      exact hv_pos.trans (Finset.single_le_sum (fun u _ ↦ Nat.zero_le (g j u)) hv_filt)
    have hsum_ge : m ≤ ∑ j : Fin m, (d.support.filter (· ∈ C)).sum (fun v ↦ g j v) := by
      calc
        m = ∑ _ : Fin m, 1 := by simp
        _ ≤ ∑ j : Fin m, (d.support.filter (· ∈ C)).sum (fun v ↦ g j v) :=
          Finset.sum_le_sum fun j _ ↦ h1 j
    rw [Finset.sum_comm] at hsum_ge
    refine hsum_ge.trans (Finset.sum_le_sum fun v _ ↦ ?_)
    have hv_le := hle v
    have hsum_v : (∑ j, g j) v = ∑ j, g j v :=
      map_sum (Finsupp.lapply v : (V →₀ ℕ) →ₗ[ℕ] ℕ) g Finset.univ
    rwa [hsum_v] at hv_le
  · intro hsum
    have hsum' : m ≤ (d.filter (· ∈ C)).degree := by
      rw [Finsupp.degree_apply, Finsupp.support_filter]
      refine hsum.trans_eq (Finset.sum_congr rfl fun v hv ↦ ?_)
      exact (Finsupp.filter_apply_pos _ d (Finset.mem_filter.mp hv).2).symm
    obtain ⟨u, hu_le, hu_deg⟩ := Finsupp.exists_le_degree_eq (d.filter (· ∈ C)) m hsum'
    have hmem_pow : MvPolynomial.monomial u (1 : R) ∈ (MvPolynomial.coordVarIdeal R C) ^ m := by
      have hu_supp : (u.support : Set V) ⊆ C := fun v hv ↦ by
        by_contra hvC
        have hle_v := hu_le v
        rw [Finsupp.filter_apply_neg _ d hvC] at hle_v
        exact Finsupp.mem_support_iff.mp hv (Nat.le_zero.mp hle_v)
      rw [← hu_deg]
      clear hu_deg hsum' hsum hu_le
      induction u using Finsupp.induction with
      | zero => simp
      | single_add v k w hv_w hk ih =>
        have hvC : v ∈ C := hu_supp (by simp [hk])
        have hw_supp : (w.support : Set V) ⊆ C := fun x hx ↦ hu_supp (by
          rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]
          have hxw : w x ≠ 0 := Finsupp.mem_support_iff.mp hx
          omega)
        rw [map_add, Finsupp.degree_single, pow_add, add_comm (Finsupp.single v k) w,
          MvPolynomial.monomial_add_single]
        have hX_mem : (MvPolynomial.X v : MvPolynomial V R) ^ k ∈
            (MvPolynomial.coordVarIdeal R C) ^ k :=
          Ideal.pow_mem_pow
            (by rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨v, hvC, rfl⟩) k
        rw [mul_comm (MvPolynomial.coordVarIdeal R C ^ k)]
        exact Ideal.mul_mem_mul (ih hw_supp) hX_mem
    have hu_le_d : u ≤ d := hu_le.trans (fun v ↦ by
      by_cases hv : v ∈ C
      · rw [Finsupp.filter_apply_pos _ d hv]
      · rw [Finsupp.filter_apply_neg _ d hv]; exact Nat.zero_le _)
    exact MvPolynomial.monomial_one_mem_of_le hu_le_d hmem_pow

/-- **Exponent-sum membership criterion for symbolic powers of squarefree monomial ideals.** Over a
field `K` and a finite variable set `V`, for any squarefree monomial ideal `I` in
`MvPolynomial V K`, a monic monomial `monomial d 1` lies in `symbolicPower I m` if and only if for
every associated prime `P` of `I`, the sum of exponents of `d` on `{v | X v ∈ P}` is at least
`m`. -/
theorem monomial_mem_symbolicPower_squarefree_iff {V K : Type*} [Field K] [Fintype V]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsSquarefreeMonomialIdeal I)
    {m : ℕ} {d : V →₀ ℕ} :
    MvPolynomial.monomial d (1 : K) ∈ symbolicPower I m ↔
      ∀ P ∈ I.associatedPrimes,
        let _ := Classical.decPred fun v : V ↦ MvPolynomial.X v ∈ P
        m ≤ (Finset.univ.filter fun v : V ↦ MvPolynomial.X v ∈ P).sum (fun v ↦ d v) := by
  classical
  let Δ : LowerSet (Set V) := MvPolynomial.stanleyReisnerComplex I
  have hI_eq : I = MvPolynomial.stanleyReisnerIdeal K Δ :=
    (MvPolynomial.isSquarefreeMonomialIdeal_iff_stanleyReisnerIdeal_eq.mp hI).symm
  let t : Finset (Finset V) := Finset.univ.filter fun F : Finset V ↦ Δ.IsFacet (F : Set V)
  let a : Finset V → (V →₀ ℕ) := fun F ↦ Fᶜ.sum fun v ↦ Finsupp.single v 1
  have hsupp (F : Finset V) : ((a F).support : Set V) = (F : Set V)ᶜ := by
    rw [MvPolynomial.support_finset_sum_single_one, Finset.coe_compl]
  have hpure (F : Finset V) :
      MvPolynomial.purePowerIdeal K (a F) = MvPolynomial.coordVarIdeal K (F : Set V)ᶜ := by
    rw [purePowerIdeal_finset_indicator_eq_coordVarIdeal, Finset.coe_compl]
  have hincomp : ∀ F₁ ∈ t, ∀ F₂ ∈ t, F₁ ≠ F₂ →
      ¬ ((a F₁).support : Set V) ⊆ ((a F₂).support : Set V) := by
    intro F₁ hF₁ F₂ hF₂ hne hsub
    rw [hsupp, hsupp, Set.compl_subset_compl] at hsub
    have h1 := LowerSet.isFacet_iff_eq.mp (Finset.mem_filter.mp hF₁).2
    have h2 := LowerSet.isFacet_iff_eq.mp (Finset.mem_filter.mp hF₂).2
    exact hne (Finset.coe_inj.mp (h2.2 h1.1 hsub))
  have hI_inf : I = t.inf fun F ↦ MvPolynomial.purePowerIdeal K (a F) := by
    rw [hI_eq, MvPolynomial.stanleyReisnerIdeal_eq_iInf_isFacet_coordVarIdeal_compl,
      Finset.inf_eq_iInf]
    refine le_antisymm (le_iInf fun F ↦ le_iInf fun hF ↦ ?_) (le_iInf fun S ↦ le_iInf fun hS ↦ ?_)
    · exact (iInf₂_le (F : Set V) (Finset.mem_filter.mp hF).2).trans_eq (hpure F).symm
    · have hmem : S.toFinset ∈ t :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hS⟩
      refine (iInf_le _ S.toFinset).trans ((iInf_le _ hmem).trans_eq ?_)
      rw [hpure, Set.coe_toFinset]
  have hass : I.associatedPrimes =
      (fun F : Finset V ↦ MvPolynomial.coordVarIdeal K (F : Set V)ᶜ) '' (t : Set (Finset V)) := by
    rw [hI_inf, associatedPrimes_finset_inf_purePowerIdeal hincomp]
    ext P
    simp only [Set.mem_image, Finset.mem_coe, hsupp]
  have hvar_mem (C : Set V) (v : V) :
      (MvPolynomial.X v : MvPolynomial V K) ∈ MvPolynomial.coordVarIdeal K C ↔ v ∈ C :=
    ⟨fun hv ↦ by by_contra hnot; exact X_notMem_coordVarIdeal_of_notMem hnot hv,
     fun hv ↦ by rw [MvPolynomial.coordVarIdeal_def]; exact Ideal.subset_span ⟨v, hv, rfl⟩⟩
  have hsum_eq (C : Set V) [DecidablePred (· ∈ C)]
      [DecidablePred (fun v : V ↦ MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal K C)] :
      (d.support.filter (· ∈ C)).sum (fun v ↦ d v) =
        (Finset.univ.filter fun v : V ↦
          MvPolynomial.X v ∈ MvPolynomial.coordVarIdeal K C).sum (fun v ↦ d v) := by
    refine Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v,
        (hvar_mem C v).mpr (Finset.mem_filter.mp hv).2⟩) fun v hv hnot ↦ ?_
    by_contra hdv
    exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hdv,
      (hvar_mem C v).mp (Finset.mem_filter.mp hv).2⟩)
  constructor
  · intro hd P hP
    rw [hI_inf, symbolicPower_eq_finset_inf_purePowerIdeal_pow hincomp m,
      Submodule.mem_finsetInf] at hd
    rw [hass] at hP
    obtain ⟨F, hF, rfl⟩ := hP
    have hdF := hd F (Finset.mem_coe.mp hF)
    rw [hpure, monomial_mem_coordVarIdeal_pow_iff] at hdF
    convert hdF using 1
    exact (hsum_eq (F : Set V)ᶜ).symm
  · intro hd
    rw [hI_inf, symbolicPower_eq_finset_inf_purePowerIdeal_pow hincomp m,
      Submodule.mem_finsetInf]
    intro F hF
    have hP_mem : MvPolynomial.coordVarIdeal K (F : Set V)ᶜ ∈ I.associatedPrimes := by
      rw [hass]
      exact ⟨F, Finset.mem_coe.mpr hF, rfl⟩
    rw [hpure, monomial_mem_coordVarIdeal_pow_iff]
    convert hd _ hP_mem using 1
    exact hsum_eq (F : Set V)ᶜ

/-- **Exponent-sum membership criterion for symbolic powers of graph edge ideals.** Over a field `K`
and a finite vertex set `V`, a monic monomial `monomial d 1` lies in `symbolicPower (G.edgeIdeal K)
m` if and only if for every minimal vertex cover `C` of `G`, the sum of exponents of `d` on `C` is
at least `m`. -/
theorem monomial_mem_symbolicPower_edgeIdeal_iff {V K : Type*} [Field K] [Fintype V]
    {G : SimpleGraph V} {m : ℕ} {d : V →₀ ℕ} :
    MvPolynomial.monomial d (1 : K) ∈ symbolicPower (G.edgeIdeal K) m ↔
      ∀ C : Set V, G.IsMinimalVertexCover C →
        let _ := Classical.decPred (· ∈ C)
        m ≤ (Finset.univ.filter (· ∈ C)).sum (fun v ↦ d v) := by
  classical
  rw [symbolicPower_edgeIdeal_eq_iInf_minimalVertexCover_pow]
  simp only [Ideal.mem_iInf]
  refine forall₂_congr fun C _ ↦ ?_
  rw [monomial_mem_coordVarIdeal_pow_iff]
  have hsum : (d.support.filter (· ∈ C)).sum (fun v ↦ d v) =
      (Finset.univ.filter (· ∈ C)).sum (fun v ↦ d v) := by
    refine Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩) fun v hv hnot ↦ ?_
    by_contra hdv
    exact hnot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hdv,
      (Finset.mem_filter.mp hv).2⟩)
  rw [hsum]

end EdgeIdealAndSquarefree

/-! ### 4. Meet-irreducibility of pure variable-power ideals -/

section IrreducibleIdeals

private lemma exists_shift_purePowerIdeal {V R : Type*} [DecidableEq V] [CommRing R] [IsDomain R]
    (a : V →₀ ℕ) {J : Ideal (MvPolynomial V R)} (hQJ : MvPolynomial.purePowerIdeal R a < J) :
    ∃ p : MvPolynomial V R, p ≠ 0 ∧
      (∀ d ∈ p.support, d.filter (fun v ↦ v ∈ a.support) = 0) ∧
      MvPolynomial.monomial (a.support.sum fun v ↦ Finsupp.single v (a v - 1)) 1 * p ∈ J := by
  classical
  set Q := MvPolynomial.purePowerIdeal R a
  have hmonQ : MvPolynomial.IsMonomialIdeal Q := MvPolynomial.isMonomialIdeal_purePowerIdeal R a
  let P : V → Prop := fun v ↦ v ∈ a.support
  let b : V →₀ ℕ := a.support.sum fun v ↦ Finsupp.single v (a v - 1)
  have hb_apply (v : V) : b v = if v ∈ a.support then a v - 1 else 0 := by
    rw [Finset.sum_apply']
    split_ifs with hv
    · rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; exact Finsupp.single_eq_of_ne huv.symm
      · exact fun hnot ↦ False.elim (hnot hv)
    · refine Finset.sum_eq_zero fun u hu ↦ Finsupp.single_eq_of_ne (fun hvu ↦ hv (hvu ▸ hu))
  obtain ⟨f, hfJ, hfQ⟩ := Set.not_subset.mp hQJ.not_ge
  let g := filterNotMemIdeal Q f
  have hg_J : g ∈ J := by
    have heq : g = f - (f - g) := by ring
    exact heq ▸ J.sub_mem hfJ (hQJ.le (sub_filterNotMemIdeal_mem Q f))
  have hg_ne : g.support.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    refine hfQ (hmonQ.mem_iff.mpr fun d hd ↦ ?_)
    by_contra hdQ
    exact Finset.notMem_empty d
      (hemp ▸ (mem_support_filterNotMemIdeal_iff Q f d).mpr ⟨hd, hdQ⟩)
  obtain ⟨m₀, hm₀_supp, hm₀_min⟩ :=
    g.support.exists_min_image (fun d ↦ (d.filter P).degree) hg_ne
  have hm₀_lt (v : V) (hv : v ∈ a.support) : m₀ v < a v := by
    have hnotQ := ((mem_support_filterNotMemIdeal_iff Q f m₀).mp hm₀_supp).2
    rw [← MvPolynomial.mem_monomialUpperSet_iff,
      MvPolynomial.mem_monomialUpperSet_purePowerIdeal_iff] at hnotQ
    push Not at hnotQ
    exact hnotQ v hv
  let c : V →₀ ℕ := a.support.sum fun v ↦ Finsupp.single v (a v - 1 - m₀ v)
  have hc_apply (v : V) : c v = if v ∈ a.support then a v - 1 - m₀ v else 0 := by
    rw [Finset.sum_apply']
    split_ifs with hv
    · rw [Finset.sum_eq_single v]
      · simp
      · intro u _ huv; exact Finsupp.single_eq_of_ne huv.symm
      · exact fun hnot ↦ False.elim (hnot hv)
    · refine Finset.sum_eq_zero fun u hu ↦ Finsupp.single_eq_of_ne (fun hvu ↦ hv (hvu ▸ hu))
  have hcm₀_filt : (c + m₀).filter P = b := Finsupp.ext fun v ↦ by
    by_cases hv : v ∈ a.support
    · have hlt := hm₀_lt v hv
      rw [Finsupp.filter_apply_pos P _ hv, Finsupp.add_apply, hc_apply, hb_apply,
        ite_eq_left hv, ite_eq_left hv]; omega
    · rw [Finsupp.filter_apply_neg P _ hv, hb_apply, ite_eq_right hv]
  let h := filterNotMemIdeal Q (MvPolynomial.monomial c 1 * g)
  have hh_J : h ∈ J := by
    have heq : h = MvPolynomial.monomial c 1 * g - (MvPolynomial.monomial c 1 * g - h) := by ring
    exact heq ▸ J.sub_mem (J.mul_mem_left _ hg_J) (hQJ.le (sub_filterNotMemIdeal_mem Q _))
  have hb_notQ {d : V →₀ ℕ} (hd : d.filter P = b) : MvPolynomial.monomial d (1 : R) ∉ Q := by
    rw [← MvPolynomial.mem_monomialUpperSet_iff,
      MvPolynomial.mem_monomialUpperSet_purePowerIdeal_iff]
    push Not
    intro v hv
    have h1 := congrArg (· v) hd
    rw [Finsupp.filter_apply_pos P d hv, hb_apply, ite_eq_left hv] at h1
    have hpos : 1 ≤ a v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
    omega
  have hh_filt_eq {d : V →₀ ℕ} (hd : d ∈ h.support) : d.filter P = b := by
    obtain ⟨hd_prod, hdQ⟩ := (mem_support_filterNotMemIdeal_iff Q _ d).mp hd
    have hd_hc := MvPolynomial.mem_support_iff.mp hd_prod
    rw [MvPolynomial.coeff_monomial_mul'] at hd_hc
    split_ifs at hd_hc with hcd
    · rw [one_mul] at hd_hc
      have hsub_supp : d - c ∈ g.support := MvPolynomial.mem_support_iff.mpr hd_hc
      have hd_eq : d = c + (d - c) := (add_tsub_cancel_of_le hcd).symm
      have hle_b : d.filter P ≤ b := fun v ↦ by
        by_cases hv : v ∈ a.support
        · rw [Finsupp.filter_apply_pos P d hv, hb_apply, ite_eq_left hv]
          rw [← MvPolynomial.mem_monomialUpperSet_iff,
            MvPolynomial.mem_monomialUpperSet_purePowerIdeal_iff] at hdQ
          push Not at hdQ
          have hlt := hdQ v hv
          omega
        · rw [Finsupp.filter_apply_neg P d hv, hb_apply, ite_eq_right hv]
      have hdeg_ge : b.degree ≤ (d.filter P).degree := by
        have h1 : (d.filter P).degree = (c.filter P).degree + ((d - c).filter P).degree := by
          have hadd : d.filter P = c.filter P + (d - c).filter P := Finsupp.ext fun v ↦ by
            have hv_sum := congrArg (· v) hd_eq
            by_cases hv : P v
            · rw [Finsupp.filter_apply_pos P _ hv, Finsupp.add_apply,
                Finsupp.filter_apply_pos P _ hv, Finsupp.filter_apply_pos P _ hv]
              exact hv_sum
            · rw [Finsupp.filter_apply_neg P _ hv, Finsupp.add_apply,
                Finsupp.filter_apply_neg P _ hv, Finsupp.filter_apply_neg P _ hv, add_zero]
          rw [hadd, map_add]
        have h2 : b.degree = (c.filter P).degree + (m₀.filter P).degree := by
          have hadd : b = c.filter P + m₀.filter P := Finsupp.ext fun v ↦ by
            rw [← hcm₀_filt, Finsupp.add_apply]
            by_cases hv : P v
            · rw [Finsupp.filter_apply_pos P _ hv, Finsupp.add_apply,
                Finsupp.filter_apply_pos P _ hv, Finsupp.filter_apply_pos P _ hv]
            · rw [Finsupp.filter_apply_neg P _ hv,
                Finsupp.filter_apply_neg P _ hv, Finsupp.filter_apply_neg P _ hv, add_zero]
          rw [hadd, map_add]
        have hmin := hm₀_min (d - c) hsub_supp
        omega
      exact Finsupp.ext fun v ↦ by
        by_contra hne
        have hstrict : (d.filter P).degree < b.degree :=
          Finsupp.degree_strictMono (lt_of_le_of_ne hle_b fun hEq ↦ hne (congrArg (· v) hEq))
        omega
    · exact False.elim (hd_hc rfl)
  let p : MvPolynomial V R :=
    h.support.sum fun d ↦ MvPolynomial.monomial (d.filter fun v ↦ ¬ P v) (h.coeff d)
  have hh_eq : h = MvPolynomial.monomial b 1 * p := by
    conv_lhs => rw [h.as_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_mul_monomial, one_mul, ← hh_filt_eq hd,
      Finsupp.filter_add_filter_not]
  have hh_ne : h ≠ 0 := fun h0 ↦ MvPolynomial.mem_support_iff.mp hm₀_supp <| by
    have hc := congrArg (fun q : MvPolynomial V R ↦ q.coeff (c + m₀)) h0
    rwa [coeff_filterNotMemIdeal, ite_eq_left (hb_notQ hcm₀_filt),
      MvPolynomial.coeff_monomial_mul', ite_eq_left le_self_add, one_mul,
      add_tsub_cancel_left] at hc
  refine ⟨p, fun h0 ↦ hh_ne (by rw [hh_eq, h0, mul_zero]), fun e he ↦ ?_, hh_eq ▸ hh_J⟩
  have he_ex : ∃ d ∈ h.support, d.filter (fun v ↦ ¬ P v) = e := by
    by_contra! hnot'
    have hc := MvPolynomial.mem_support_iff.mp he
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_zero fun d hd ↦ ?_] at hc
    · exact hc rfl
    · rw [MvPolynomial.coeff_monomial, ite_eq_right (hnot' d hd)]
  obtain ⟨d, _, rfl⟩ := he_ex
  refine Finsupp.ext fun v ↦ ?_
  by_cases hv : v ∈ a.support
  · rw [Finsupp.filter_apply_pos (fun u ↦ u ∈ a.support) _ hv, Finsupp.zero_apply,
      Finsupp.filter_apply_neg (fun u ↦ ¬ P u) d (not_not.mpr hv)]
  · rw [Finsupp.filter_apply_neg (fun u ↦ u ∈ a.support) _ hv, Finsupp.zero_apply]

/-- **Meet-irreducibility of pure variable-power ideals.** Over a commutative integral domain `R`,
every pure variable-power ideal `purePowerIdeal R a` in `MvPolynomial V R` is meet-irreducible
(`InfIrred`) in the lattice of *all* ideals (not merely monomial ideals). -/
theorem infIrred_purePowerIdeal (R : Type*) [CommRing R] [IsDomain R] {V : Type*}
    (a : V →₀ ℕ) :
    InfIrred (MvPolynomial.purePowerIdeal R a) := by
  classical
  set Q := MvPolynomial.purePowerIdeal R a
  refine ⟨isMax_iff_eq_top.not.mpr (MvPolynomial.purePowerIdeal_ne_top R a),
    fun {J₁ J₂} hQ ↦ ?_⟩
  by_contra! hnot
  obtain ⟨hne₁, hne₂⟩ := hnot
  obtain ⟨p₁, hp₁_ne, hp₁_filt, hp₁_J₁⟩ :=
    exists_shift_purePowerIdeal a (lt_of_le_of_ne (hQ.symm.trans_le inf_le_left) hne₁.symm)
  obtain ⟨p₂, hp₂_ne, hp₂_filt, hp₂_J₂⟩ :=
    exists_shift_purePowerIdeal a (lt_of_le_of_ne (hQ.symm.trans_le inf_le_right) hne₂.symm)
  let P : V → Prop := fun v ↦ v ∈ a.support
  let b : V →₀ ℕ := a.support.sum fun v ↦ Finsupp.single v (a v - 1)
  obtain ⟨e, he_supp⟩ :=
    Finset.nonempty_iff_ne_empty.mpr
      (mt MvPolynomial.support_eq_empty.mp (mul_ne_zero hp₁_ne hp₂_ne))
  obtain ⟨e₁, he₁, e₂, he₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p₁ p₂ he_supp)
  let w : MvPolynomial V R := MvPolynomial.monomial b 1 * (p₁ * p₂)
  have hw_J₁ : w ∈ J₁ := by
    have heq : w = p₂ * (MvPolynomial.monomial b 1 * p₁) := by ring
    exact heq ▸ J₁.mul_mem_left p₂ hp₁_J₁
  have hw_J₂ : w ∈ J₂ := by
    have heq : w = p₁ * (MvPolynomial.monomial b 1 * p₂) := by ring
    exact heq ▸ J₂.mul_mem_left p₁ hp₂_J₂
  have hw_Q : w ∈ Q := hQ ▸ ⟨hw_J₁, hw_J₂⟩
  have hbe_supp : b + (e₁ + e₂) ∈ w.support := by
    rw [MvPolynomial.mem_support_iff]
    change (MvPolynomial.monomial b 1 * (p₁ * p₂)).coeff (b + (e₁ + e₂)) ≠ 0
    rw [MvPolynomial.coeff_monomial_mul', ite_eq_left le_self_add, one_mul, add_tsub_cancel_left]
    exact MvPolynomial.mem_support_iff.mp he_supp
  have hbe_Q : MvPolynomial.monomial (b + (e₁ + e₂)) (1 : R) ∈ Q :=
    (MvPolynomial.isMonomialIdeal_purePowerIdeal R a).mem_iff.mp hw_Q _ hbe_supp
  rw [← MvPolynomial.mem_monomialUpperSet_iff,
    MvPolynomial.mem_monomialUpperSet_purePowerIdeal_iff] at hbe_Q
  obtain ⟨v, hv, hav⟩ := hbe_Q
  have he₁_v : e₁ v = 0 := by
    have h1 := congrArg (· v) (hp₁_filt e₁ he₁)
    rwa [Finsupp.filter_apply_pos P e₁ hv, Finsupp.zero_apply] at h1
  have he₂_v : e₂ v = 0 := by
    have h2 := congrArg (· v) (hp₂_filt e₂ he₂)
    rwa [Finsupp.filter_apply_pos P e₂ hv, Finsupp.zero_apply] at h2
  have hb_v : b v = a v - 1 := by
    change (a.support.sum fun u ↦ Finsupp.single u (a u - 1)) v = a v - 1
    rw [Finset.sum_apply', Finset.sum_eq_single v]
    · simp
    · intro u _ huv; exact Finsupp.single_eq_of_ne huv.symm
    · exact fun hnot' ↦ False.elim (hnot' hv)
  have hpos : 1 ≤ a v := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hv)
  simp only [Finsupp.add_apply, hb_v, he₁_v, he₂_v, add_zero] at hav
  omega

end IrreducibleIdeals

end Papers.arxiv_2006_16748
