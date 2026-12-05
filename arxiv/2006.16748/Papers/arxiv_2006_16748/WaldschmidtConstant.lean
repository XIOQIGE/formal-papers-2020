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

public import Mathlib.Analysis.Subadditive
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2006_16748.AssociatedSymbolicPower

/-!
# Initial Degrees and Waldschmidt Constants of Multivariate Polynomial Ideals

This module formalizes the initial degree $\alpha(I)$ and the Waldschmidt constant
$\widehat{\alpha}(I) = \lim_{s \to \infty} \alpha(I^{(s)}) / s$ of ideals in multivariate
polynomial rings, together with convergence of the defining limit for nonzero monomial ideals via
Fekete's subadditivity lemma, for `arXiv:2006.16748v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2006_16748.initialDegree`,
  `Papers.arxiv_2006_16748.initialDegree_eq_sInf_monomial`,
  `Papers.arxiv_2006_16748.initialDegree_le_of_mem_monomialUpperSet`,
  `Papers.arxiv_2006_16748.le_initialDegree_of_forall_mem_monomialUpperSet`,
  `Papers.arxiv_2006_16748.initialDegree_eq_iff`,
  `Papers.arxiv_2006_16748.initialDegree_mul_le`: initial degree $\alpha(I)$ and its monomial
  and multiplicative-subadditivity properties.
- `Papers.arxiv_2006_16748.waldschmidtConstant`,
  `Papers.arxiv_2006_16748.waldschmidtConstant_eq_of_tendsto`,
  `Papers.arxiv_2006_16748.tendsto_waldschmidtConstant`: Waldschmidt constant
  $\widehat{\alpha}(I) = \lim_{s \to \infty} \alpha(I^{(s)}) / s$ and convergence via Fekete's
  subadditivity lemma.

## Source correspondence

Corresponds to Section 2 (`main.tex` line 303) of `main.tex`
(`arXiv:2006.16748v1`): `initialDegree`, `waldschmidtConstant`, `waldschmidtConstant_eq_of_tendsto`,
`tendsto_waldschmidtConstant`.
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

section WaldschmidtConstant

/-- The initial degree $\alpha(I)$ of an ideal `I` in `MvPolynomial V R`, defined as the minimum
total degree among all nonzero homogeneous elements `f ∈ I` (`sInf` over `{n | ∃ f ∈ I, f ≠ 0 ∧
f.IsHomogeneous n}`, defaulting to `0` when `I = ⊥`). -/
noncomputable def initialDegree {V R : Type*} [CommSemiring R] (I : Ideal (MvPolynomial V R)) :
    ℕ :=
  sInf {n : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous n}

/-- Definitional unfolding of `initialDegree`. -/
theorem initialDegree_def {V R : Type*} [CommSemiring R] (I : Ideal (MvPolynomial V R)) :
    initialDegree I = sInf {n : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous n} :=
  rfl

/-- Initial degree of the unit ideal `⊤` over a nontrivial commutative semiring is `0`. -/
@[simp, grind =]
theorem initialDegree_top {V R : Type*} [CommSemiring R] [Nontrivial R] :
    initialDegree (⊤ : Ideal (MvPolynomial V R)) = 0 := by
  rw [initialDegree_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨1, Submodule.mem_top, one_ne_zero,
    MvPolynomial.isHomogeneous_one V R⟩)

/-- Initial degree of the zero ideal `⊥` is `0`. -/
@[simp, grind =]
theorem initialDegree_bot {V R : Type*} [CommSemiring R] :
    initialDegree (⊥ : Ideal (MvPolynomial V R)) = 0 := by
  rw [initialDegree_def]
  have hemp : {n : ℕ | ∃ f ∈ (⊥ : Ideal (MvPolynomial V R)), f ≠ 0 ∧ f.IsHomogeneous n} = ∅ := by
    ext n; simp
  rw [hemp, Nat.sInf_empty]

private lemma monomial_one_ne_zero_local {V R : Type*} [CommSemiring R] [Nontrivial R]
    (m : V →₀ ℕ) : MvPolynomial.monomial m (1 : R) ≠ 0 := fun h0 ↦ by
  classical
  have hc := congrArg (fun p : MvPolynomial V R ↦ p.coeff m) h0
  simp at hc

/-- For a monomial ideal `I` over a nontrivial commutative semiring `R`, `initialDegree I` equals
`sInf (Finsupp.degree '' monomialUpperSet I)`. -/
theorem initialDegree_eq_sInf_monomial {V R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I) :
    initialDegree I =
      sInf (Finsupp.degree '' (MvPolynomial.monomialUpperSet I : Set (V →₀ ℕ))) := by
  rw [initialDegree_def]
  congr 1; ext n
  simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe,
    MvPolynomial.mem_monomialUpperSet_iff]
  constructor
  · rintro ⟨f, hfI, hf_ne, hf_hom⟩
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf_ne)
    refine ⟨m, hI.mem_iff.mp hfI m hm, ?_⟩
    rw [Finsupp.degree_apply, ← hf_hom.degree_eq_sum_deg_support hm]
  · rintro ⟨m, hmI, rfl⟩
    exact ⟨MvPolynomial.monomial m 1, hmI, monomial_one_ne_zero_local m,
      MvPolynomial.isHomogeneous_monomial 1 rfl⟩

/-- If `m ∈ monomialUpperSet I` and `I` is a monomial ideal over a nontrivial commutative semiring,
then `initialDegree I ≤ m.degree`. -/
theorem initialDegree_le_of_mem_monomialUpperSet {V R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I) {m : V →₀ ℕ}
    (hm : m ∈ MvPolynomial.monomialUpperSet I) :
    initialDegree I ≤ m.degree := by
  rw [initialDegree_eq_sInf_monomial hI]
  exact Nat.sInf_le ⟨m, hm, rfl⟩

/-- If `I` is a nonzero monomial ideal over a nontrivial commutative semiring and `d ≤ m.degree`
for every `m ∈ monomialUpperSet I`, then `d ≤ initialDegree I`. -/
theorem le_initialDegree_of_forall_mem_monomialUpperSet {V R : Type*} [CommSemiring R]
    [Nontrivial R] {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hne : I ≠ ⊥) {d : ℕ} (h : ∀ m ∈ MvPolynomial.monomialUpperSet I, d ≤ m.degree) :
    d ≤ initialDegree I := by
  rw [initialDegree_eq_sInf_monomial hI]
  have hnot_bot : ∃ f ∈ I, f ≠ 0 := by
    by_contra! hzero
    exact hne (eq_bot_iff.mpr fun f hf ↦ (Submodule.mem_bot R).mpr (hzero f hf))
  obtain ⟨f, hfI, hf_ne⟩ := hnot_bot
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf_ne)
  have hne_set : (Finsupp.degree '' (MvPolynomial.monomialUpperSet I : Set (V →₀ ℕ))).Nonempty :=
    ⟨m.degree, m, MvPolynomial.mem_monomialUpperSet_iff.mpr (hI.mem_iff.mp hfI m hm), rfl⟩
  exact le_csInf hne_set (by rintro _ ⟨u, hu, rfl⟩; exact h u hu)

/-- Exact characterization of `initialDegree I = d` for a monomial ideal `I`: there exists a monic
monomial of degree `d` in `I`, and every monic monomial in `I` has degree at least `d`. -/
theorem initialDegree_eq_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {I : Ideal (MvPolynomial V R)} (hI : MvPolynomial.IsMonomialIdeal I) {d : ℕ}
    (hex : ∃ m ∈ MvPolynomial.monomialUpperSet I, m.degree = d)
    (hmin : ∀ m ∈ MvPolynomial.monomialUpperSet I, d ≤ m.degree) :
    initialDegree I = d := by
  obtain ⟨m₀, hm₀, rfl⟩ := hex
  have hne : I ≠ ⊥ := fun hbot ↦
    monomial_one_ne_zero_local m₀
      ((Submodule.mem_bot R).mp (hbot ▸ MvPolynomial.mem_monomialUpperSet_iff.mp hm₀))
  exact le_antisymm (initialDegree_le_of_mem_monomialUpperSet hI hm₀)
    (le_initialDegree_of_forall_mem_monomialUpperSet hI hne hmin)

/-- Subadditivity of initial degree under ideal multiplication over an integral domain: if `I` and
`J` each contain nonzero homogeneous elements, then
`initialDegree (I * J) ≤ initialDegree I + initialDegree J`. -/
theorem initialDegree_mul_le {V R : Type*} [CommRing R] [IsDomain R]
    {I J : Ideal (MvPolynomial V R)}
    (hI : ∃ f ∈ I, f ≠ 0 ∧ ∃ n, f.IsHomogeneous n)
    (hJ : ∃ g ∈ J, g ≠ 0 ∧ ∃ n, g.IsHomogeneous n) :
    initialDegree (I * J) ≤ initialDegree I + initialDegree J := by
  have hI_set : {n : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous n}.Nonempty := by
    obtain ⟨f, hfI, hf_ne, n, hfn⟩ := hI; exact ⟨n, f, hfI, hf_ne, hfn⟩
  have hJ_set : {n : ℕ | ∃ g ∈ J, g ≠ 0 ∧ g.IsHomogeneous n}.Nonempty := by
    obtain ⟨g, hgJ, hg_ne, n, hgn⟩ := hJ; exact ⟨n, g, hgJ, hg_ne, hgn⟩
  obtain ⟨f, hfI, hf_ne, hfn⟩ := Nat.sInf_mem hI_set
  obtain ⟨g, hgJ, hg_ne, hgn⟩ := Nat.sInf_mem hJ_set
  rw [initialDegree_def]
  exact Nat.sInf_le ⟨f * g, Ideal.mul_mem_mul hfI hgJ, mul_ne_zero hf_ne hg_ne, hfn.mul hgn⟩

/-- Antitonicity of initial degree on ideals containing nonzero homogeneous elements: if `I ≤ J`
and `I` contains a nonzero homogeneous element, then `initialDegree J ≤ initialDegree I`. -/
theorem initialDegree_anti_of_nonempty {V R : Type*} [CommSemiring R]
    {I J : Ideal (MvPolynomial V R)} (hIJ : I ≤ J)
    (hI : ∃ f ∈ I, f ≠ 0 ∧ ∃ n, f.IsHomogeneous n) :
    initialDegree J ≤ initialDegree I := by
  have hI_set : {n : ℕ | ∃ f ∈ I, f ≠ 0 ∧ f.IsHomogeneous n}.Nonempty := by
    obtain ⟨f, hfI, hf_ne, n, hfn⟩ := hI; exact ⟨n, f, hfI, hf_ne, hfn⟩
  obtain ⟨f, hfI, hf_ne, hfn⟩ := Nat.sInf_mem hI_set
  exact Nat.sInf_le ⟨f, hIJ hfI, hf_ne, hfn⟩

/-- The **Waldschmidt constant** $\widehat{\alpha}(I) = \lim_{s \to \infty} \alpha(I^{(s)}) / s$ of
an ideal `I` in `MvPolynomial V R`, defined as the limit along `Filter.atTop` of the sequence
`fun s : ℕ ↦ (initialDegree (symbolicPower I s) : ℝ) / (s : ℝ)`. -/
noncomputable def waldschmidtConstant {V R : Type*} [CommRing R]
    (I : Ideal (MvPolynomial V R)) : ℝ :=
  Filter.limUnder Filter.atTop fun s : ℕ ↦ (initialDegree (symbolicPower I s) : ℝ) / (s : ℝ)

/-- Definitional unfolding of `waldschmidtConstant`. -/
theorem waldschmidtConstant_def {V R : Type*} [CommRing R] (I : Ideal (MvPolynomial V R)) :
    waldschmidtConstant I =
      Filter.limUnder Filter.atTop fun s : ℕ ↦ (initialDegree (symbolicPower I s) : ℝ) / (s : ℝ) :=
  rfl

/-- If `(initialDegree (symbolicPower I s) : ℝ) / s` converges to `L` as `s → ∞`, then
`waldschmidtConstant I = L`. -/
theorem waldschmidtConstant_eq_of_tendsto {V R : Type*} [CommRing R]
    {I : Ideal (MvPolynomial V R)} {L : ℝ}
    (h : Filter.Tendsto (fun s : ℕ ↦ (initialDegree (symbolicPower I s) : ℝ) / (s : ℝ))
      Filter.atTop (nhds L)) :
    waldschmidtConstant I = L := by
  rw [waldschmidtConstant_def]
  exact h.limUnder_eq

/-- **Existence of the Waldschmidt constant via Fekete's subadditivity lemma.** Over a field `K`,
for any nonzero monomial ideal `I` (`I ≠ ⊥`) in `MvPolynomial V K`, the sequence
`s ↦ α(I^{(s)}) / s` converges as `s → ∞` to `waldschmidtConstant I`, which equals the infimum
`sInf ((fun s : ℕ ↦ (initialDegree (symbolicPower I s) : ℝ) / s) '' Set.Ici 1)`. -/
theorem tendsto_waldschmidtConstant {V K : Type*} [Field K]
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) (hbot : I ≠ ⊥) :
    Filter.Tendsto (fun s : ℕ ↦ (initialDegree (symbolicPower I s) : ℝ) / (s : ℝ))
      Filter.atTop (nhds (waldschmidtConstant I)) ∧
    waldschmidtConstant I =
      sInf ((fun s : ℕ ↦ (initialDegree (symbolicPower I s) : ℝ) / (s : ℝ)) '' Set.Ici 1) := by
  have hhom_sym (s : ℕ) :
      ∃ f ∈ symbolicPower I s, f ≠ 0 ∧ ∃ n, f.IsHomogeneous n := by
    have hnot_bot : ∃ f ∈ I, f ≠ 0 := by
      by_contra! hzero
      exact hbot (eq_bot_iff.mpr fun f hf ↦ (Submodule.mem_bot K).mpr (hzero f hf))
    obtain ⟨f, hfI, hf_ne⟩ := hnot_bot
    obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf_ne)
    have hmI : MvPolynomial.monomial m (1 : K) ∈ I := hI.mem_iff.mp hfI m hm
    refine ⟨(MvPolynomial.monomial m (1 : K)) ^ s,
      pow_le_symbolicPower I s (Ideal.pow_mem_pow hmI s),
      pow_ne_zero s (monomial_one_ne_zero_local m),
      m.degree * s, (MvPolynomial.isHomogeneous_monomial 1 rfl).pow s⟩
  have hsub : Subadditive (fun s : ℕ ↦ (initialDegree (symbolicPower I s) : ℝ)) := by
    intro a b
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    have h1 : initialDegree (symbolicPower I (a + b)) ≤
        initialDegree (symbolicPower I a * symbolicPower I b) := by
      obtain ⟨fa, hfa, hfa_ne, na, hna⟩ := hhom_sym a
      obtain ⟨fb, hfb, hfb_ne, nb, hnb⟩ := hhom_sym b
      exact initialDegree_anti_of_nonempty (symbolicPower_mul_le I a b)
        ⟨fa * fb, Ideal.mul_mem_mul hfa hfb, mul_ne_zero hfa_ne hfb_ne, na + nb, hna.mul hnb⟩
    have h2 : initialDegree (symbolicPower I a * symbolicPower I b) ≤
        initialDegree (symbolicPower I a) + initialDegree (symbolicPower I b) :=
      initialDegree_mul_le (hhom_sym a) (hhom_sym b)
    have hnat : initialDegree (symbolicPower I (a + b)) ≤
        initialDegree (symbolicPower I a) + initialDegree (symbolicPower I b) := h1.trans h2
    change (initialDegree (symbolicPower I (a + b)) : ℝ) ≤
      (initialDegree (symbolicPower I a) : ℝ) + (initialDegree (symbolicPower I b) : ℝ)
    exact_mod_cast hnat
  have hbdd : BddBelow (Set.range fun s : ℕ ↦ (initialDegree (symbolicPower I s) : ℝ) / s) :=
    ⟨0, by rintro _ ⟨s, rfl⟩; positivity⟩
  have htend := hsub.tendsto_lim hbdd
  have hlim_eq : waldschmidtConstant I = hsub.lim := waldschmidtConstant_eq_of_tendsto htend
  refine ⟨hlim_eq ▸ htend, ?_⟩
  rw [hlim_eq, Subadditive.lim]

end WaldschmidtConstant

end Papers.arxiv_2006_16748
