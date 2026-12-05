module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Mahmoud Chems-Eddin, "The rank of
   the 2-class group of some fields with large degree", arXiv:2001.00865 (v1),
   https://arxiv.org/abs/2001.00865, DOI: https://doi.org/10.1142/S1005386722000141. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_00865.Symbols
public import Papers.arxiv_2001_00865.Tower

import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.QuadraticForm.Global.HilbertSymbol

/-!
# Main Theorems for `arXiv:2001.00865v1`

Formalizes Theorem 1 (`thm_main`) and Theorem 2 (`thm_3`) of Chems-Eddin, *"The rank of the
2-class group of some fields with large degree"* (`arXiv:2001.00865v1`), under standard Lean
axioms.

- Main declarations: `thm_main`, `thm_3`.
- Source correspondence (`main.tex`): Theorem 1 (`main.tex:383-398`),
  Theorem 2 (`main.tex:465-468`).
- Formalization notes: None.
-/

public section

noncomputable section

namespace Papers.arxiv_2001_00865

open IsDedekindDomain NumberField NumberField.TwoPowerCyclotomic Polynomial TauCeti
open scoped NumberField Papers.arxiv_2001_00865

/-! ### 1. Common Norm-Symbol Decomposition and Ramified Place Count -/

private lemma exists_prime_liesOver_heightOneSpectrum {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ p : ℕ, p.Prime ∧ v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have hne : v.asIdeal.under ℤ ≠ ⊥ := by
    intro hbot
    have hnorm0 : v.asIdeal.absNorm ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot
    have hmem : ((v.asIdeal.absNorm : ℕ) : ℤ) ∈ v.asIdeal.under ℤ := by
      simpa [Ideal.mem_comap] using Ideal.absNorm_mem v.asIdeal
    rw [hbot, Ideal.mem_bot] at hmem
    exact hnorm0 (Int.natCast_eq_zero.mp hmem)
  let g : ℤ := Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)
  have hspan : v.asIdeal.under ℤ = Ideal.span {(g.natAbs : ℤ)} := by
    rw [← Ideal.span_singleton_generator (v.asIdeal.under ℤ)]
    exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs g)
  have hprime_span : (Ideal.span {(g.natAbs : ℤ)}).IsPrime := by rw [← hspan]; infer_instance
  have hne0 : (g.natAbs : ℤ) ≠ 0 := fun h0 ↦
    hne (by rw [hspan, h0, Ideal.span_singleton_zero])
  exact ⟨g.natAbs, Nat.prime_iff_prime_int.mpr ((Ideal.span_singleton_prime hne0).mp hprime_span),
    ⟨hspan.symm⟩⟩

/-- For odd square-free `d ≠ 0`, `p ∈ d.natAbs.primeFactors`, and a prime `v` of `K_n` lying over
`p`, the Hilbert symbol `(u, d / v)` reduces to `(u, p / v)` (`main.tex:408-412`). -/
theorem hilbertSym_unitToKField_intUnitKField_eq_prime {n : ℕ} {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd0 : d ≠ 0) {p : ℕ} (hp_mem : p ∈ d.natAbs.primeFactors)
    (hp0 : (p : ℤ) ≠ 0) (u : (𝓞 (KField n))ˣ) (v : HeightOneSpectrum (𝓞 (KField n)))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    hilbertSym v (unitToKField u) (intUnitKField n hd0) =
      hilbertSym v (unitToKField u) (intUnitKField n hp0) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : (p : ℤ) ∣ d := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp_mem)
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, rfl⟩ := hd_odd
    omega
  obtain ⟨q, hq⟩ := hp_dvd
  have hq0 : q ≠ 0 := fun h0 ↦ hd0 (by rw [hq, h0, mul_zero])
  have hq_ndvd : ¬ (p : ℤ) ∣ q := by
    rintro ⟨r, rfl⟩
    have hsq : ((p : ℤ) * (p : ℤ)) ∣ d := ⟨r, by rw [hq]; ring⟩
    rcases Int.isUnit_iff.mp (hd_sf (p : ℤ) hsq) with h1 | h1 <;> exact hp.ne_one (by omega)
  have h2_nmem : (2 : 𝓞 (KField n)) ∉ v.asIdeal := by
    intro hmem
    have hmem_Z : (2 : ℤ) ∈ v.asIdeal.under ℤ := by simpa [Ideal.mem_comap] using hmem
    rw [← v.asIdeal.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hmem_Z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.natCast_dvd.mp hmem_Z))
  have hv2 : v.valuation (KField n) 2 = 1 := by
    rw [← map_ofNat (algebraMap (𝓞 (KField n)) (KField n)) 2, v.valuation_of_algebraMap,
      v.intValuation_eq_one_iff]
    exact h2_nmem
  have hu_nmem : (u : 𝓞 (KField n)) ∉ v.asIdeal := fun hmem ↦
    v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem hmem u.isUnit)
  have hvu : v.valuation (KField n) (unitToKField u : KField n) = 1 := by
    rw [coe_unitToKField, RingOfIntegers.coe_eq_algebraMap, v.valuation_of_algebraMap,
      v.intValuation_eq_one_iff]
    exact hu_nmem
  have hq_nmem : (q : 𝓞 (KField n)) ∉ v.asIdeal := by
    intro hmem
    have hmem_Z : q ∈ v.asIdeal.under ℤ := by simpa [Ideal.mem_comap] using hmem
    rw [← v.asIdeal.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hmem_Z
    exact hq_ndvd hmem_Z
  have hvq : v.valuation (KField n) (intUnitKField n hq0 : KField n) = 1 := by
    rw [coe_intUnitKField, ← map_intCast (algebraMap (𝓞 (KField n)) (KField n)) q,
      v.valuation_of_algebraMap, v.intValuation_eq_one_iff]
    exact hq_nmem
  have hmul : intUnitKField n hd0 = intUnitKField n hp0 * intUnitKField n hq0 := by
    ext
    simp only [coe_intUnitKField, Units.val_mul, hq, Int.cast_mul]
  rw [hmul, hilbertSym_mul_right, hilbertSym_def v (unitToKField u) (intUnitKField n hq0),
    TauCeti.hilbertSymbol_unitAtFinitePlace_eq_one hv2 hvu hvq, mul_one]

/-- Ramified place count for `L_{n,d}/K_n` (`n ≥ 3`) when all prime divisors of `d` are
`≡ ±3 (mod 8)` or `≡ 9 (mod 16)`. -/
theorem ramifiedPlaceCount_LField_main {n : ℕ} (hn : 3 ≤ n) {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs)
    (hd_primes : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 3 ∨ p % 8 = 5 ∨ p % 16 = 9) :
    NumberField.ramifiedPlaceCount (KField n) (LField n d) =
      4 * (d.natAbs.primeFactors.filter fun p ↦ p % 16 = 9).card +
        2 * (d.natAbs.primeFactors.filter fun p ↦ p % 8 = 3 ∨ p % 8 = 5).card := by
  classical
  rw [ramifiedPlaceCount_LField_eq_sum (by omega : 2 ≤ n) hd_odd hd_sf hd_gt]
  let f : ℕ → ℕ := fun p ↦ (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 (KField n))).ncard
  rw [← Finset.sum_filter_add_sum_filter_not d.natAbs.primeFactors (fun p ↦ p % 16 = 9) f]
  have h9 : ∑ p ∈ d.natAbs.primeFactors.filter (fun p ↦ p % 16 = 9), f p =
      4 * (d.natAbs.primeFactors.filter fun p ↦ p % 16 = 9).card := by
    have hconst : ∀ p ∈ d.natAbs.primeFactors.filter (fun p ↦ p % 16 = 9), f p = 4 := by
      intro p hp_f
      rw [Finset.mem_filter] at hp_f
      exact ncard_primesOver_KField_eq_four_of_mod16_nine hn
        (Nat.prime_of_mem_primeFactors hp_f.1) hp_f.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  have hfilt : d.natAbs.primeFactors.filter (fun p ↦ ¬ p % 16 = 9) =
      d.natAbs.primeFactors.filter (fun p ↦ p % 8 = 3 ∨ p % 8 = 5) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hp_mem, hne9⟩
      refine ⟨hp_mem, ?_⟩
      rcases hd_primes p hp_mem with h3 | h5 | h9
      · exact Or.inl h3
      · exact Or.inr h5
      · exact absurd h9 hne9
    · rintro ⟨hp_mem, h35⟩
      exact ⟨hp_mem, fun h9 ↦ by omega⟩
  have h35 : ∑ p ∈ d.natAbs.primeFactors.filter (fun p ↦ ¬ p % 16 = 9), f p =
      2 * (d.natAbs.primeFactors.filter fun p ↦ p % 8 = 3 ∨ p % 8 = 5).card := by
    rw [hfilt]
    have hconst :
        ∀ p ∈ d.natAbs.primeFactors.filter (fun p ↦ p % 8 = 3 ∨ p % 8 = 5), f p = 2 := by
      intro p hp_f
      rw [Finset.mem_filter] at hp_f
      exact ncard_primesOver_KField_eq_two_of_mod8 hn
        (Nat.prime_of_mem_primeFactors hp_f.1) hp_f.2
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h9, h35]

/-! ### 2. Unit-Norm Subgroup Index at `n ∈ {3, 4, 5}` -/

private lemma natCard_closure_singleton_of_sq_eq_one {G : Type*} [CommGroup G]
    (hsq : ∀ x : G, x ^ 2 = 1) {g₀ : G} (hg₀ : g₀ ≠ 1) :
    Nat.card (Subgroup.closure ({g₀} : Set G)) = 2 := by
  have hinv : g₀⁻¹ = g₀ := mul_left_cancel (a := g₀) (by rw [mul_inv_cancel, ← sq, hsq])
  let K : Subgroup G :=
    { carrier := {x : G | ∃ a : Bool, x = if a then g₀ else 1}
      one_mem' := ⟨false, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a != b, by cases a <;> cases b <;> simp [← sq, hsq g₀]⟩
      inv_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a, by cases a <;> simp [hinv]⟩ }
  have hK : Subgroup.closure ({g₀} : Set G) = K := by
    apply le_antisymm
    · rw [Subgroup.closure_le]; intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact ⟨true, rfl⟩
    · rintro _ ⟨a, rfl⟩; cases a
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure rfl
  rw [hK]
  have hinj : Function.Injective (fun a : Bool ↦ (⟨if a then g₀ else 1, ⟨a, rfl⟩⟩ : K)) := by
    intro a b h
    have hval := congrArg Subtype.val h
    dsimp only at hval
    cases a <;> cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hval <;>
      first | rfl | exact absurd hval hg₀ | exact absurd hval.symm hg₀
  let e : Bool ≃ K := Equiv.ofBijective _ ⟨hinj, fun ⟨_, a, h⟩ ↦ ⟨a, Subtype.ext h.symm⟩⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma natCard_closure_pair_of_sq_eq_one {G : Type*} [CommGroup G]
    (hsq : ∀ x : G, x ^ 2 = 1) {g₀ g₁ : G} (hg₀ : g₀ ≠ 1) :
    (g₁ = 1 ∨ g₁ = g₀ → Nat.card (Subgroup.closure ({g₀, g₁} : Set G)) = 2) ∧
    (g₁ ≠ 1 ∧ g₁ ≠ g₀ → Nat.card (Subgroup.closure ({g₀, g₁} : Set G)) = 4) := by
  have hinv : ∀ x : G, x⁻¹ = x := fun x ↦
    mul_left_cancel (a := x) (by rw [mul_inv_cancel, ← sq, hsq])
  constructor
  · rintro (h1 | h_eq)
    · rw [h1]
      have hcl : Subgroup.closure ({g₀, (1 : G)} : Set G) = Subgroup.closure ({g₀} : Set G) := by
        apply le_antisymm
        · rw [Subgroup.closure_le]
          rintro x (rfl | rfl)
          · exact Subgroup.subset_closure rfl
          · exact Subgroup.one_mem _
        · exact Subgroup.closure_mono (Set.singleton_subset_iff.mpr (Or.inl rfl))
      rw [hcl]
      exact natCard_closure_singleton_of_sq_eq_one hsq hg₀
    · rw [h_eq, Set.pair_eq_singleton]
      exact natCard_closure_singleton_of_sq_eq_one hsq hg₀
  · rintro ⟨hg₁, hg₀₁⟩
    have h1p : (1 : G) ≠ g₀ * g₁ := fun h ↦ hg₀₁ <|
      (calc g₀ = g₀ * (g₀ * g₁) := by rw [← h, mul_one]
        _ = g₀ ^ 2 * g₁ := by rw [← mul_assoc, sq]
        _ = g₁ := by rw [hsq g₀, one_mul]).symm
    have h0p : g₀ ≠ g₀ * g₁ := fun h ↦ hg₁ (mul_left_cancel (a := g₀) (by simpa using h)).symm
    have h1p' : g₁ ≠ g₀ * g₁ := fun h ↦ hg₀ (mul_right_cancel (b := g₁) (by simpa using h)).symm
    let K : Subgroup G :=
      { carrier := {x : G | ∃ p : Bool × Bool,
          x = (if p.1 then g₀ else 1) * (if p.2 then g₁ else 1)}
        one_mem' := ⟨(false, false), by simp⟩
        mul_mem' := by
          rintro _ _ ⟨⟨a₁, b₁⟩, rfl⟩ ⟨⟨a₂, b₂⟩, rfl⟩
          refine ⟨(a₁ != a₂, b₁ != b₂), ?_⟩
          rw [mul_mul_mul_comm]
          cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [← sq, hsq]
        inv_mem' := by
          rintro _ ⟨⟨a, b⟩, rfl⟩; exact ⟨(a, b), by rw [mul_inv, hinv, hinv, mul_comm]⟩ }
    have hK : Subgroup.closure ({g₀, g₁} : Set G) = K := by
      apply le_antisymm
      · rw [Subgroup.closure_le]; rintro x (rfl | rfl)
        · exact ⟨(true, false), by simp⟩
        · exact ⟨(false, true), by simp⟩
      · rintro _ ⟨⟨a, b⟩, rfl⟩
        cases a <;> cases b
        · simp
        · simpa using Subgroup.subset_closure (Or.inr rfl)
        · simpa using Subgroup.subset_closure (Or.inl rfl)
        · simpa using Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl rfl))
            (Subgroup.subset_closure (Or.inr rfl))
    rw [hK]
    have hinj : Function.Injective (fun p : Bool × Bool ↦
        (⟨(if p.1 then g₀ else 1) * (if p.2 then g₁ else 1), ⟨p, rfl⟩⟩ : K)) := by
      rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have hval := congrArg Subtype.val h
      dsimp only at hval
      cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] at hval <;>
        try simp only [mul_one, one_mul] at hval
      all_goals first
        | rfl | exact absurd hval hg₁ | exact absurd hval hg₁.symm | exact absurd hval hg₀
        | exact absurd hval hg₀.symm | exact absurd hval hg₀₁ | exact absurd hval hg₀₁.symm
        | exact absurd hval h1p | exact absurd hval h1p.symm | exact absurd hval h0p
        | exact absurd hval h0p.symm | exact absurd hval h1p' | exact absurd hval h1p'.symm
    let e : Bool × Bool ≃ K := Equiv.ofBijective _ ⟨hinj, fun ⟨_, p, h⟩ ↦ ⟨p, Subtype.ext h.symm⟩⟩
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool]

private def chosenPlacePair (n p : ℕ) (hp : p.Prime) :
    {v : HeightOneSpectrum (𝓞 (KField n)) // v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})} :=
  have hp_span_ne_bot : Ideal.span {(p : ℤ)} ≠ ⊥ :=
    mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  have _ : (Ideal.span {(p : ℤ)}).IsMaximal := hp_prime.isMaximal hp_span_ne_bot
  let Q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 (KField n)) := Classical.choice inferInstance
  have _ : Q.1.LiesOver (Ideal.span {(p : ℤ)}) := Q.2.2
  ⟨⟨Q.1, Q.2.1, Ideal.ne_bot_of_liesOver_of_ne_bot hp_span_ne_bot Q.1⟩, Q.2.2⟩

/-- For `n ∈ {3, 4, 5}` and odd square-free `d` (`1 < |d|`) whose prime divisors are
`≡ ±3 (mod 8)` or `≡ 9 (mod 16)`, computes `(E_{K_n} : E_{K_n} ∩ N(L_{n,d}^*))`. -/
theorem index_normUnitsSubgroup_LField_main {n : ℕ} (hn3 : 3 ≤ n) (hn5 : n ≤ 5)
    {d : ℤ} (hd_odd : Odd d) (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs)
    (hd_primes : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 3 ∨ p % 8 = 5 ∨ p % 16 = 9) :
    (NumberField.normUnitsSubgroup (KField n) (LField n d)).index =
      if (∀ p ∈ d.natAbs.primeFactors,
          (if p % 8 = 5 then (1 : ℤˣ)
            else if p % 8 = 3 then -1 else -(quarticResidueTwo p)) = 1) ∨
        (∀ p ∈ d.natAbs.primeFactors,
          (if p % 8 = 5 then (1 : ℤˣ)
            else if p % 8 = 3 then -1 else -(quarticResidueTwo p)) = -1)
      then 2 else 4 := by
  let S := {p : ℕ // p ∈ d.natAbs.primeFactors}
  let vp : S → HeightOneSpectrum (𝓞 (KField n)) := fun p ↦
    (chosenPlacePair n p.1 (Nat.prime_of_mem_primeFactors p.2)).1
  have hvp_over : ∀ p : S, (vp p).asIdeal.LiesOver (Ideal.span {(p.1 : ℤ)}) := fun p ↦
    (chosenPlacePair n p.1 (Nat.prime_of_mem_primeFactors p.2)).2
  let hp0 : ∀ p : S, (p.1 : ℤ) ≠ 0 := fun p ↦
    Int.natCast_ne_zero.mpr (Nat.prime_of_mem_primeFactors p.2).ne_zero
  let Φ : (𝓞 (KField n))ˣ →* (S → ℤˣ) :=
    { toFun := fun u p ↦ hilbertSym (vp p) (unitToKField u) (intUnitKField n (hp0 p))
      map_one' := by funext p; simp
      map_mul' := fun u w ↦ by funext p; simp }
  have hzeta : ∀ (p : S) (v : HeightOneSpectrum (𝓞 (KField n)))
      [v.asIdeal.LiesOver (Ideal.span {(p.1 : ℤ)})],
      hilbertSym v (unitToKField (twoPowZetaUnit n)) (intUnitKField n (hp0 p)) = -1 := by
    intro p v hv
    have hp := Nat.prime_of_mem_primeFactors p.2
    rcases hd_primes p.1 p.2 with h3 | h5 | h9
    · exact (lemma5_hilbertSym_mod8 hn3 hp v).2 h3 |>.1
    · exact (lemma5_hilbertSym_mod8 hn3 hp v).1 h5 |>.1
    · exact (lemma6_hilbertSym_mod16_nine hn3 hp h9 odd_one v).1
  have hxi : ∀ (p : S) (v : HeightOneSpectrum (𝓞 (KField n)))
      [v.asIdeal.LiesOver (Ideal.span {(p.1 : ℤ)})] {k : ℕ}, Odd k →
      hilbertSym v (unitToKField (xiUnit n k)) (intUnitKField n (hp0 p)) =
        if k % 8 = 3 ∨ k % 8 = 5 then
          (if p.1 % 8 = 5 then (1 : ℤˣ)
            else if p.1 % 8 = 3 then -1 else -(quarticResidueTwo p.1))
        else 1 := by
    intro p v hv k hk_odd
    have hp := Nat.prime_of_mem_primeFactors p.2
    rcases hd_primes p.1 p.2 with h3 | h5 | h9
    · have hval := (lemma5_hilbertSym_mod8 hn3 hp v).2 h3 |>.2 hk_odd
      have hne5 : p.1 % 8 ≠ 5 := by omega
      split_ifs <;> simp_all
    · have hval := (lemma5_hilbertSym_mod8 hn3 hp v).1 h5 |>.2 hk_odd
      split_ifs <;> simp_all
    · have hval := (lemma6_hilbertSym_mod16_nine hn3 hp h9 hk_odd v).2
      have hne5 : p.1 % 8 ≠ 5 := by omega
      have hne3 : p.1 % 8 ≠ 3 := by omega
      split_ifs <;> simp_all
  have hindep : ∀ (p : S) (v : HeightOneSpectrum (𝓞 (KField n)))
      [v.asIdeal.LiesOver (Ideal.span {(p.1 : ℤ)})] (u : (𝓞 (KField n))ˣ),
      hilbertSym v (unitToKField u) (intUnitKField n (hp0 p)) = Φ u p := by
    intro p v hv u
    have _ : (vp p).asIdeal.LiesOver (Ideal.span {(p.1 : ℤ)}) := hvp_over p
    let ψ₁ : (𝓞 (KField n))ˣ →* ℤˣ :=
      { toFun := fun w ↦ hilbertSym v (unitToKField w) (intUnitKField n (hp0 p))
        map_one' := by simp
        map_mul' := fun a b ↦ by simp }
    let ψ₂ : (𝓞 (KField n))ˣ →* ℤˣ :=
      { toFun := fun w ↦ hilbertSym (vp p) (unitToKField w) (intUnitKField n (hp0 p))
        map_one' := by simp
        map_mul' := fun a b ↦ by simp }
    have htop : (⊤ : Subgroup (𝓞 (KField n))ˣ) ≤ MonoidHom.eqLocus ψ₁ ψ₂ := by
      rw [unitGroup_KField_eq_closure_of_le_five hn3 hn5]
      refine sup_le ?_ ?_
      · rw [Subgroup.zpowers_le]
        change hilbertSym v (unitToKField (twoPowZetaUnit n)) (intUnitKField n (hp0 p)) =
          hilbertSym (vp p) (unitToKField (twoPowZetaUnit n)) (intUnitKField n (hp0 p))
        rw [hzeta p v, hzeta p (vp p)]
      · rw [Subgroup.closure_le]
        rintro _ ⟨k, hk_odd, _, _, rfl⟩
        change hilbertSym v (unitToKField (xiUnit n k)) (intUnitKField n (hp0 p)) =
          hilbertSym (vp p) (unitToKField (xiUnit n k)) (intUnitKField n (hp0 p))
        rw [hxi p v hk_odd, hxi p (vp p) hk_odd]
    exact htop (trivial : u ∈ ⊤)
  have hd0 : d ≠ 0 := by omega
  have hker : Φ.ker = NumberField.normUnitsSubgroup (KField n) (LField n d) := by
    ext u
    rw [MonoidHom.mem_ker,
      remark1_mem_normUnitsSubgroup_iff (by omega : 2 ≤ n) hd_odd hd_sf hd_gt]
    constructor
    · intro hu v hv_d
      obtain ⟨p, hp, hv_over⟩ := exists_prime_liesOver_heightOneSpectrum v
      have _ : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hv_over
      have hp_dvd : (p : ℤ) ∣ d := by
        have hd_Z : d ∈ v.asIdeal.under ℤ := by simpa [Ideal.mem_comap] using hv_d
        rwa [← v.asIdeal.over_def (Ideal.span {(p : ℤ)}), Ideal.mem_span_singleton] at hd_Z
      have hp_mem : p ∈ d.natAbs.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd.mp hp_dvd, by omega⟩
      have hp0_p : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
      rw [hilbertSym_unitToKField_intUnitKField_eq_prime hd_odd hd_sf hd0 hp_mem hp0_p u v,
        hindep ⟨p, hp_mem⟩ v u, hu]
      rfl
    · intro hu
      funext p
      have _ : (vp p).asIdeal.LiesOver (Ideal.span {(p.1 : ℤ)}) := hvp_over p
      have hp_mem_vp : (p.1 : 𝓞 (KField n)) ∈ (vp p).asIdeal := by
        have hmem : (p.1 : ℤ) ∈ Ideal.span {(p.1 : ℤ)} := Ideal.subset_span rfl
        rw [(vp p).asIdeal.over_def (Ideal.span {(p.1 : ℤ)})] at hmem
        simpa [Ideal.mem_comap] using hmem
      have hd_mem_vp : (d : 𝓞 (KField n)) ∈ (vp p).asIdeal := by
        obtain ⟨q, hq⟩ := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors p.2)
        rw [hq, Int.cast_mul, Int.cast_natCast]
        exact (vp p).asIdeal.mul_mem_right _ hp_mem_vp
      change hilbertSym (vp p) (unitToKField u) (intUnitKField n (hp0 p)) = 1
      rw [← hilbertSym_unitToKField_intUnitKField_eq_prime hd_odd hd_sf hd0 p.2 (hp0 p) u (vp p)]
      exact hu (vp p) hd_mem_vp
  have hidx :
      (NumberField.normUnitsSubgroup (KField n) (LField n d)).index = Nat.card Φ.range := by
    rw [← hker, Subgroup.index_eq_card]
    exact Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv
  let g₀ : S → ℤˣ := Φ (twoPowZetaUnit n)
  let g₁ : S → ℤˣ := Φ (xiUnit n 3)
  have hg₀_eq : g₀ = fun _ : S ↦ (-1 : ℤˣ) := by
    funext p
    have _ : (vp p).asIdeal.LiesOver (Ideal.span {(p.1 : ℤ)}) := hvp_over p
    exact hzeta p (vp p)
  have hg₁_eq : g₁ = fun p : S ↦
      if p.1 % 8 = 5 then (1 : ℤˣ)
      else if p.1 % 8 = 3 then -1 else -(quarticResidueTwo p.1) := by
    funext p
    have _ : (vp p).asIdeal.LiesOver (Ideal.span {(p.1 : ℤ)}) := hvp_over p
    change hilbertSym (vp p) (unitToKField (xiUnit n 3)) _ = _
    simpa using hxi p (vp p) (by decide : Odd 3)
  have hxi_eval : ∀ {k : ℕ}, Odd k →
      Φ (xiUnit n k) = if k % 8 = 3 ∨ k % 8 = 5 then g₁ else 1 := by
    intro k hk_odd
    funext p
    have _ : (vp p).asIdeal.LiesOver (Ideal.span {(p.1 : ℤ)}) := hvp_over p
    change hilbertSym (vp p) (unitToKField (xiUnit n k)) _ = _
    rw [hxi p (vp p) hk_odd]
    by_cases h35 : k % 8 = 3 ∨ k % 8 = 5
    · simp [h35, hg₁_eq]
    · simp [h35]
  have hrange : Φ.range = Subgroup.closure ({g₀, g₁} : Set (S → ℤˣ)) := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      have htop : (⊤ : Subgroup (𝓞 (KField n))ˣ) ≤
          (Subgroup.closure ({g₀, g₁} : Set (S → ℤˣ))).comap Φ := by
        rw [unitGroup_KField_eq_closure_of_le_five hn3 hn5]
        refine sup_le (Subgroup.zpowers_le.mpr (Subgroup.subset_closure (Or.inl rfl))) ?_
        rw [Subgroup.closure_le]
        rintro _ ⟨k, hk_odd, _, _, rfl⟩
        change Φ (xiUnit n k) ∈ Subgroup.closure ({g₀, g₁} : Set (S → ℤˣ))
        rw [hxi_eval hk_odd]
        split_ifs
        · exact Subgroup.subset_closure (Or.inr rfl)
        · exact Subgroup.one_mem _
      exact htop (trivial : u ∈ ⊤)
    · rw [Subgroup.closure_le]
      rintro x (rfl | rfl)
      · exact ⟨twoPowZetaUnit n, rfl⟩
      · exact ⟨xiUnit n 3, rfl⟩
  have hg₀_ne : g₀ ≠ 1 := by
    obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd hd_gt.ne'
    have hp₀ : p₀ ∈ d.natAbs.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, by omega⟩
    intro h1
    have hval := congrFun h1 ⟨p₀, hp₀⟩
    rw [hg₀_eq] at hval
    dsimp only [Pi.one_apply] at hval
    exact absurd hval (by decide)
  have hsq : ∀ x : S → ℤˣ, x ^ 2 = 1 := fun x ↦ by
    funext p; rw [sq]; exact Int.units_mul_self (x p)
  have hcard := natCard_closure_pair_of_sq_eq_one hsq (g₁ := g₁) hg₀_ne
  have hequiv : (g₁ = 1 ∨ g₁ = g₀) ↔
      (∀ p ∈ d.natAbs.primeFactors,
        (if p % 8 = 5 then (1 : ℤˣ)
          else if p % 8 = 3 then -1 else -(quarticResidueTwo p)) = 1) ∨
      (∀ p ∈ d.natAbs.primeFactors,
        (if p % 8 = 5 then (1 : ℤˣ)
          else if p % 8 = 3 then -1 else -(quarticResidueTwo p)) = -1) := by
    simp only [hg₀_eq, hg₁_eq, funext_iff, Pi.one_apply]
    exact or_congr Subtype.forall Subtype.forall
  rw [hidx, hrange]
  split_ifs with h
  · exact hcard.1 (hequiv.mpr h)
  · exact hcard.2 (not_or.mp (mt hequiv.mp h))

/-! ### 3. Theorems 1 and 2 (`thm_main` and `thm_3`) -/

private lemma twoRank_LField_main_formula {n : ℕ} (hn : 3 ≤ n) {d : ℤ} (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_gt : 1 < d.natAbs)
    (hd_primes : ∀ p ∈ d.natAbs.primeFactors, p % 8 = 3 ∨ p % 8 = 5 ∨ p % 16 = 9) :
    let r := (d.natAbs.primeFactors.filter fun p ↦ p % 8 = 3 ∨ p % 8 = 5).card
    let q := (d.natAbs.primeFactors.filter fun p ↦ p % 16 = 9).card
    let t := 4 * q + 2 * r
    let e₀ := if (∀ p ∈ d.natAbs.primeFactors,
          (if p % 8 = 5 then (1 : ℤˣ)
            else if p % 8 = 3 then -1 else -(quarticResidueTwo p)) = 1) ∨
        (∀ p ∈ d.natAbs.primeFactors,
          (if p % 8 = 5 then (1 : ℤˣ)
            else if p % 8 = 3 then -1 else -(quarticResidueTwo p)) = -1)
      then 1 else 2
    ClassGroup.twoRank (𝓞 (LField n d)) = t - 1 - e₀ := by
  intro r q t e₀
  have hle5 : ∀ m : ℕ, 3 ≤ m → m ≤ 5 →
      ClassGroup.twoRank (𝓞 (LField m d)) = t - 1 - e₀ := by
    intro m hm3 hm5
    have hidx := index_normUnitsSubgroup_LField_main hm3 hm5 hd_odd hd_sf hd_gt hd_primes
    have hpow : (NumberField.normUnitsSubgroup (KField m) (LField m d)).index = 2 ^ e₀ := by
      rw [hidx]
      dsimp only [e₀]
      split_ifs <;> norm_num
    rw [lemma3_twoRank_LField m hd_odd hd_sf hd_gt hpow,
      ramifiedPlaceCount_LField_main hm3 hd_odd hd_sf hd_gt hd_primes]
  have h34 : ClassGroup.twoRank (𝓞 (LField 3 d)) =
      ClassGroup.twoRank (𝓞 (LField 4 d)) := by
    rw [hle5 3 (by decide) (by decide), hle5 4 (by decide) (by decide)]
  rw [lemma1_fukuda_LField hd_odd hd_sf (by decide : 2 ≤ 3) h34 hn,
    hle5 3 (by decide) (by decide)]

private lemma two_le_card_primeFactors_of_not_prime {d : ℤ} (hd2 : 2 < d)
    (hd_sf : Squarefree d) (hd_comp : ¬ Prime d) :
    2 ≤ d.natAbs.primeFactors.card := by
  by_contra hlt
  have hne : d.natAbs.primeFactors.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt Nat.primeFactors_eq_empty.mp (by omega))
  have hcard1 : d.natAbs.primeFactors.card = 1 := by have hpos := hne.card_pos; omega
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hp : p.Prime :=
    Nat.prime_of_mem_primeFactors (by rw [hp_eq]; exact Finset.mem_singleton_self p)
  have hnat_sf : Squarefree d.natAbs := by
    intro k hk
    have hkZ : ((k : ℤ) * (k : ℤ)) ∣ d := by
      obtain ⟨m, hm⟩ := hk
      have hd_eq : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (by omega)
      refine ⟨(m : ℤ), ?_⟩
      rw [← hd_eq, hm]; push_cast; ring
    rcases Int.isUnit_iff.mp (hd_sf (k : ℤ) hkZ) with h1 | h1 <;>
      [exact Nat.isUnit_iff.mpr (by omega); exact absurd h1 (by omega)]
  have hprod := Nat.prod_primeFactors_of_squarefree hnat_sf
  rw [hp_eq, Finset.prod_singleton] at hprod
  have hd_eq : d = (p : ℤ) := by
    have : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg (by omega)
    omega
  exact hd_comp (hd_eq ▸ Nat.prime_iff_prime_int.mp hp)

private lemma twoRank_dichotomy {rank t : ℕ} {P Q R : Prop} [Decidable R]
    (ht : 4 ≤ t) (hnotQ : ¬ Q) (hR : R ↔ Q ∨ P) (hrank : rank = t - 1 - if R then 1 else 2) :
    (rank = t - 2 ∨ rank = t - 3) ∧ (rank = t - 3 ↔ ¬ P) := by
  by_cases hP : P
  · have hval : rank = t - 2 := by
      rw [hrank, ite_eq_left_iff.mpr fun h ↦ absurd (hR.mpr (Or.inr hP)) h]; omega
    exact ⟨Or.inl hval, hval ▸ ⟨fun h ↦ by omega, fun hnot ↦ absurd hP hnot⟩⟩
  · have hval : rank = t - 3 := by
      rw [hrank, ite_eq_right_iff.mpr fun h ↦ absurd (hR.mp h) (not_or.mpr ⟨hnotQ, hP⟩)]; omega
    exact ⟨Or.inr hval, hval ▸ ⟨fun _ ↦ hP, fun _ ↦ rfl⟩⟩

/-- **Theorem 1 (`main.tex:383-398`)**: computation of the 2-rank of `Cl(L_{n,d})` for `n ≥ 3`
and odd composite square-free `d > 2` whose prime divisors are `≡ ±3 (mod 8)` or `≡ 9 (mod 16)`.
-/
theorem thm_main {n : ℕ} (hn : 3 ≤ n) {d : ℤ} (hd2 : 2 < d) (hd_odd : Odd d)
    (hd_sf : Squarefree d) (hd_comp : ¬ Prime d)
    (hd_primes : ∀ p ∈ d.natAbs.primeFactors,
      p % 8 = 3 ∨ p % 8 = 5 ∨ p % 16 = 9) :
    let r := (d.natAbs.primeFactors.filter fun p ↦ p % 8 = 3 ∨ p % 8 = 5).card
    let q := (d.natAbs.primeFactors.filter fun p ↦ p % 16 = 9).card
    let t := 4 * q + 2 * r
    ((∃ p₁ ∈ d.natAbs.primeFactors, ∃ p₂ ∈ d.natAbs.primeFactors,
        p₁ % 8 = 5 ∧ p₂ % 8 = 3) →
      ClassGroup.twoRank (𝓞 (LField n d)) = t - 3) ∧
    ((∃ p₀ ∈ d.natAbs.primeFactors, p₀ % 8 = 3) →
      (∀ p ∈ d.natAbs.primeFactors, p % 8 ≠ 5) →
      (ClassGroup.twoRank (𝓞 (LField n d)) = t - 2 ∨
        ClassGroup.twoRank (𝓞 (LField n d)) = t - 3) ∧
      (ClassGroup.twoRank (𝓞 (LField n d)) = t - 3 ↔
        ∃ p ∈ d.natAbs.primeFactors, p % 8 = 1 ∧ quarticResidueTwo p = -1)) ∧
    ((∃ p₀ ∈ d.natAbs.primeFactors, p₀ % 8 = 5) →
      (∀ p ∈ d.natAbs.primeFactors, p % 8 ≠ 3) →
      (ClassGroup.twoRank (𝓞 (LField n d)) = t - 2 ∨
        ClassGroup.twoRank (𝓞 (LField n d)) = t - 3) ∧
      (ClassGroup.twoRank (𝓞 (LField n d)) = t - 3 ↔
        ∃ p ∈ d.natAbs.primeFactors, p % 8 = 1 ∧ quarticResidueTwo p = 1)) ∧
    ((∀ p ∈ d.natAbs.primeFactors, p % 16 = 9) →
      (ClassGroup.twoRank (𝓞 (LField n d)) = 4 * q - 2 ∨
        ClassGroup.twoRank (𝓞 (LField n d)) = 4 * q - 3) ∧
      (ClassGroup.twoRank (𝓞 (LField n d)) = 4 * q - 3 ↔
        ∃ p₁ ∈ d.natAbs.primeFactors, ∃ p₂ ∈ d.natAbs.primeFactors,
          quarticResidueTwo p₁ = 1 ∧ quarticResidueTwo p₂ = -1)) := by
  intro r q t
  have hd_gt : 1 < d.natAbs := by omega
  have hrank := twoRank_LField_main_formula hn hd_odd hd_sf hd_gt hd_primes
  dsimp only at hrank
  let chi : ℕ → ℤˣ := fun p ↦
    if p % 8 = 5 then 1 else if p % 8 = 3 then -1 else -(quarticResidueTwo p)
  have hrq_card : q + r = d.natAbs.primeFactors.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := d.natAbs.primeFactors)
      (fun p ↦ p % 16 = 9)
    have hfilt : d.natAbs.primeFactors.filter (fun p ↦ ¬ p % 16 = 9) =
        d.natAbs.primeFactors.filter (fun p ↦ p % 8 = 3 ∨ p % 8 = 5) := by
      ext p; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp_mem, hne9⟩ ↦ ⟨hp_mem, by
        rcases hd_primes p hp_mem with h3 | h5 | h9
        · exact Or.inl h3
        · exact Or.inr h5
        · exact absurd h9 hne9⟩, fun ⟨hp_mem, h35⟩ ↦ ⟨hp_mem, fun h9 ↦ by omega⟩⟩
    dsimp only [q, r]; rwa [← hfilt]
  have h2le := two_le_card_primeFactors_of_not_prime hd2 hd_sf hd_comp
  have ht4 : 4 ≤ t := by dsimp only [t]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨p₁, hp₁, p₂, hp₂, hp₁5, hp₂3⟩
    have hne : ¬ ((∀ p ∈ d.natAbs.primeFactors, chi p = 1) ∨
        (∀ p ∈ d.natAbs.primeFactors, chi p = -1)) := by
      rintro (h1 | hm1)
      · exact absurd (h1 p₂ hp₂) (by simp [chi, hp₂3])
      · exact absurd (hm1 p₁ hp₁) (by simp [chi, hp₁5])
    rw [hrank, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    change t - 1 - 2 = t - 3; omega
  · rintro ⟨p₀, hp₀, hp₀3⟩ hn5
    have hnot1 : ¬ (∀ p ∈ d.natAbs.primeFactors, chi p = 1) := fun h1 ↦
      absurd (h1 p₀ hp₀) (by simp [chi, hp₀3])
    have hiff : (¬ ∀ p ∈ d.natAbs.primeFactors, chi p = -1) ↔
        ∃ p ∈ d.natAbs.primeFactors, p % 8 = 1 ∧ quarticResidueTwo p = -1 := by
      constructor
      · intro hnot; push Not at hnot; obtain ⟨p, hp_mem, hne_neg⟩ := hnot
        rcases hd_primes p hp_mem with h3 | h5 | h9
        · exact absurd (by simp [chi, h3] : chi p = -1) hne_neg
        · exact absurd h5 (hn5 p hp_mem)
        · have hne5 : p % 8 ≠ 5 := by omega
          have hne3 : p % 8 ≠ 3 := by omega
          have hchi_p : chi p = -(quarticResidueTwo p) := by simp [chi, hne5, hne3]
          rw [hchi_p] at hne_neg
          rcases Int.units_eq_one_or (quarticResidueTwo p) with hq1 | hqm1
          · exact absurd (by rw [hq1]) hne_neg
          · exact ⟨p, hp_mem, by omega, hqm1⟩
      · rintro ⟨p, hp_mem, _, hqm1⟩ h_all
        have hne5 : p % 8 ≠ 5 := by omega
        have hne3 : p % 8 ≠ 3 := by omega
        exact absurd (h_all p hp_mem) (by simp [chi, hne5, hne3, hqm1])
    have h2 := twoRank_dichotomy ht4 hnot1 Iff.rfl (show ClassGroup.twoRank
      (𝓞 (LField n d)) = t - 1 - if _ then 1 else 2 from hrank)
    exact ⟨h2.1, h2.2.trans hiff⟩
  · rintro ⟨p₀, hp₀, hp₀5⟩ hn3
    have hnotm1 : ¬ (∀ p ∈ d.natAbs.primeFactors, chi p = -1) := fun hm1 ↦
      absurd (hm1 p₀ hp₀) (by simp [chi, hp₀5])
    have hiff : (¬ ∀ p ∈ d.natAbs.primeFactors, chi p = 1) ↔
        ∃ p ∈ d.natAbs.primeFactors, p % 8 = 1 ∧ quarticResidueTwo p = 1 := by
      constructor
      · intro hnot; push Not at hnot; obtain ⟨p, hp_mem, hne_one⟩ := hnot
        rcases hd_primes p hp_mem with h3 | h5 | h9
        · exact absurd h3 (hn3 p hp_mem)
        · exact absurd (by simp [chi, h5] : chi p = 1) hne_one
        · have hne5 : p % 8 ≠ 5 := by omega
          have hne3 : p % 8 ≠ 3 := by omega
          have hchi_p : chi p = -(quarticResidueTwo p) := by simp [chi, hne5, hne3]
          rw [hchi_p] at hne_one
          rcases Int.units_eq_one_or (quarticResidueTwo p) with hq1 | hqm1
          · exact ⟨p, hp_mem, by omega, hq1⟩
          · exact absurd (by rw [hqm1, neg_neg]) hne_one
      · rintro ⟨p, hp_mem, _, hq1⟩ h_all
        have hne5 : p % 8 ≠ 5 := by omega
        have hne3 : p % 8 ≠ 3 := by omega
        exact absurd (h_all p hp_mem) (by simp [chi, hne5, hne3, hq1])
    have h3 := twoRank_dichotomy ht4 hnotm1 or_comm (show ClassGroup.twoRank
      (𝓞 (LField n d)) = t - 1 - if _ then 1 else 2 from hrank)
    exact ⟨h3.1, h3.2.trans hiff⟩
  · intro hall9
    have hr0 : r = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp_mem h35; have h9 := hall9 p hp_mem; omega
    have ht_eq : 4 * q + 2 * r = 4 * q := by rw [hr0]; omega
    have h4q : 8 ≤ 4 * q := by omega
    have hchi9 : ∀ p ∈ d.natAbs.primeFactors, chi p = -(quarticResidueTwo p) := by
      intro p hp_mem; have h9 := hall9 p hp_mem
      have hne5 : p % 8 ≠ 5 := by omega
      have hne3 : p % 8 ≠ 3 := by omega
      simp [chi, hne5, hne3]
    have hiff : ¬ ((∀ p ∈ d.natAbs.primeFactors, chi p = 1) ∨
          (∀ p ∈ d.natAbs.primeFactors, chi p = -1)) ↔
        ∃ p₁ ∈ d.natAbs.primeFactors, ∃ p₂ ∈ d.natAbs.primeFactors,
          quarticResidueTwo p₁ = 1 ∧ quarticResidueTwo p₂ = -1 := by
      constructor
      · intro hnot; rw [not_or] at hnot; obtain ⟨hnot1, hnotm1⟩ := hnot
        push Not at hnot1 hnotm1
        obtain ⟨p₁, hp₁, hne1⟩ := hnot1; obtain ⟨p₂, hp₂, hnem1⟩ := hnotm1
        rw [hchi9 p₁ hp₁] at hne1; rw [hchi9 p₂ hp₂] at hnem1
        refine ⟨p₁, hp₁, p₂, hp₂, ?_, ?_⟩
        · rcases Int.units_eq_one_or (quarticResidueTwo p₁) with h | h
          · exact h
          · exact absurd (by rw [h, neg_neg]) hne1
        · rcases Int.units_eq_one_or (quarticResidueTwo p₂) with h | h
          · exact absurd (by rw [h]) hnem1
          · exact h
      · rintro ⟨p₁, hp₁, p₂, hp₂, hq1, hqm1⟩ (h1 | hm1)
        · have hp1 := h1 p₁ hp₁
          rw [hchi9 p₁ hp₁, hq1] at hp1
          exact absurd hp1 (by decide)
        · have hp2 := hm1 p₂ hp₂
          rw [hchi9 p₂ hp₂, hqm1, neg_neg] at hp2
          exact absurd hp2 (by decide)
    have hrank4 : ClassGroup.twoRank (𝓞 (LField n d)) =
        4 * q - 1 - if (∀ p ∈ d.natAbs.primeFactors, chi p = 1) ∨
          (∀ p ∈ d.natAbs.primeFactors, chi p = -1) then 1 else 2 := by
      change ClassGroup.twoRank (𝓞 (LField n d)) =
        4 * q + 2 * r - 1 - if _ then 1 else 2 at hrank
      rwa [ht_eq] at hrank
    have h4 := twoRank_dichotomy (by omega : 4 ≤ 4 * q) id
      ⟨Or.inr, fun h ↦ h.elim False.elim id⟩ hrank4
    exact ⟨h4.1, h4.2.trans hiff⟩

/-- **Theorem 2 (`main.tex:465-468`)**: for `n ≥ 3` and prime `p ≡ 9 (mod 16)`,
`rk_2(Cl(L_{n,p})) = 2`. -/
theorem thm_3 {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hp16 : p % 16 = 9) :
    ClassGroup.twoRank (𝓞 (LField n (p : ℤ))) = 2 := by
  have hd_odd : Odd (p : ℤ) := Int.odd_iff.mpr (by omega)
  have hd_sf : Squarefree (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).squarefree
  have hd_gt : 1 < (p : ℤ).natAbs := by simpa using hp.one_lt
  have hpf : (p : ℤ).natAbs.primeFactors = {p} := by simpa using hp.primeFactors
  have hd_primes : ∀ q ∈ (p : ℤ).natAbs.primeFactors,
      q % 8 = 3 ∨ q % 8 = 5 ∨ q % 16 = 9 := fun q hq ↦
    Or.inr (Or.inr ((Finset.mem_singleton.mp (hpf ▸ hq)) ▸ hp16))
  have hrank := twoRank_LField_main_formula hn hd_odd hd_sf hd_gt hd_primes
  dsimp only at hrank
  have hr0 : ((p : ℤ).natAbs.primeFactors.filter fun q ↦ q % 8 = 3 ∨ q % 8 = 5).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q hq h35; rw [hpf, Finset.mem_singleton] at hq; omega
  have hq1 : ((p : ℤ).natAbs.primeFactors.filter fun q ↦ q % 16 = 9).card = 1 := by
    rw [hpf, Finset.filter_true_of_mem (fun q hq ↦ by rw [Finset.mem_singleton.mp hq, hp16]),
      Finset.card_singleton]
  have he1 :
      ((∀ q ∈ (p : ℤ).natAbs.primeFactors,
          (if q % 8 = 5 then (1 : ℤˣ)
            else if q % 8 = 3 then -1 else -(quarticResidueTwo q)) = 1) ∨
        (∀ q ∈ (p : ℤ).natAbs.primeFactors,
          (if q % 8 = 5 then (1 : ℤˣ)
            else if q % 8 = 3 then -1 else -(quarticResidueTwo q)) = -1)) := by
    rcases Int.units_eq_one_or (-(quarticResidueTwo p)) with h1 | hm1
    · left; intro q hq; rw [hpf, Finset.mem_singleton] at hq; subst hq
      have hne5 : q % 8 ≠ 5 := by omega
      have hne3 : q % 8 ≠ 3 := by omega
      simpa [hne5, hne3] using h1
    · right; intro q hq; rw [hpf, Finset.mem_singleton] at hq; subst hq
      have hne5 : q % 8 ≠ 5 := by omega
      have hne3 : q % 8 ≠ 3 := by omega
      simpa [hne5, hne3] using hm1
  rw [hrank, hr0, hq1, ite_eq_left_iff.mpr fun h ↦ absurd he1 h]

end Papers.arxiv_2001_00865

end
