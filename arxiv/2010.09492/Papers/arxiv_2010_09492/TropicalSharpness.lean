module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziqi Liu, "Examples on the sharpness of an
   inequality about multiplicities over hyperfields", arXiv:2010.09492 (v1),
   https://arxiv.org/abs/2010.09492, DOI: https://doi.org/10.13140/RG.2.2.22666.70089. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2010_09492.ValuativeRoots
public import Papers.arxiv_2010_09492.SignChanges
public import Papers.arxiv_2010_09492.Valuations
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fundamental Theorem for the Tropical Hyperfield and Valuative Sharpness

This module completes Section 3.2 (Theorem 3.2.4, Corollary 3.2.5, and Remark 3.2.6) of Ziqi Liu's
preprint *Examples on the sharpness of an inequality about multiplicities over hyperfields*
(`arXiv:2010.09492v1`) under standard Lean axioms:

1. **Newton-polygon existence and the Fundamental Theorem for `𝕋` (Theorem 3.2.4)**:
   every monic polynomial `p` of degree `n` over `TropicalHyperfield` admits a unique tuple
   `a : Fin n → TropicalHyperfield` up to permutation such that
   `p.coeff (n - i) ∈ elemSymHyp a i` for `1 ≤ i ≤ n`, and `mult x p = #{j : Fin n | a j = x}` for
   all `x : TropicalHyperfield` (`HyperPoly.exists_antitone_mem_elemSymHyp_tropical`,
   `HyperPoly.fundamental_theorem_tropical`).
2. **Exact tropical multiplicity decomposition (Corollary 3.2.5)**:
   for every polynomial `p : HyperPoly TropicalHyperfield`, `mult · p` has finite support and
   `p.deg = ∑ᶠ x : TropicalHyperfield, mult x p` (`HyperPoly.hasFiniteSupport_mult_tropical`,
   `HyperPoly.deg_eq_sum_mult_tropical`).
3. **Valuative sharpness and corresponding-polynomial characterization (Remark 3.2.6)**:
   for any ordered abelian group `Γ` and any homomorphism
   `τ : HyperfieldHom (DiscreteHyper L) (ValuativeHyperfield Γ)`, every nonzero splitting
   corresponding polynomial `P : Polynomial L` (in particular every nonzero `P : Polynomial ℂ`)
   achieves equality `(∑ᶠ a ∈ {a : L | τ ⟨a⟩ = b}, P.rootMultiplicity a) = mult b p_bar` for all
   `b` (`HyperPoly.sum_rootMultiplicity_eq_mult_valuative_of_splits`,
   `HyperPoly.sum_rootMultiplicity_eq_mult_valuative_complex`); over an algebraically closed field,
   `p_bar` admits a corresponding polynomial achieving equality iff its coefficients lie in
   `Set.range τ`, hence unconditionally whenever `Function.Surjective τ`, while the trivial
   valuation homomorphism `trivialTropicalHom ℂ` omits `T - ofCoe 1`
   (`HyperPoly.exists_corresponding_eq_mult_valuative_iff`,
   `HyperPoly.exists_corresponding_eq_mult_valuative_of_surjective`,
   `HyperPoly.not_exists_corresponding_trivialTropicalHom`).

## Main declarations

- `Papers.arxiv_2010_09492.HyperPoly.exists_antitone_mem_elemSymHyp_tropical`: Newton-slope
  existence of antitone tropical root tuples.
- `Papers.arxiv_2010_09492.HyperPoly.fundamental_theorem_tropical`: Fundamental Theorem for the
  tropical hyperfield (Theorem 3.2.4).
- `Papers.arxiv_2010_09492.HyperPoly.deg_eq_sum_mult_tropical`: `p.deg = ∑ᶠ x, mult x p` over `𝕋`
  (Corollary 3.2.5).
- `Papers.arxiv_2010_09492.HyperPoly.sum_rootMultiplicity_eq_mult_valuative_of_splits`,
  `Papers.arxiv_2010_09492.HyperPoly.sum_rootMultiplicity_eq_mult_valuative_complex`,
  `Papers.arxiv_2010_09492.HyperPoly.exists_corresponding_eq_mult_valuative_iff`,
  `Papers.arxiv_2010_09492.HyperPoly.exists_corresponding_eq_mult_valuative_of_surjective`,
  `Papers.arxiv_2010_09492.HyperPoly.not_exists_corresponding_trivialTropicalHom`: valuative
  equality and existence characterization (Remark 3.2.6).

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`):
  - Section 3.2: `HyperPoly.fundamental_theorem_tropical` (Theorem 3.2.4, line 689),
    `HyperPoly.deg_eq_sum_mult_tropical` (unlabeled Corollary 3.2.5, line 697),
    `HyperPoly.sum_rootMultiplicity_eq_mult_valuative_complex` and
    `HyperPoly.exists_corresponding_eq_mult_valuative_of_surjective` (unlabeled Remark 3.2.6,
    line 700).

## Formalization notes

- Remark 3.2.6 (`main.tex`, line 701) states that sharpness of the
  inequality in Theorem 2.1.2 holds under all valuative hyperfield homomorphisms `τ : ℂ → 𝔽`. While
  equality holds unconditionally for every corresponding polynomial `P ∈ ℂ[T]`
  (`HyperPoly.sum_rootMultiplicity_eq_mult_valuative_complex`), existence of a corresponding
  polynomial for every `p_bar ∈ Poly(𝔽)` (the paper's definition of sharpness at line 307) requires
  `Function.Surjective τ` (`∀ i, p_bar.coeff i ∈ Set.range τ`); for the trivial valuation
  homomorphism `trivialTropicalHom ℂ : DiscreteHyper ℂ → TropicalHyperfield`, the linear polynomial
  `T - ofCoe 1` has no corresponding polynomial in `ℂ[T]`
  (`HyperPoly.not_exists_corresponding_trivialTropicalHom`).
-/

public section

namespace Papers.arxiv_2010_09492

namespace HyperPoly

/-! ### 1. Newton-Slope Existence and Fundamental Theorem for `𝕋` (Theorem 3.2.4) -/

private lemma trop_mul_le_mul_left {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ]
    [IsOrderedAddMonoid Γ] (c : ValuativeHyperfield Γ) {a b : ValuativeHyperfield Γ}
    (hab : a ≤ b) : c * a ≤ c * b := by
  rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe c with rfl | ⟨gc, rfl⟩
  · simp
  · rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe a with rfl | ⟨ga, rfl⟩
    · rw [MulZeroClass.mul_zero]; exact ValuativeHyperfield.zero_le _
    · rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe b with rfl | ⟨gb, rfl⟩
      · exact absurd (le_antisymm hab (ValuativeHyperfield.zero_le _))
          (ValuativeHyperfield.ofCoe_ne_zero ga)
      · rw [← ValuativeHyperfield.ofCoe_add, ← ValuativeHyperfield.ofCoe_add,
          ValuativeHyperfield.ofCoe_le_ofCoe]
        simpa [add_comm] using add_le_add_left (ValuativeHyperfield.ofCoe_le_ofCoe.mp hab) gc

private lemma prefixProd_eq_pow_of_forall_eq {F : Type*} [CommMonoid F] {n : ℕ}
    (a : Fin n → F) (c : F) {i : ℕ} (hi : i ≤ n)
    (hconst : ∀ (k : ℕ) (hk : k < n), k < i → a ⟨k, hk⟩ = c) :
    prefixProd a i = c ^ i := by
  induction i with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < n := by omega
    rw [prefixProd_succ a hk_lt, ih hk_lt.le (fun m hm hmk ↦ hconst m hm (by omega)),
      hconst k hk_lt (Nat.lt_succ_self k), pow_succ]

private lemma ofCoe_pow_real (lam : ℝ) (i : ℕ) :
    (ValuativeHyperfield.ofCoe lam : TropicalHyperfield) ^ i =
      ValuativeHyperfield.ofCoe ((i : ℝ) * lam) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← ValuativeHyperfield.ofCoe_add]
    congr 1
    push_cast
    ring

private lemma trop_pow_le_pow {x y : TropicalHyperfield} (hxy : x ≤ y) (k : ℕ) :
    x ^ k ≤ y ^ k := by
  induction k with
  | zero => simp
  | succ s ihs =>
    rw [pow_succ, pow_succ]
    refine (trop_mul_le_mul_left (x ^ s) hxy).trans ?_
    rw [mul_comm (x ^ s) y, mul_comm (y ^ s) y]
    exact trop_mul_le_mul_left y ihs

private lemma exists_max_newton_slope {n : ℕ} (p : HyperPoly TropicalHyperfield)
    {i₀ : ℕ} (hi₀1 : 1 ≤ i₀) (hi₀2 : i₀ ≤ n) (hi₀_ne : p.coeff (n - i₀) ≠ 0) :
    ∃ (lam : ℝ) (r : ℕ), 1 ≤ r ∧ r ≤ n ∧
      p.coeff (n - r) = ValuativeHyperfield.ofCoe ((r : ℝ) * lam) ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ n →
        p.coeff (n - i) ≤ ValuativeHyperfield.ofCoe ((i : ℝ) * lam)) ∧
      (∀ i : ℕ, r < i → i ≤ n →
        p.coeff (n - i) < ValuativeHyperfield.ofCoe ((i : ℝ) * lam)) := by
  let S : Finset ℕ := (Finset.Icc 1 n).filter (fun i ↦ p.coeff (n - i) ≠ 0)
  have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi₀1, hi₀2⟩, hi₀_ne⟩
  have hs_ne : S.Nonempty := ⟨i₀, hi₀_mem⟩
  let γ : ℕ → ℝ := fun i ↦ (p.coeff (n - i)).val.unbotD 0
  have hcoeff_of_mem : ∀ {i : ℕ}, i ∈ S →
      p.coeff (n - i) = ValuativeHyperfield.ofCoe (γ i) := by
    intro i hiS
    have hne : p.coeff (n - i) ≠ 0 := (Finset.mem_filter.mp hiS).2
    rcases ValuativeHyperfield.eq_zero_or_eq_ofCoe (p.coeff (n - i)) with h0 | ⟨g, hg⟩
    · exact absurd h0 hne
    · dsimp [γ]
      rw [hg, ValuativeHyperfield.val_ofCoe, WithBot.unbotD_coe]
  let slope : ℕ → ℝ := fun i ↦ γ i / (i : ℝ)
  let lam : ℝ := (S.image slope).max' (hs_ne.image slope)
  have hlam_mem : lam ∈ S.image slope := Finset.max'_mem (S.image slope) (hs_ne.image slope)
  let S_max : Finset ℕ := S.filter (fun i ↦ slope i = lam)
  have hs_max_ne : S_max.Nonempty := by
    obtain ⟨i₁, hi₁S, hi₁_eq⟩ := Finset.mem_image.mp hlam_mem
    exact ⟨i₁, Finset.mem_filter.mpr ⟨hi₁S, hi₁_eq⟩⟩
  let r : ℕ := S_max.max' hs_max_ne
  have hr_mem : r ∈ S_max := Finset.max'_mem S_max hs_max_ne
  obtain ⟨hr_S, hr_slope⟩ := Finset.mem_filter.mp hr_mem
  obtain ⟨hr1, hr_le⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hr_S).1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hγr : γ r = (r : ℝ) * lam := by
    have hs : γ r / (r : ℝ) = lam := hr_slope
    rw [div_eq_iff hr_pos.ne'] at hs
    linarith
  refine ⟨lam, r, hr1, hr_le, by rw [hcoeff_of_mem hr_S, hγr], ?_, ?_⟩
  · intro i hi1 hi2
    by_cases hne : p.coeff (n - i) = 0
    · rw [hne]; exact ValuativeHyperfield.zero_le _
    · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi2⟩, hne⟩
      have hsl_le : slope i ≤ lam :=
        Finset.le_max' (S.image slope) (slope i) (Finset.mem_image_of_mem slope hiS)
      have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
      have hγ_le : γ i ≤ (i : ℝ) * lam := by
        have h := (div_le_iff₀ hi_pos).mp hsl_le
        linarith
      rw [hcoeff_of_mem hiS, ValuativeHyperfield.ofCoe_le_ofCoe]
      exact hγ_le
  · intro i hri hi2
    by_cases hne : p.coeff (n - i) = 0
    · rw [hne]
      exact lt_of_le_of_ne (ValuativeHyperfield.zero_le _)
        (ValuativeHyperfield.ofCoe_ne_zero _).symm
    · have hiS : i ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hi2⟩, hne⟩
      have hsl_le : slope i ≤ lam :=
        Finset.le_max' (S.image slope) (slope i) (Finset.mem_image_of_mem slope hiS)
      have hsl_ne : slope i ≠ lam := fun heq ↦
        absurd (Finset.le_max' S_max i (Finset.mem_filter.mpr ⟨hiS, heq⟩)) (by omega)
      have hsl_lt : slope i < lam := lt_of_le_of_ne hsl_le hsl_ne
      have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
      have hγ_lt : γ i < (i : ℝ) * lam := by
        have h := (div_lt_iff₀ hi_pos).mp hsl_lt
        linarith
      rw [hcoeff_of_mem hiS, ValuativeHyperfield.ofCoe_lt_ofCoe]
      exact hγ_lt

private lemma exists_plateau_corner {m : ℕ} (hm1 : 1 ≤ m) (q : HyperPoly TropicalHyperfield)
    {a' : Fin m → TropicalHyperfield} (ha' : Antitone a')
    (hq_top : 1 ≤ m → q.coeff 0 = prefixProd a' m)
    (hq_jump : ∀ (i : ℕ) (hi : i < m), 1 ≤ i → a' ⟨i, hi⟩ < a' ⟨i - 1, by omega⟩ →
      q.coeff (m - i) = prefixProd a' i) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ q.coeff (m - t) = (a' ⟨0, by omega⟩) ^ t := by
  let T_set : Finset ℕ := (Finset.Icc 1 m).filter
    (fun j ↦ ∀ (k : ℕ) (hk : k < m), k < j → a' ⟨k, hk⟩ = a' ⟨0, by omega⟩)
  have h1_mem : 1 ∈ T_set := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨le_rfl, hm1⟩, fun k hk hk1 ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  let t : ℕ := T_set.max' ⟨1, h1_mem⟩
  have ht_mem : t ∈ T_set := Finset.max'_mem T_set ⟨1, h1_mem⟩
  obtain ⟨ht_Icc, ht_const⟩ := Finset.mem_filter.mp ht_mem
  obtain ⟨ht1, ht_le⟩ := Finset.mem_Icc.mp ht_Icc
  refine ⟨t, ht1, ht_le, ?_⟩
  rw [← prefixProd_eq_pow_of_forall_eq a' (a' ⟨0, by omega⟩) ht_le ht_const]
  rcases eq_or_lt_of_le ht_le with ht_eq | ht_lt
  · rw [ht_eq, Nat.sub_self]; exact hq_top hm1
  · refine hq_jump t ht_lt ht1 ?_
    have hprev : a' ⟨t - 1, by omega⟩ = a' ⟨0, by omega⟩ :=
      ht_const (t - 1) (by omega) (by omega)
    rw [hprev]
    refine lt_of_le_of_ne (ha' (Fin.mk_le_mk.mpr (Nat.zero_le t))) fun heq ↦ ?_
    have ht1_mem : t + 1 ∈ T_set := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ht_lt⟩, fun k hk hkt ↦ ?_⟩
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hkt) with rfl | hklt
      · exact heq
      · exact ht_const k hk hklt
    exact absurd (Finset.le_max' T_set (t + 1) ht1_mem) (by omega)

/-- Newton-polygon existence: every monic polynomial `p` of degree `n` over `TropicalHyperfield`
admits an antitone root tuple `a : Fin n → TropicalHyperfield` satisfying
`∀ i ∈ [1, n], p.coeff (n - i) ∈ elemSymHyp a i`. -/
theorem exists_antitone_mem_elemSymHyp_tropical {n : ℕ} (p : HyperPoly TropicalHyperfield)
    (hp_deg : p.deg = n) (hp_monic : p.coeff n = 1) :
    ∃ a : Fin n → TropicalHyperfield, Antitone a ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp a i := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · refine ⟨Fin.elim0, fun i ↦ i.elim0, fun i hi1 hi2 ↦ by omega⟩
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      by_cases hall0 : ∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) = 0
      · let a : Fin n → TropicalHyperfield := fun _ ↦ 0
        have ha : Antitone a := antitone_const
        refine ⟨a, ha, (forall_mem_elemSymHyp_iff_of_antitone ha).mpr ⟨?_, ?_, ?_⟩⟩
        · intro i hi1 hi2
          rw [hall0 i hi1 hi2]
          exact ValuativeHyperfield.zero_le _
        · intro _
          have hp0 : prefixProd a n = 0 := by
            rw [prefixProd_eq_pow_of_forall_eq a 0 le_rfl (fun _ _ _ ↦ rfl), zero_pow hn0]
          rw [show p.coeff 0 = p.coeff (n - n) by simp, hall0 n hn1 le_rfl, hp0]
        · intro i hi _ hjump
          exact absurd hjump (lt_irrefl 0)
      · push Not at hall0
        obtain ⟨i₀, hi₀1, hi₀2, hi₀_ne⟩ := hall0
        obtain ⟨lam, r, hr1, hr_le, hpr_eq, hp_le_all, hp_lt_after⟩ :=
          exists_max_newton_slope p hi₀1 hi₀2 hi₀_ne
        rcases eq_or_lt_of_le hr_le with rfl | hr_lt
        · let a : Fin r → TropicalHyperfield := fun _ ↦ ValuativeHyperfield.ofCoe lam
          have ha : Antitone a := antitone_const
          have hprod_a : ∀ i ≤ r,
              prefixProd a i = ValuativeHyperfield.ofCoe ((i : ℝ) * lam) := by
            intro i hi
            rw [prefixProd_eq_pow_of_forall_eq a (ValuativeHyperfield.ofCoe lam) hi
              (fun _ _ _ ↦ rfl), ofCoe_pow_real]
          refine ⟨a, ha, (forall_mem_elemSymHyp_iff_of_antitone ha).mpr ⟨?_, ?_, ?_⟩⟩
          · intro i hi1 hi2
            rw [hprod_a i hi2]
            exact hp_le_all i hi1 hi2
          · intro _
            rw [hprod_a r le_rfl, ← hpr_eq, Nat.sub_self]
          · intro i hi _ hjump
            exact absurd hjump (lt_irrefl _)
        · obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = n - r := ⟨n - r, rfl⟩
          have hm1 : 1 ≤ m := by omega
          have hm_lt : m < n := by omega
          let scale : TropicalHyperfield := ValuativeHyperfield.ofCoe (-((r : ℝ) * lam))
          let unscale : TropicalHyperfield := ValuativeHyperfield.ofCoe ((r : ℝ) * lam)
          have hsc_unsc : unscale * scale = 1 := by
            dsimp [scale, unscale]
            rw [← ValuativeHyperfield.ofCoe_add, add_neg_cancel, ValuativeHyperfield.ofCoe_zero]
          let qc : Fin (m + 1) → TropicalHyperfield := fun j ↦ scale * p.coeff j.1
          have hqc_top : qc (Fin.last m) = 1 := by
            dsimp [qc, scale]
            rw [hm_def, hpr_eq, ← ValuativeHyperfield.ofCoe_add,
              neg_add_cancel, ValuativeHyperfield.ofCoe_zero]
          have hqc_ne : qc (Fin.last m) ≠ 0 := hqc_top ▸ one_ne_zero
          let q : HyperPoly TropicalHyperfield := ofFn m qc hqc_ne
          have hq_deg : q.deg = m := deg_ofFn m qc hqc_ne
          have hq_monic : q.coeff m = 1 :=
            (coeff_ofFn_of_le m qc hqc_ne le_rfl).trans hqc_top
          have hp_from_q : ∀ j ≤ m, p.coeff j = unscale * q.coeff j := by
            intro j hj
            rw [coeff_ofFn_of_le m qc hqc_ne hj, ← mul_assoc, hsc_unsc, one_mul]
          obtain ⟨a', ha', hqa'⟩ := ih m hm_lt q hq_deg hq_monic
          rcases (forall_mem_elemSymHyp_iff_of_antitone ha').mp hqa' with ⟨hq_le, hq_top, hq_jump⟩
          have ha'0_lt : a' ⟨0, by omega⟩ < ValuativeHyperfield.ofCoe lam := by
            by_contra hge
            have hlam_le : ValuativeHyperfield.ofCoe lam ≤ a' ⟨0, by omega⟩ := not_lt.mp hge
            obtain ⟨t, ht1, ht_le, hqt_eq⟩ := exists_plateau_corner hm1 q ha' hq_top hq_jump
            have hprod_ge : ValuativeHyperfield.ofCoe ((t : ℝ) * lam) ≤ q.coeff (m - t) := by
              rw [hqt_eq, ← ofCoe_pow_real]
              exact trop_pow_le_pow hlam_le t
            have hpt_ge : ValuativeHyperfield.ofCoe (((r + t : ℕ) : ℝ) * lam) ≤
                p.coeff (n - (r + t)) := by
              have hidx : n - (r + t) = m - t := by omega
              rw [hidx, hp_from_q (m - t) (by omega)]
              have hm_le := trop_mul_le_mul_left unscale hprod_ge
              have hlhs : unscale * ValuativeHyperfield.ofCoe ((t : ℝ) * lam) =
                  ValuativeHyperfield.ofCoe (((r + t : ℕ) : ℝ) * lam) := by
                dsimp [unscale]
                rw [← ValuativeHyperfield.ofCoe_add]
                congr 1; push_cast; ring
              rwa [hlhs] at hm_le
            exact not_lt_of_ge hpt_ge (hp_lt_after (r + t) (by omega) (by omega))
          let a : Fin n → TropicalHyperfield := fun k ↦
            if hk : k.1 < r then ValuativeHyperfield.ofCoe lam
            else a' ⟨k.1 - r, by omega⟩
          have ha_lt_r : ∀ (k : ℕ) (hk : k < n), k < r →
              a ⟨k, hk⟩ = ValuativeHyperfield.ofCoe lam :=
            fun k hk hkr ↦ dite_eq_left_of_eq_true (eq_true hkr)
          have ha_ge_r : ∀ (k : ℕ) (hk : k < n), r ≤ k →
              a ⟨k, hk⟩ = a' ⟨k - r, by omega⟩ :=
            fun k hk hkr ↦ dite_eq_right_of_eq_false (eq_false (not_lt.mpr hkr))
          have ha : Antitone a := by
            intro j k hjk
            have hj_le_k : j.1 ≤ k.1 := hjk
            by_cases hkr : k.1 < r
            · rw [ha_lt_r j.1 j.2 (by omega), ha_lt_r k.1 k.2 hkr]
            · have hrk : r ≤ k.1 := not_lt.mp hkr
              rw [ha_ge_r k.1 k.2 hrk]
              by_cases hjr : j.1 < r
              · rw [ha_lt_r j.1 j.2 hjr]
                exact (ha' (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans ha'0_lt.le
              · have hrj : r ≤ j.1 := not_lt.mp hjr
                rw [ha_ge_r j.1 j.2 hrj]
                exact ha' (Fin.mk_le_mk.mpr (by omega))
          have hprod_le_r : ∀ i ≤ r,
              prefixProd a i = ValuativeHyperfield.ofCoe ((i : ℝ) * lam) := by
            intro i hi
            rw [prefixProd_eq_pow_of_forall_eq a (ValuativeHyperfield.ofCoe lam)
              (hi.trans hr_lt.le) (fun k hk hki ↦ ha_lt_r k hk (hki.trans_le hi)), ofCoe_pow_real]
          have hprod_ge_r : ∀ i : ℕ, r ≤ i → i ≤ n →
              prefixProd a i = unscale * prefixProd a' (i - r) := by
            intro i hri hin
            induction i, hri using Nat.le_induction with
            | base =>
              rw [Nat.sub_self, prefixProd_zero, mul_one, hprod_le_r r le_rfl]
            | succ k hkr ihk =>
              have hk_lt : k < n := by omega
              rw [prefixProd_succ a hk_lt, ihk hk_lt.le, ha_ge_r k hk_lt hkr, mul_assoc,
                show k + 1 - r = (k - r) + 1 by omega,
                prefixProd_succ a' (by omega)]
          refine ⟨a, ha, (forall_mem_elemSymHyp_iff_of_antitone ha).mpr ⟨?_, ?_, ?_⟩⟩
          · intro i hi1 hi2
            by_cases hir : i ≤ r
            · rw [hprod_le_r i hir]
              exact hp_le_all i hi1 hi2
            · push Not at hir
              let j := i - r
              have hj1 : 1 ≤ j := by omega
              have hj2 : j ≤ m := by dsimp [j]; omega
              have hidx : n - i = m - j := by dsimp [j]; omega
              rw [hprod_ge_r i hir.le hi2, hidx, hp_from_q (m - j) (by omega)]
              exact trop_mul_le_mul_left unscale (hq_le j hj1 hj2)
          · intro _
            rw [hprod_ge_r n hr_lt.le le_rfl, ← hm_def, ← hq_top hm1,
              hp_from_q 0 (Nat.zero_le m)]
          · intro i hi hi1 hjump
            rcases lt_trichotomy i r with hir | rfl | hri
            · rw [ha_lt_r i hi hir, ha_lt_r (i - 1) (by omega) (by omega)] at hjump
              exact absurd hjump (lt_irrefl _)
            · rw [hprod_le_r i le_rfl]
              exact hpr_eq
            · have hsa1 : a ⟨i, hi⟩ = a' ⟨i - r, by omega⟩ := ha_ge_r i hi hri.le
              have hsa2 : a ⟨i - 1, by omega⟩ = a' ⟨i - r - 1, by omega⟩ := by
                rw [ha_ge_r (i - 1) (by omega) (by omega)]
                congr 1; exact Fin.ext (by dsimp; omega)
              rw [hsa1, hsa2] at hjump
              let j := i - r
              have hidx : n - i = m - j := by dsimp [j]; omega
              rw [hprod_ge_r i hri.le hi.le, hidx, hp_from_q (m - j) (by omega),
                hq_jump j (by dsimp [j]; omega) (by dsimp [j]; omega) hjump]

/-- Fundamental theorem of algebra for the tropical hyperfield: given a monic polynomial `p` of
degree `n` over `TropicalHyperfield`,
(1) there exists a sequence `a : Fin n → TropicalHyperfield`, unique up to permutation of `Fin n`,
such that `p.coeff (n - i) ∈ elemSymHyp a i` for all `1 ≤ i ≤ n`, and
(2) `mult x p = #{j : Fin n | a j = x}` for all `x : TropicalHyperfield`. -/
theorem fundamental_theorem_tropical {n : ℕ} (p : HyperPoly TropicalHyperfield)
    (hp_deg : p.deg = n) (hp_monic : p.coeff n = 1) :
    ∃ a : Fin n → TropicalHyperfield,
      (∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp a i) ∧
      (∀ b : Fin n → TropicalHyperfield,
        (∀ i : ℕ, 1 ≤ i → i ≤ n → p.coeff (n - i) ∈ elemSymHyp b i) ↔
          ∃ σ : Equiv.Perm (Fin n), b = a ∘ σ) ∧
      (∀ x : TropicalHyperfield,
        mult x p = (Finset.univ.filter (fun j : Fin n ↦ a j = x)).card) := by
  obtain ⟨a, _, hpa⟩ := exists_antitone_mem_elemSymHyp_tropical p hp_deg hp_monic
  refine ⟨a, hpa, fun b ↦ ⟨fun hpb ↦ exists_perm_of_mem_elemSymHyp_valuative hpa hpb, ?_⟩,
    fun x ↦ mult_eq_card_of_mem_elemSymHyp_valuative hp_deg hp_monic hpa x⟩
  rintro ⟨σ, rfl⟩ i hi1 hi2
  rw [elemSymHyp_comp_perm]
  exact hpa i hi1 hi2

/-! ### 2. Exact Tropical Multiplicity Sum (Corollary 3.2.5) -/

/-- For every polynomial `p : HyperPoly TropicalHyperfield`, the root-multiplicity function
`fun x : TropicalHyperfield ↦ mult x p` has finite support. -/
theorem hasFiniteSupport_mult_tropical (p : HyperPoly TropicalHyperfield) :
    Function.HasFiniteSupport (fun x : TropicalHyperfield ↦ mult x p) := by
  let c : TropicalHyperfield := (p.coeff p.deg)⁻¹
  have hc : c ≠ 0 := inv_ne_zero p.leading_ne_zero
  let pm : HyperPoly TropicalHyperfield := smulPoly c hc p
  have hpm_deg : pm.deg = p.deg := deg_smulPoly c hc p
  have hpm_monic : pm.coeff p.deg = 1 :=
    (coeff_smulPoly c hc p p.deg).trans (inv_mul_cancel₀ p.leading_ne_zero)
  obtain ⟨a, _, _, hmult⟩ := fundamental_theorem_tropical pm hpm_deg hpm_monic
  refine (Finset.finite_toSet (Finset.univ.image a)).subset fun x hx ↦ ?_
  rw [Function.mem_support, ← mult_smulPoly c hc x p, hmult x, ne_eq, Finset.card_eq_zero] at hx
  obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hx
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
    (Finset.mem_filter.mp hj).2⟩)

/-- For every polynomial `p` over `TropicalHyperfield`, its degree equals the sum of its root
multiplicities `∑ᶠ x : TropicalHyperfield, mult x p`. -/
theorem deg_eq_sum_mult_tropical (p : HyperPoly TropicalHyperfield) :
    p.deg = ∑ᶠ x : TropicalHyperfield, mult x p := by
  let n := p.deg
  let c : TropicalHyperfield := (p.coeff n)⁻¹
  have hc : c ≠ 0 := inv_ne_zero p.leading_ne_zero
  let pm : HyperPoly TropicalHyperfield := smulPoly c hc p
  have hpm_deg : pm.deg = n := deg_smulPoly c hc p
  have hpm_monic : pm.coeff n = 1 :=
    (coeff_smulPoly c hc p n).trans (inv_mul_cancel₀ p.leading_ne_zero)
  obtain ⟨a, _, _, hmult⟩ := fundamental_theorem_tropical pm hpm_deg hpm_monic
  have hmult_p : ∀ x : TropicalHyperfield,
      mult x p = (Finset.univ.filter (fun j : Fin n ↦ a j = x)).card := by
    intro x
    rw [← mult_smulPoly c hc x p]
    exact hmult x
  let S : Finset TropicalHyperfield := Finset.univ.image a
  have hsupp : Function.support (fun x : TropicalHyperfield ↦ mult x p) ⊆ ↑S := by
    intro x hx
    rw [Function.mem_support, hmult_p x, ne_eq, Finset.card_eq_zero] at hx
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hx
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨j, Finset.mem_univ j,
      (Finset.mem_filter.mp hj).2⟩)
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  simp only [hmult_p]
  rw [← Finset.card_biUnion]
  · have hbi : S.biUnion (fun x ↦ Finset.univ.filter (fun j : Fin n ↦ a j = x)) =
        Finset.univ := by
      ext j
      simp [S]
    rw [hbi, Finset.card_fin]
  · intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro j hjx hjy
    exact hxy ((Finset.mem_filter.mp hjx).2.symm.trans (Finset.mem_filter.mp hjy).2)

/-! ### 3. Valuative Sharpness and Corresponding-Polynomial Characterization (Remark 3.2.6) -/

private lemma exists_roots_mem_elemSymHyp_of_monic_splits {L Γ : Type*} [Field L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (τ : HyperfieldHom (DiscreteHyper L) (ValuativeHyperfield Γ)) :
    ∀ (n : ℕ) (Q : Polynomial L) (hQm : Q.Monic), Q.natDegree = n → Q.Splits →
      let q := (ofPoly Q hQm.ne_zero).mapPoly τ
      q.deg = n ∧ q.coeff n = 1 ∧
        ∃ a : Fin n → ValuativeHyperfield Γ,
          ∀ i : ℕ, 1 ≤ i → i ≤ n → q.coeff (n - i) ∈ elemSymHyp a i := by
  intro n
  induction n with
  | zero =>
    intro Q hQm hQd _
    dsimp only
    have hdeg : ((ofPoly Q hQm.ne_zero).mapPoly τ).deg = 0 := by simp [hQd]
    have hmon : ((ofPoly Q hQm.ne_zero).mapPoly τ).coeff 0 = 1 := by
      rw [coeff_mapPoly, coeff_ofPoly, ← hQd, Polynomial.coeff_natDegree, hQm.leadingCoeff]
      exact τ.map_one
    exact ⟨hdeg, hmon, Fin.elim0, fun _ hi1 hi2 ↦ by omega⟩
  | succ m ih =>
    intro Q hQm hQd hQs
    dsimp only
    have hcard : Q.roots.card = m + 1 := by
      rw [← hQs.natDegree_eq_card_roots, hQd]
    obtain ⟨r, hr_mem⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Q.roots.card)
    obtain ⟨Q', hQ_fac⟩ :=
      Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hQm.ne_zero).mp hr_mem)
    have hQ'_monic : Q'.Monic :=
      (Polynomial.monic_X_sub_C r).of_mul_monic_left (hQ_fac ▸ hQm)
    have hQ'_deg : Q'.natDegree = m := by
      have hd := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ'_monic.ne_zero
      rw [← hQ_fac, hQd, Polynomial.natDegree_X_sub_C] at hd
      omega
    have hQ'_splits : Q'.Splits :=
      hQs.of_dvd hQm.ne_zero ⟨Polynomial.X - Polynomial.C r, by rw [hQ_fac, mul_comm]⟩
    obtain ⟨hq'_deg, hq'_monic, a', hqa'⟩ := ih Q' hQ'_monic hQ'_deg hQ'_splits
    have hhmul_disc : ofPoly Q hQm.ne_zero ∈
        (X_sub_C (⟨r⟩ : DiscreteHyper L)).hmul (ofPoly Q' hQ'_monic.ne_zero) := by
      rw [mem_hmul_discrete_iff, toPoly_ofPoly, toPoly_X_sub_C, toPoly_ofPoly]
      exact hQ_fac
    have hhmul_vf : (ofPoly Q hQm.ne_zero).mapPoly τ ∈
        (X_sub_C (τ ⟨r⟩)).hmul ((ofPoly Q' hQ'_monic.ne_zero).mapPoly τ) := by
      have hm := mapPoly_mem_hmul τ hhmul_disc
      rwa [mapPoly_X_sub_C] at hm
    have hdeg : ((ofPoly Q hQm.ne_zero).mapPoly τ).deg = m + 1 := by simp [hQd]
    have hmon : ((ofPoly Q hQm.ne_zero).mapPoly τ).coeff (m + 1) = 1 := by
      rw [coeff_mapPoly, coeff_ofPoly, ← hQd, Polynomial.coeff_natDegree, hQm.leadingCoeff]
      exact τ.map_one
    exact ⟨hdeg, hmon, Fin.cons (-τ ⟨r⟩) a',
      mem_elemSymHyp_cons_of_mem_hmul hq'_deg hq'_monic hqa' hhmul_vf⟩

/-- For any field `L`, ordered abelian group `Γ`, homomorphism
`τ : HyperfieldHom (DiscreteHyper L) (ValuativeHyperfield Γ)`, polynomial `p_bar`, and nonzero
splitting corresponding polynomial `P : Polynomial L`, the fiber root-multiplicity sum of `P` over
`{a : L | τ ⟨a⟩ = b}` equals `mult b p_bar` at every `b : ValuativeHyperfield Γ`. -/
theorem sum_rootMultiplicity_eq_mult_valuative_of_splits {L Γ : Type*} [Field L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (τ : HyperfieldHom (DiscreteHyper L) (ValuativeHyperfield Γ))
    {p_bar : HyperPoly (ValuativeHyperfield Γ)} {P : Polynomial L} (hP : P ≠ 0)
    (hcorr : IsCorrespondingPoly τ p_bar (ofPoly P hP)) (hsplits : P.Splits)
    (b : ValuativeHyperfield Γ) :
    (∑ᶠ a ∈ {a : L | τ ⟨a⟩ = b}, P.rootMultiplicity a) = mult b p_bar := by
  let lc : L := P.leadingCoeff
  have hlc : lc ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  let Q : Polynomial L := Polynomial.C lc⁻¹ * P
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ hlc]
  have hQ_deg : Q.natDegree = P.natDegree := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero hlc)]
  have hQ_splits : Q.Splits :=
    Polynomial.Splits.mul (Polynomial.Splits.C lc⁻¹) hsplits
  obtain ⟨hq_deg, hq_monic, a, hqa⟩ :=
    exists_roots_mem_elemSymHyp_of_monic_splits τ P.natDegree Q hQ_monic hQ_deg hQ_splits
  let q := (ofPoly Q hQ_monic.ne_zero).mapPoly τ
  have hτ_lc : τ ⟨lc⟩ ≠ 0 := fun h0 ↦ hlc (congrArg DiscreteHyper.val (τ.map_eq_zero_iff.mp h0))
  have hp_eq_smul : p_bar = smulPoly (τ ⟨lc⟩) hτ_lc q := by
    rw [isCorrespondingPoly_iff] at hcorr
    rw [← hcorr]
    ext i
    · simp [q, hQ_deg]
    · simp only [coeff_mapPoly, coeff_ofPoly, coeff_smulPoly, q]
      rw [← τ.map_mul]
      have harg : (⟨P.coeff i⟩ : DiscreteHyper L) = ⟨lc⟩ * ⟨Q.coeff i⟩ := by
        apply DiscreteHyper.ext
        change P.coeff i = lc * (Polynomial.C lc⁻¹ * P).coeff i
        rw [Polynomial.coeff_C_mul, mul_inv_cancel_left₀ hlc]
      rw [harg]
  have hmult_bar : ∀ x : ValuativeHyperfield Γ,
      mult x p_bar = (Finset.univ.filter (fun j : Fin P.natDegree ↦ a j = x)).card := by
    intro x
    rw [hp_eq_smul, mult_smulPoly]
    exact mult_eq_card_of_mem_elemSymHyp_valuative hq_deg hq_monic hqa x
  have hdeg_bar : p_bar.deg = P.natDegree := by
    rw [hp_eq_smul, deg_smulPoly, hq_deg]
  have hsum : ∀ S : Finset (ValuativeHyperfield Γ), ∑ x ∈ S, mult x p_bar ≤ p_bar.deg := by
    intro S
    rw [hdeg_bar]
    simp only [hmult_bar]
    rw [← Finset.card_biUnion]
    · exact (Finset.card_le_univ _).trans_eq (Finset.card_fin P.natDegree)
    · intro x _ y _ hxy
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hjx hjy
      exact hxy ((Finset.mem_filter.mp hjx).2.symm.trans (Finset.mem_filter.mp hjy).2)
  exact sum_rootMultiplicity_eq_mult_mapPoly_of_splits τ hP hcorr hsum hsplits b

/-- For any ordered abelian group `Γ`, any hyperfield homomorphism
`τ : HyperfieldHom (DiscreteHyper ℂ) (ValuativeHyperfield Γ)`, any `p_bar`, and any nonzero
corresponding complex polynomial `P : Polynomial ℂ`, the fiber root-multiplicity sum of `P` over
`{a : ℂ | τ ⟨a⟩ = b}` equals `mult b p_bar` for all `b : ValuativeHyperfield Γ`. -/
theorem sum_rootMultiplicity_eq_mult_valuative_complex {Γ : Type*} [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (τ : HyperfieldHom (DiscreteHyper ℂ) (ValuativeHyperfield Γ))
    {p_bar : HyperPoly (ValuativeHyperfield Γ)} {P : Polynomial ℂ} (hP : P ≠ 0)
    (hcorr : IsCorrespondingPoly τ p_bar (ofPoly P hP)) (b : ValuativeHyperfield Γ) :
    (∑ᶠ a ∈ {a : ℂ | τ ⟨a⟩ = b}, P.rootMultiplicity a) = mult b p_bar :=
  sum_rootMultiplicity_eq_mult_valuative_of_splits τ hP hcorr (IsAlgClosed.splits P) b

/-- Over any algebraically closed field `L`, a polynomial
`p_bar : HyperPoly (ValuativeHyperfield Γ)` admits a nonzero corresponding polynomial
`P : Polynomial L` whose fiber root-multiplicity sum equals `mult b p_bar` for all `b` if and only
if every coefficient `p_bar.coeff i` lies in `Set.range τ`. -/
theorem exists_corresponding_eq_mult_valuative_iff {L Γ : Type*} [Field L] [IsAlgClosed L]
    [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (τ : HyperfieldHom (DiscreteHyper L) (ValuativeHyperfield Γ))
    (p_bar : HyperPoly (ValuativeHyperfield Γ)) :
    (∃ (P : Polynomial L) (hP : P ≠ 0),
      IsCorrespondingPoly τ p_bar (ofPoly P hP) ∧
      ∀ b : ValuativeHyperfield Γ,
        (∑ᶠ a ∈ {a : L | τ ⟨a⟩ = b}, P.rootMultiplicity a) = mult b p_bar) ↔
      ∀ i : ℕ, p_bar.coeff i ∈ Set.range τ := by
  constructor
  · rintro ⟨P, hP, hcorr, _⟩ i
    rw [isCorrespondingPoly_iff] at hcorr
    rw [← hcorr, coeff_mapPoly]
    exact ⟨(ofPoly P hP).coeff i, rfl⟩
  · intro hrange
    let c : Fin (p_bar.deg + 1) → DiscreteHyper L := fun j ↦
      if p_bar.coeff j.1 = 0 then 0 else (hrange j.1).choose
    have hc_map : ∀ j : Fin (p_bar.deg + 1), τ (c j) = p_bar.coeff j.1 := by
      intro j
      dsimp [c]
      split_ifs with h0
      · rw [h0]; exact τ.map_zero
      · exact (hrange j.1).choose_spec
    have hc_top : c (Fin.last p_bar.deg) ≠ 0 := by
      intro h0
      have hm := hc_map (Fin.last p_bar.deg)
      rw [h0, τ.map_zero] at hm
      exact p_bar.leading_ne_zero hm.symm
    let p_disc : HyperPoly (DiscreteHyper L) := ofFn p_bar.deg c hc_top
    let P : Polynomial L := toPoly p_disc
    have hP : P ≠ 0 := toPoly_ne_zero p_disc
    have hcorr : IsCorrespondingPoly τ p_bar (ofPoly P hP) := by
      rw [isCorrespondingPoly_iff, ofPoly_toPoly]
      ext i
      · simp [p_disc]
      · rw [coeff_mapPoly]
        by_cases hi : i ≤ p_bar.deg
        · dsimp [p_disc]
          rw [coeff_ofFn_of_le p_bar.deg c hc_top hi, hc_map ⟨i, Nat.lt_succ_of_le hi⟩]
        · push Not at hi
          dsimp [p_disc]
          rw [coeff_ofFn_of_gt p_bar.deg c hc_top hi, τ.map_zero, p_bar.coeff_eq_zero_of_gt hi]
    exact ⟨P, hP, hcorr, fun b ↦
      sum_rootMultiplicity_eq_mult_valuative_of_splits τ hP hcorr (IsAlgClosed.splits P) b⟩

/-- For any surjective valuative hyperfield homomorphism
`τ : HyperfieldHom (DiscreteHyper ℂ) (ValuativeHyperfield Γ)` and every
`p_bar : HyperPoly (ValuativeHyperfield Γ)`, there exists a nonzero corresponding complex polynomial
`P : Polynomial ℂ` whose fiber root-multiplicity sum equals `mult b p_bar` for all `b`. -/
theorem exists_corresponding_eq_mult_valuative_of_surjective {Γ : Type*} [AddCommGroup Γ]
    [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (τ : HyperfieldHom (DiscreteHyper ℂ) (ValuativeHyperfield Γ)) (hsurj : Function.Surjective τ)
    (p_bar : HyperPoly (ValuativeHyperfield Γ)) :
    ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly τ p_bar (ofPoly P hP) ∧
      ∀ b : ValuativeHyperfield Γ,
        (∑ᶠ a ∈ {a : ℂ | τ ⟨a⟩ = b}, P.rootMultiplicity a) = mult b p_bar :=
  (exists_corresponding_eq_mult_valuative_iff τ p_bar).mpr fun i ↦ hsurj (p_bar.coeff i)

end HyperPoly

/-- The trivial Krull valuation `K → WithBot ℝ` sending `0 ↦ ⊥` and every nonzero `a ≠ 0 ↦ 0`. -/
noncomputable def trivialKrullValuation (K : Type*) [Field K] (a : K) : WithBot ℝ := by
  classical exact if a = 0 then ⊥ else (0 : ℝ)

/-- `trivialKrullValuation K` is a genuine Krull valuation on any field `K`. -/
theorem isKrullValuation_trivialKrullValuation (K : Type*) [Field K] :
    IsKrullValuation (trivialKrullValuation K) := by
  classical
  rw [isKrullValuation_iff]
  refine ⟨fun a ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩
  · unfold trivialKrullValuation
    split_ifs with ha
    · exact ⟨fun _ ↦ ha, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ absurd h WithBot.coe_ne_bot, fun h ↦ absurd h ha⟩
  · unfold trivialKrullValuation
    by_cases ha : a = 0
    · subst ha; simp
    by_cases hb : b = 0
    · subst hb; simp
    simp [ha, hb, mul_ne_zero ha hb]
  · unfold trivialKrullValuation
    by_cases hab : a + b = 0
    · simp [hab]
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hab (by rw [hboth.1, hboth.2, add_zero])
    rcases hne with ha | hb
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
        ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
      exact le_max_left _ _
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
      exact le_max_right _ _

/-- The trivial valuative hyperfield homomorphism `DiscreteHyper K → TropicalHyperfield` induced by
`trivialKrullValuation K`. -/
noncomputable def trivialTropicalHom (K : Type*) [Field K] :
    HyperfieldHom (DiscreteHyper K) TropicalHyperfield where
  toFun x := ⟨trivialKrullValuation K x.val⟩
  map_zero' := ((isKrullValuation_iff_hyperfieldHom_spec _).mp
    (isKrullValuation_trivialKrullValuation K)).1
  map_one' := ((isKrullValuation_iff_hyperfieldHom_spec _).mp
    (isKrullValuation_trivialKrullValuation K)).2.1
  map_mul' x y := ((isKrullValuation_iff_hyperfieldHom_spec _).mp
    (isKrullValuation_trivialKrullValuation K)).2.2.1 x.val y.val
  image_hadd_subset' := by
    rintro x y _ ⟨z, hz, rfl⟩
    rw [DiscreteHyper.hadd_def, Set.mem_singleton_iff] at hz
    subst hz
    exact ((isKrullValuation_iff_hyperfieldHom_spec _).mp
      (isKrullValuation_trivialKrullValuation K)).2.2.2 x.val y.val

/-- Underlying `WithBot ℝ` valuation of `trivialTropicalHom K` at `a : K`. -/
@[simp] theorem val_trivialTropicalHom_apply {K : Type*} [Field K] (a : K) :
    (trivialTropicalHom K ⟨a⟩).val = trivialKrullValuation K a := by rfl

namespace HyperPoly

/-- Under the non-surjective valuative homomorphism
`trivialTropicalHom ℂ : DiscreteHyper ℂ → TropicalHyperfield`, the monic linear polynomial
`X_sub_C (ValuativeHyperfield.ofCoe (1 : ℝ))` admits **no** corresponding polynomial in `ℂ[T]`. -/
theorem not_exists_corresponding_trivialTropicalHom :
    ¬ ∃ (P : Polynomial ℂ) (hP : P ≠ 0),
      IsCorrespondingPoly (trivialTropicalHom ℂ)
        (X_sub_C (ValuativeHyperfield.ofCoe (1 : ℝ))) (ofPoly P hP) := by
  rintro ⟨P, hP, hcorr⟩
  rw [isCorrespondingPoly_iff] at hcorr
  have hc0 := congrArg (fun q : HyperPoly TropicalHyperfield ↦ (q.coeff 0).val) hcorr
  simp only [coeff_mapPoly, coeff_ofPoly, val_trivialTropicalHom_apply, coeff_X_sub_C_zero,
    ValuativeHyperfield.neg_eq_self, ValuativeHyperfield.val_ofCoe] at hc0
  unfold trivialKrullValuation at hc0
  split_ifs at hc0 with h0
  · exact WithBot.bot_ne_coe hc0
  · norm_cast at hc0

end HyperPoly

end Papers.arxiv_2010_09492
