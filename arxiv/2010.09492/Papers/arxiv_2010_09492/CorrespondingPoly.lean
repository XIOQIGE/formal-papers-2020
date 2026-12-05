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

public import Papers.arxiv_2010_09492.Multiplicity
public import TauCeti.Algebra.Polynomial.Roots

/-!
# Root Multiplicities, Corresponding Polynomials, and Maximal Multiplicity

This module completes Section 1.2 of Ziqi Liu's preprint *Examples on the sharpness of an
inequality about multiplicities over hyperfields* (`arXiv:2010.09492v1`):

1. **Point and set multiplicities**: `HyperPoly.mult` and `HyperPoly.multSet` (Definition 1.2.6),
   degree bounds `mult_le_deg` and `multSet_le_deg`, recursive `sSup` unfoldings, optimal
   quotient factor extraction (`exists_hmul_mult_eq`, `exists_hmul_multSet_eq`), and Viro
   multiplicity examples (Example 1.2.7).
2. **Corresponding polynomials and classical comparison**: `HyperPoly.mapPoly`,
   `HyperPoly.ofPoly`, `HyperPoly.toPoly`, `HyperPoly.IsCorrespondingPoly` (Definition 1.2.8),
   equality of hyperfield multiplicity on `DiscreteHyper L` with `Polynomial.rootMultiplicity`
   (`mult_ofPoly_eq_rootMultiplicity`), multiplicity comparison examples (Example 1.2.9, with a
   compiling counterexample for the coefficient typo in Example 1.2.9(2)), and characterization of
   maximal-multiplicity monic polynomials when `x + x = {x}` (Proposition 1.2.10).

## Main declarations

- `Papers.arxiv_2010_09492.HyperPoly.mult`,
  `Papers.arxiv_2010_09492.HyperPoly.multSet`: point and subset root multiplicities.
- `Papers.arxiv_2010_09492.HyperPoly.mapPoly`,
  `Papers.arxiv_2010_09492.HyperPoly.ofPoly`,
  `Papers.arxiv_2010_09492.HyperPoly.toPoly`,
  `Papers.arxiv_2010_09492.HyperPoly.IsCorrespondingPoly`: polynomial pushforward and
  corresponding polynomials.
- `Papers.arxiv_2010_09492.HyperPoly.mult_ofPoly_eq_rootMultiplicity`: comparison with
  `Polynomial.rootMultiplicity`.
- `Papers.arxiv_2010_09492.HyperPoly.eq_of_mult_eq_deg_of_hadd_self_singleton`: maximal
  multiplicity characterization when `x + x = {x}` (Proposition 1.2.10).

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`):
  - Section 1.2: `HyperPoly.mult` and `HyperPoly.multSet` (Definition 1.2.6),
    `HyperPoly.example_1_2_7_part1` and `HyperPoly.example_1_2_7_part2` (Example 1.2.7),
    `HyperPoly.mapPoly`, `HyperPoly.ofPoly`, `HyperPoly.IsCorrespondingPoly` (Definition 1.2.8),
    `HyperPoly.example_1_2_9_part1` and `HyperPoly.example_1_2_9_part2` (Example 1.2.9),
    `HyperPoly.eq_of_mult_eq_deg_of_hadd_self_singleton` (Proposition 1.2.10).

## Formalization notes

- Example 1.2.9(2) (`main.tex`, lines 254–257) prints `g : ℂ → ℝ` for `ℂ → 𝕍` and states that
  `q(T) = T^3 + 2T - 3` has corresponding polynomial `q̄(T) = T^3 + 4T + 5` under `ℂ → 𝕍`;
  under `z ↦ |z|`, `T^3 + 2T - 3` maps to `T^3 + 2T + 3` (`|2| = 2 ≠ 4`, `|-3| = 3 ≠ 5`), while
  `q(T) = T^3 + 4T + 5` maps to `T^3 + 4T + 5` and has no roots of modulus `2`. Formalized in
  `HyperPoly.example_1_2_9_part2` and `HyperPoly.example_1_2_9_part2_erratum_counterexample`.
-/

public section

namespace Papers.arxiv_2010_09492
namespace HyperPoly

/-! ### 1. Root and Set Multiplicities (Definition 1.2.6 & Example 1.2.7) -/

/-- Auxiliary bounded-degree recursion for root multiplicity `mult_a(p)`. -/
noncomputable def multAux {F : Type*} [KrasnerHyperfield F] (a : F) : ℕ → HyperPoly F → ℕ
  | 0, _ => 0
  | n + 1, p => by
    classical
    exact if ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q then
      1 + sSup {m : ℕ | ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q ∧ multAux a n q = m}
    else 0

/-- Multiplicity `mult_a(p)` of `a : F` as a root of `p : HyperPoly F`. -/
noncomputable def mult {F : Type*} [KrasnerHyperfield F] (a : F) (p : HyperPoly F) : ℕ :=
  multAux a p.deg p

/-- Auxiliary bounded-degree recursion for set multiplicity `mult_S(p)`. -/
noncomputable def multSetAux {F : Type*} [KrasnerHyperfield F] (S : Set F) : ℕ → HyperPoly F → ℕ
  | 0, _ => 0
  | n + 1, p => by
    classical
    exact if ∃ a ∈ S, ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q then
      1 + sSup {m : ℕ | ∃ a ∈ S, ∃ q : HyperPoly F,
        p ∈ (X_sub_C a).hmul q ∧ multSetAux S n q = m}
    else 0

/-- Multiplicity `mult_S(p)` of a subset `S ⊆ F` for `p : HyperPoly F`. -/
noncomputable def multSet {F : Type*} [KrasnerHyperfield F] (S : Set F) (p : HyperPoly F) : ℕ :=
  multSetAux S p.deg p

private theorem multAux_le {F : Type*} [KrasnerHyperfield F] (a : F) (n : ℕ) (p : HyperPoly F) :
    multAux a n p ≤ n := by
  classical
  induction n generalizing p with
  | zero => exact le_rfl
  | succ n ih =>
    dsimp [multAux]
    split_ifs with h
    · obtain ⟨q₀, hq₀⟩ := h
      have hbdd : BddAbove {m : ℕ | ∃ q : HyperPoly F,
          p ∈ (X_sub_C a).hmul q ∧ multAux a n q = m} :=
        ⟨n, fun m ⟨q, _, hm⟩ ↦ hm ▸ ih q⟩
      have hsup : sSup {m : ℕ | ∃ q : HyperPoly F,
          p ∈ (X_sub_C a).hmul q ∧ multAux a n q = m} ≤ n :=
        csSup_le ⟨multAux a n q₀, q₀, hq₀, rfl⟩ (fun m ⟨q, _, hm⟩ ↦ hm ▸ ih q)
      omega
    · exact Nat.zero_le _

/-- Root multiplicity never exceeds polynomial degree. -/
theorem mult_le_deg {F : Type*} [KrasnerHyperfield F] (a : F) (p : HyperPoly F) :
    mult a p ≤ p.deg :=
  multAux_le a p.deg p

/-- If `a` is not a root of `p`, then `mult a p = 0`. -/
theorem mult_eq_zero_of_not_mem_eval {F : Type*} [KrasnerHyperfield F] {a : F} {p : HyperPoly F}
    (ha : (0 : F) ∉ p.eval a) : mult a p = 0 := by
  classical
  have hno : ¬ ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q :=
    fun h ↦ ha ((zero_mem_eval_iff_exists_hmul p a).mpr h)
  cases hdeg : p.deg with
  | zero => dsimp [mult]; rw [hdeg]; rfl
  | succ d =>
    dsimp [mult]; rw [hdeg]; dsimp [multAux]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hno)

/-- Recursive unfolding of `mult a p` when `0 ∈ p.eval a`. -/
theorem mult_eq_one_add_sSup {F : Type*} [KrasnerHyperfield F] {a : F} {p : HyperPoly F}
    (ha : (0 : F) ∈ p.eval a) :
    mult a p = 1 + sSup {m : ℕ | ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q ∧ mult a q = m} := by
  classical
  have hex : ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q :=
    (zero_mem_eval_iff_exists_hmul p a).mp ha
  obtain ⟨q₀, hq₀⟩ := hex
  have hdeg : p.deg = q₀.deg + 1 := ((mem_hmul_X_sub_C_iff a p q₀).mp hq₀).1
  dsimp [mult]
  rw [hdeg]
  dsimp [multAux]
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨q₀, hq₀⟩ hn)]
  apply congrArg (fun S ↦ 1 + sSup S)
  ext m; simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨q, hq, hm⟩
  · have hqd : q.deg = q₀.deg := by
      have := ((mem_hmul_X_sub_C_iff a p q).mp hq).1; omega
    exact ⟨q, hq, by rwa [hqd]⟩
  · have hqd : q.deg = q₀.deg := by
      have := ((mem_hmul_X_sub_C_iff a p q).mp hq).1; omega
    exact ⟨q, hq, by rwa [← hqd]⟩

/-- Lower bound `1 + mult a q ≤ mult a p` whenever `p ∈ (X_sub_C a).hmul q`. -/
theorem succ_mult_le_of_hmul {F : Type*} [KrasnerHyperfield F] {a : F} {p q : HyperPoly F}
    (hq : p ∈ (X_sub_C a).hmul q) : 1 + mult a q ≤ mult a p := by
  have ha : (0 : F) ∈ p.eval a := (zero_mem_eval_iff_exists_hmul p a).mpr ⟨q, hq⟩
  rw [mult_eq_one_add_sSup ha]
  have hbdd : BddAbove {m : ℕ | ∃ q' : HyperPoly F, p ∈ (X_sub_C a).hmul q' ∧ mult a q' = m} := by
    refine ⟨p.deg, fun m ⟨q', hq', hm⟩ ↦ ?_⟩
    have hdeg := ((mem_hmul_X_sub_C_iff a p q').mp hq').1
    have hle := mult_le_deg a q'
    omega
  exact Nat.add_le_add_left (le_csSup hbdd ⟨q, hq, rfl⟩) 1

/-- Existence of an optimal quotient `q` achieving `mult a p = 1 + mult a q` when `0 ∈ p.eval a`. -/
theorem exists_hmul_mult_eq {F : Type*} [KrasnerHyperfield F] {a : F} {p : HyperPoly F}
    (ha : (0 : F) ∈ p.eval a) :
    ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q ∧ mult a p = 1 + mult a q := by
  obtain ⟨q₀, hq₀⟩ := (zero_mem_eval_iff_exists_hmul p a).mp ha
  let A : Set ℕ := {m : ℕ | ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q ∧ mult a q = m}
  have hne : A.Nonempty := ⟨mult a q₀, q₀, hq₀, rfl⟩
  have hbdd : BddAbove A := by
    refine ⟨p.deg, fun m ⟨q, hq, hm⟩ ↦ ?_⟩
    have hdeg := ((mem_hmul_X_sub_C_iff a p q).mp hq).1
    have hle := mult_le_deg a q
    omega
  obtain ⟨q, hq, hmq⟩ := Nat.sSup_mem hne hbdd
  exact ⟨q, hq, by rw [mult_eq_one_add_sSup ha, hmq]⟩

/-- Characterization `1 ≤ mult a p ↔ 0 ∈ p.eval a`. -/
theorem one_le_mult_iff {F : Type*} [KrasnerHyperfield F] (a : F) (p : HyperPoly F) :
    1 ≤ mult a p ↔ (0 : F) ∈ p.eval a := by
  refine ⟨fun h ↦ ?_, fun ha ↦ ?_⟩
  · by_contra hna
    rw [mult_eq_zero_of_not_mem_eval hna] at h
    omega
  · rw [mult_eq_one_add_sSup ha]; omega

private theorem multSetAux_le {F : Type*} [KrasnerHyperfield F] (S : Set F) (n : ℕ)
    (p : HyperPoly F) : multSetAux S n p ≤ n := by
  classical
  induction n generalizing p with
  | zero => exact le_rfl
  | succ n ih =>
    dsimp [multSetAux]
    split_ifs with h
    · obtain ⟨a₀, ha₀, q₀, hq₀⟩ := h
      have hbdd : BddAbove {m : ℕ | ∃ a ∈ S, ∃ q : HyperPoly F,
          p ∈ (X_sub_C a).hmul q ∧ multSetAux S n q = m} :=
        ⟨n, fun m ⟨_, _, q, _, hm⟩ ↦ hm ▸ ih q⟩
      have hsup : sSup {m : ℕ | ∃ a ∈ S, ∃ q : HyperPoly F,
          p ∈ (X_sub_C a).hmul q ∧ multSetAux S n q = m} ≤ n :=
        csSup_le ⟨multSetAux S n q₀, a₀, ha₀, q₀, hq₀, rfl⟩ (fun m ⟨_, _, q, _, hm⟩ ↦ hm ▸ ih q)
      omega
    · exact Nat.zero_le _

/-- Set multiplicity never exceeds polynomial degree. -/
theorem multSet_le_deg {F : Type*} [KrasnerHyperfield F] (S : Set F) (p : HyperPoly F) :
    multSet S p ≤ p.deg :=
  multSetAux_le S p.deg p

/-- If `p` has no root in `S`, then `multSet S p = 0`. -/
theorem multSet_eq_zero_of_no_root {F : Type*} [KrasnerHyperfield F] {S : Set F} {p : HyperPoly F}
    (hS : ∀ a ∈ S, (0 : F) ∉ p.eval a) : multSet S p = 0 := by
  classical
  have hno : ¬ ∃ a ∈ S, ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q := by
    rintro ⟨a, ha, q, hq⟩
    exact hS a ha ((zero_mem_eval_iff_exists_hmul p a).mpr ⟨q, hq⟩)
  cases hdeg : p.deg with
  | zero => dsimp [multSet]; rw [hdeg]; rfl
  | succ d =>
    dsimp [multSet]; rw [hdeg]; dsimp [multSetAux]
    exact ite_eq_right_iff.mpr (fun h ↦ absurd h hno)

/-- Recursive unfolding of `multSet S p` when `p` has a root in `S`. -/
theorem multSet_eq_one_add_sSup {F : Type*} [KrasnerHyperfield F] {S : Set F} {p : HyperPoly F}
    (hS : ∃ a ∈ S, (0 : F) ∈ p.eval a) :
    multSet S p = 1 + sSup {m : ℕ | ∃ a ∈ S, ∃ q : HyperPoly F,
      p ∈ (X_sub_C a).hmul q ∧ multSet S q = m} := by
  classical
  obtain ⟨a₀, ha₀, hev⟩ := hS
  obtain ⟨q₀, hq₀⟩ := (zero_mem_eval_iff_exists_hmul p a₀).mp hev
  have hdeg : p.deg = q₀.deg + 1 := ((mem_hmul_X_sub_C_iff a₀ p q₀).mp hq₀).1
  dsimp [multSet]
  rw [hdeg]
  dsimp [multSetAux]
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨a₀, ha₀, q₀, hq₀⟩ hn)]
  apply congrArg (fun S ↦ 1 + sSup S)
  ext m; simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨a, ha, q, hq, hm⟩
  · have hqd : q.deg = q₀.deg := by
      have := ((mem_hmul_X_sub_C_iff a p q).mp hq).1; omega
    exact ⟨a, ha, q, hq, by rwa [hqd]⟩
  · have hqd : q.deg = q₀.deg := by
      have := ((mem_hmul_X_sub_C_iff a p q).mp hq).1; omega
    exact ⟨a, ha, q, hq, by rwa [← hqd]⟩

/-- Lower bound `1 + multSet S q ≤ multSet S p` whenever `p ∈ (X_sub_C a).hmul q` for `a ∈ S`. -/
theorem succ_multSet_le_of_hmul {F : Type*} [KrasnerHyperfield F] {S : Set F} {a : F}
    (ha : a ∈ S) {p q : HyperPoly F} (hq : p ∈ (X_sub_C a).hmul q) :
    1 + multSet S q ≤ multSet S p := by
  have hS : ∃ b ∈ S, (0 : F) ∈ p.eval b :=
    ⟨a, ha, (zero_mem_eval_iff_exists_hmul p a).mpr ⟨q, hq⟩⟩
  rw [multSet_eq_one_add_sSup hS]
  have hbdd : BddAbove {m : ℕ | ∃ b ∈ S, ∃ q' : HyperPoly F,
      p ∈ (X_sub_C b).hmul q' ∧ multSet S q' = m} := by
    refine ⟨p.deg, fun m ⟨b, _, q', hq', hm⟩ ↦ ?_⟩
    have hdeg := ((mem_hmul_X_sub_C_iff b p q').mp hq').1
    have hle := multSet_le_deg S q'
    omega
  exact Nat.add_le_add_left (le_csSup hbdd ⟨a, ha, q, hq, rfl⟩) 1

/-- Existence of an optimal `a ∈ S` and quotient `q` achieving `multSet S p = 1 + multSet S q`. -/
theorem exists_hmul_multSet_eq {F : Type*} [KrasnerHyperfield F] {S : Set F} {p : HyperPoly F}
    (hS : ∃ a ∈ S, (0 : F) ∈ p.eval a) :
    ∃ a ∈ S, ∃ q : HyperPoly F, p ∈ (X_sub_C a).hmul q ∧ multSet S p = 1 + multSet S q := by
  obtain ⟨a₀, ha₀, hev⟩ := hS
  obtain ⟨q₀, hq₀⟩ := (zero_mem_eval_iff_exists_hmul p a₀).mp hev
  let A : Set ℕ := {m : ℕ | ∃ a ∈ S, ∃ q : HyperPoly F,
    p ∈ (X_sub_C a).hmul q ∧ multSet S q = m}
  have hne : A.Nonempty := ⟨multSet S q₀, a₀, ha₀, q₀, hq₀, rfl⟩
  have hbdd : BddAbove A := by
    refine ⟨p.deg, fun m ⟨b, _, q, hq, hm⟩ ↦ ?_⟩
    have hdeg := ((mem_hmul_X_sub_C_iff b p q).mp hq).1
    have hle := multSet_le_deg S q
    omega
  obtain ⟨a, ha, q, hq, hmq⟩ := Nat.sSup_mem hne hbdd
  exact ⟨a, ha, q, hq, by rw [multSet_eq_one_add_sSup ⟨a₀, ha₀, hev⟩, hmq]⟩

/-- Example: for `p(T) = T^2 + 3T + 1` over `𝕍`, `mult_3(p) = 1`. -/
theorem example_1_2_7_part1 :
    ∃ p : HyperPoly ViroHyperfield,
      p.deg = 2 ∧ p.coeff 2 = 1 ∧ p.coeff 1 = ⟨3⟩ ∧ p.coeff 0 = 1 ∧
      mult ⟨3⟩ p = 1 := by
  obtain ⟨p, hpdeg, hc2, hc1, hc0⟩ :
      ∃ p : HyperPoly ViroHyperfield,
        p.deg = 2 ∧ p.coeff 2 = 1 ∧ p.coeff 1 = ⟨3⟩ ∧ p.coeff 0 = 1 := by
    let c : Fin 3 → ViroHyperfield := ![1, ⟨3⟩, 1]
    have hc : c (Fin.last 2) ≠ 0 := one_ne_zero
    refine ⟨ofFn 2 c hc, rfl, ?_, ?_, ?_⟩
    · rw [coeff_ofFn_of_le 2 c hc (by decide)]; rfl
    · rw [coeff_ofFn_of_le 2 c hc (by decide)]; rfl
    · rw [coeff_ofFn_of_le 2 c hc (by decide)]; rfl
  have h3sq : (⟨3⟩ : ViroHyperfield) * ⟨3⟩ = ⟨9⟩ := by
    apply ViroHyperfield.ext; apply NNReal.eq
    rw [ViroHyperfield.val_mul, NNReal.coe_mul]
    norm_num
  have hroot : (0 : ViroHyperfield) ∈ p.eval ⟨3⟩ := by
    rw [eval_def, hpdeg]
    have hr : (List.range 3).reverse = [2, 1, 0] := rfl
    rw [hr]
    simp only [List.map_cons, List.map_nil, hc2, hc1, hc0, one_mul, pow_two, pow_one, pow_zero,
      mul_one, h3sq, haddList_cons_cons, haddList_singleton, haddLeft_singleton, mem_haddLeft_iff]
    refine ⟨⟨9⟩, ?_, ?_⟩
    · rw [ViroHyperfield.mem_hadd_iff, ViroHyperfield.val_one]
      simp only [NNReal.coe_ofNat, NNReal.coe_one]
      norm_num
    · rw [ViroHyperfield.mem_hadd_iff, ViroHyperfield.val_zero]
      simp only [NNReal.coe_ofNat, NNReal.coe_zero]
      norm_num
  have hle1 : mult ⟨3⟩ p ≤ 1 := by
    by_contra hgt
    have hge2 : 1 + 1 ≤ mult ⟨3⟩ p := Nat.lt_of_not_ge hgt
    obtain ⟨q, hq, hmq⟩ := exists_hmul_mult_eq hroot
    rw [hmq] at hge2
    have hq_mult : 1 ≤ mult ⟨3⟩ q := Nat.le_of_add_le_add_left hge2
    have hq_root : (0 : ViroHyperfield) ∈ q.eval ⟨3⟩ := (one_le_mult_iff ⟨3⟩ q).mp hq_mult
    rcases (mem_hmul_X_sub_C_iff ⟨3⟩ p q).mp hq with ⟨hqdeg, hq0, _, hq2⟩
    have hq_deg1 : q.deg = 1 := Nat.succ.inj (hqdeg.symm.trans hpdeg)
    rw [hq_deg1, hc2] at hq2
    rw [hc0, ViroHyperfield.neg_eq_self] at hq0
    have hv0 : (1 : ℝ) = 3 * ((q.coeff 0).val : ℝ) := by
      have h := congrArg (fun w : ViroHyperfield ↦ (w.val : ℝ)) hq0
      simpa only [ViroHyperfield.val_one, ViroHyperfield.val_mul, NNReal.coe_one,
        NNReal.coe_mul, NNReal.coe_ofNat] using h
    rw [eval_def, hq_deg1] at hq_root
    have hr2 : (List.range 2).reverse = [1, 0] := rfl
    rw [hr2] at hq_root
    simp only [List.map_cons, List.map_nil, ← hq2, one_mul, pow_one, pow_zero, mul_one,
      haddList_cons_cons, haddList_singleton, haddLeft_singleton,
      Polygroup.zero_mem_hadd_iff, ViroHyperfield.neg_eq_self] at hq_root
    have hv1 : ((q.coeff 0).val : ℝ) = 3 := by
      have h := congrArg (fun w : ViroHyperfield ↦ (w.val : ℝ)) hq_root
      simpa only [NNReal.coe_ofNat] using h
    rw [hv1] at hv0
    norm_num at hv0
  exact ⟨p, hpdeg, hc2, hc1, hc0, le_antisymm hle1 ((one_le_mult_iff ⟨3⟩ p).mpr hroot)⟩

/-- Example: for `p(T) = T^2 + 3T + 1` over `𝕍` and `S = [1, +∞)`, `mult_S(p) = 1`. -/
theorem example_1_2_7_part2 :
    ∃ p : HyperPoly ViroHyperfield,
      p.deg = 2 ∧ p.coeff 2 = 1 ∧ p.coeff 1 = ⟨3⟩ ∧ p.coeff 0 = 1 ∧
      multSet {x : ViroHyperfield | (1 : ViroHyperfield) ≤ x} p = 1 := by
  obtain ⟨p, hdeg, hc2, hc1, hc0, hm3⟩ := example_1_2_7_part1
  let S : Set ViroHyperfield := {x : ViroHyperfield | (1 : ViroHyperfield) ≤ x}
  have h3S : (⟨3⟩ : ViroHyperfield) ∈ S := by
    change (1 : ViroHyperfield) ≤ ⟨3⟩
    rw [ViroHyperfield.le_iff_val_le, ViroHyperfield.val_one, ← NNReal.coe_le_coe]
    simp only [NNReal.coe_one, NNReal.coe_ofNat]; norm_num
  have hroot3 : (0 : ViroHyperfield) ∈ p.eval ⟨3⟩ := (one_le_mult_iff ⟨3⟩ p).mp (by omega)
  have hge1 : 1 ≤ multSet S p := by
    rw [multSet_eq_one_add_sSup ⟨(⟨3⟩ : ViroHyperfield), h3S, hroot3⟩]; omega
  have hle1 : multSet S p ≤ 1 := by
    by_contra hgt
    obtain ⟨s, hsS, q, hq, hmq⟩ := exists_hmul_multSet_eq ⟨(⟨3⟩ : ViroHyperfield), h3S, hroot3⟩
    have hq_ge1 : 1 ≤ multSet S q := by omega
    have hq_nonroot : ∃ t ∈ S, (0 : ViroHyperfield) ∈ q.eval t := by
      by_contra hno
      push Not at hno
      rw [multSet_eq_zero_of_no_root hno] at hq_ge1
      omega
    obtain ⟨t, htS, hqt⟩ := hq_nonroot
    rcases (mem_hmul_X_sub_C_iff s p q).mp hq with ⟨hqdeg, hq0, hq1, hq2⟩
    have hq_deg1 : q.deg = 1 := by omega
    rw [hq_deg1, hc2] at hq2
    rw [hc0, ViroHyperfield.neg_eq_self] at hq0
    rw [eval_def, hq_deg1] at hqt
    have hr2 : (List.range 2).reverse = [1, 0] := rfl
    rw [hr2] at hqt
    simp only [List.map_cons, List.map_nil, ← hq2, one_mul, pow_one, pow_zero, mul_one,
      haddList_cons_cons, haddList_singleton, haddLeft_singleton,
      Polygroup.zero_mem_hadd_iff, ViroHyperfield.neg_eq_self] at hqt
    have hst1 : (s.val : ℝ) * (t.val : ℝ) = 1 := by
      have hv := congrArg (fun w : ViroHyperfield ↦ (w.val : ℝ)) hq0
      rw [hqt] at hv
      simpa [ViroHyperfield.val_one, ViroHyperfield.val_mul] using hv.symm
    have hs1 : (1 : ℝ) ≤ (s.val : ℝ) := by
      have h : (1 : ViroHyperfield).val ≤ s.val := ViroHyperfield.le_iff_val_le.mp hsS
      exact_mod_cast h
    have ht1 : (1 : ℝ) ≤ (t.val : ℝ) := by
      have h : (1 : ViroHyperfield).val ≤ t.val := ViroHyperfield.le_iff_val_le.mp htS
      exact_mod_cast h
    have hs_eq1 : s = 1 := by
      apply ViroHyperfield.ext; apply NNReal.eq
      rw [ViroHyperfield.val_one, NNReal.coe_one]; nlinarith
    have ht_eq1 : t = 1 := by
      apply ViroHyperfield.ext; apply NNReal.eq
      rw [ViroHyperfield.val_one, NNReal.coe_one]; nlinarith
    have hq1' := hq1 1 le_rfl (by omega)
    rw [hc1, ViroHyperfield.neg_eq_self, Nat.sub_self, ← hq2, hqt, hs_eq1, ht_eq1, mul_one,
      ViroHyperfield.mem_hadd_iff, ViroHyperfield.val_one] at hq1'
    simp only [NNReal.coe_ofNat, NNReal.coe_one] at hq1'
    norm_num at hq1'
  exact ⟨p, hdeg, hc2, hc1, hc0, le_antisymm hle1 hge1⟩

/-! ### 2. Corresponding Polynomials and Classical Multiplicity Bridge (Definition 1.2.8) -/

/-- Image `f(p)` of a hyperfield polynomial under a hyperfield homomorphism `f : F₁ → F₂`. -/
def mapPoly {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]
    (f : HyperfieldHom F₁ F₂) (p : HyperPoly F₁) : HyperPoly F₂ where
  deg := p.deg
  coeff i := f (p.coeff i)
  coeff_eq_zero_of_gt hi := by rw [p.coeff_eq_zero_of_gt hi, f.map_zero]
  leading_ne_zero h := p.leading_ne_zero (f.map_eq_zero_iff.mp h)

/-- Degree of `mapPoly f p`. -/
@[simp, grind =] theorem deg_mapPoly {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]
    (f : HyperfieldHom F₁ F₂) (p : HyperPoly F₁) : (p.mapPoly f).deg = p.deg := by rfl

/-- Coefficients of `mapPoly f p`. -/
@[simp, grind =] theorem coeff_mapPoly {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]
    (f : HyperfieldHom F₁ F₂) (p : HyperPoly F₁) (i : ℕ) :
    (p.mapPoly f).coeff i = f (p.coeff i) := by rfl

/-- Embed a nonzero classical polynomial `P : Polynomial L` over a field `L` as a
`HyperPoly (DiscreteHyper L)`. -/
def ofPoly {L : Type*} [Field L] (P : Polynomial L) (hP : P ≠ 0) :
    HyperPoly (DiscreteHyper L) where
  deg := P.natDegree
  coeff i := ⟨P.coeff i⟩
  coeff_eq_zero_of_gt hi := DiscreteHyper.ext (Polynomial.coeff_eq_zero_of_natDegree_lt hi)
  leading_ne_zero h := Polynomial.leadingCoeff_ne_zero.mpr hP (congrArg DiscreteHyper.val h)

/-- Degree of `ofPoly P hP`. -/
@[simp, grind =] theorem deg_ofPoly {L : Type*} [Field L] (P : Polynomial L) (hP : P ≠ 0) :
    (ofPoly P hP).deg = P.natDegree := by rfl

/-- Coefficients of `ofPoly P hP`. -/
@[simp, grind =] theorem coeff_ofPoly {L : Type*} [Field L] (P : Polynomial L) (hP : P ≠ 0)
    (i : ℕ) : (ofPoly P hP).coeff i = ⟨P.coeff i⟩ := by rfl

/-- A polynomial `p` over `F₁` is a **corresponding polynomial** of `p_bar` over `F₂` with
respect to `f : F₁ → F₂` when `p.mapPoly f = p_bar`. -/
def IsCorrespondingPoly {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]
    (f : HyperfieldHom F₁ F₂) (p_bar : HyperPoly F₂) (p : HyperPoly F₁) : Prop :=
  p.mapPoly f = p_bar

/-- Characterization of `IsCorrespondingPoly`. -/
@[simp, grind =] theorem isCorrespondingPoly_iff {F₁ F₂ : Type*} [KrasnerHyperfield F₁]
    [KrasnerHyperfield F₂] (f : HyperfieldHom F₁ F₂) (p_bar : HyperPoly F₂) (p : HyperPoly F₁) :
    IsCorrespondingPoly f p_bar p ↔ p.mapPoly f = p_bar := by rfl

/-- Reconstruct a classical `Polynomial L` from `p : HyperPoly (DiscreteHyper L)`. -/
noncomputable def toPoly {L : Type*} [Field L] (p : HyperPoly (DiscreteHyper L)) : Polynomial L :=
  ∑ i ∈ Finset.range (p.deg + 1), Polynomial.monomial i (p.coeff i).val

/-- Coefficients of `toPoly p`. -/
@[simp, grind =] theorem coeff_toPoly {L : Type*} [Field L] (p : HyperPoly (DiscreteHyper L))
    (i : ℕ) : (toPoly p).coeff i = (p.coeff i).val := by
  classical
  dsimp [toPoly]
  have hsum_coeff : (∑ j ∈ Finset.range (p.deg + 1),
      Polynomial.monomial j (p.coeff j).val).coeff i =
      ∑ j ∈ Finset.range (p.deg + 1), (Polynomial.monomial j (p.coeff j).val).coeff i :=
    map_sum (Polynomial.lcoeff L i) _ _
  rw [hsum_coeff]
  by_cases hi : i ≤ p.deg
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi
      rw [Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hbi)]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hnot
  · push Not at hi
    rw [p.coeff_eq_zero_of_gt hi]
    apply Finset.sum_eq_zero
    intro b hb
    have hb_le : b ≤ p.deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- `toPoly p` is never the zero polynomial. -/
theorem toPoly_ne_zero {L : Type*} [Field L] (p : HyperPoly (DiscreteHyper L)) :
    toPoly p ≠ 0 := by
  intro h
  have hc := congrArg (fun P : Polynomial L ↦ P.coeff p.deg) h
  rw [coeff_toPoly, Polynomial.coeff_zero] at hc
  exact p.leading_ne_zero (DiscreteHyper.ext hc)

/-- `natDegree` of `toPoly p` equals `p.deg`. -/
@[simp, grind =] theorem natDegree_toPoly {L : Type*} [Field L]
    (p : HyperPoly (DiscreteHyper L)) : (toPoly p).natDegree = p.deg := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [coeff_toPoly, p.coeff_eq_zero_of_gt hi]
    rfl
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [coeff_toPoly]
    intro h
    exact p.leading_ne_zero (DiscreteHyper.ext h)

/-- Left inverse `ofPoly (toPoly p) = p`. -/
@[simp] theorem ofPoly_toPoly {L : Type*} [Field L] (p : HyperPoly (DiscreteHyper L)) :
    ofPoly (toPoly p) (toPoly_ne_zero p) = p := by
  ext i
  · exact natDegree_toPoly p
  · exact coeff_toPoly p i

/-- Right inverse `toPoly (ofPoly P hP) = P`. -/
@[simp] theorem toPoly_ofPoly {L : Type*} [Field L] (P : Polynomial L) (hP : P ≠ 0) :
    toPoly (ofPoly P hP) = P := by
  ext i
  rw [coeff_toPoly, coeff_ofPoly]

/-- `haddList` over `DiscreteHyper G` reduces to the singleton sum. -/
theorem haddList_discrete {G : Type*} [AddCommGroup G] (l : List (DiscreteHyper G)) :
    haddList l = {⟨(l.map DiscreteHyper.val).sum⟩} := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [Polygroup.haddList_cons, ih, haddLeft_singleton, DiscreteHyper.hadd_def,
      List.map_cons, List.sum_cons]

/-- `toPoly` sends `X_sub_C ⟨a⟩` to `Polynomial.X - Polynomial.C a`. -/
@[simp] theorem toPoly_X_sub_C {L : Type*} [Field L] (a : L) :
    toPoly (X_sub_C (⟨a⟩ : DiscreteHyper L)) = Polynomial.X - Polynomial.C a := by
  ext i
  rw [coeff_toPoly, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  rcases i with _ | _ | i
  · simp
  · simp
  · rw [coeff_X_sub_C_of_gt _ (by omega)]
    simp

/-- Hypermultiplication over `DiscreteHyper L` agrees with classical polynomial multiplication. -/
theorem mem_hmul_discrete_iff {L : Type*} [Field L]
    (p q r : HyperPoly (DiscreteHyper L)) :
    r ∈ p.hmul q ↔ toPoly r = toPoly p * toPoly q := by
  have hsum_range : ∀ (n : ℕ) (g : ℕ → L),
      ((List.range n).map g).sum = ∑ k ∈ Finset.range n, g k := by
    intro n g
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp
  have hsum : ∀ i : ℕ,
      (((List.range (i + 1)).map (fun k ↦ p.coeff k * q.coeff (i - k))).map
        DiscreteHyper.val).sum = (toPoly p * toPoly q).coeff i := by
    intro i
    rw [List.map_map, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y ↦ (toPoly p).coeff x * (toPoly q).coeff y)]
    have hmap : ((List.range (i + 1)).map (DiscreteHyper.val ∘
        fun k ↦ p.coeff k * q.coeff (i - k))).sum =
        ∑ k ∈ Finset.range (i + 1), (p.coeff k).val * (q.coeff (i - k)).val := by
      have hlist : (List.range (i + 1)).map (DiscreteHyper.val ∘
          fun k ↦ p.coeff k * q.coeff (i - k)) =
          (List.range (i + 1)).map (fun k ↦ (p.coeff k).val * (q.coeff (i - k)).val) := rfl
      rw [hlist, hsum_range]
    rw [hmap]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coeff_toPoly, coeff_toPoly]
  simp only [mem_hmul_iff, haddList_discrete, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, hcoeff⟩
    ext i
    rw [coeff_toPoly, ← hsum i]
    exact congrArg DiscreteHyper.val (hcoeff i)
  · intro h
    refine ⟨?_, fun i ↦ DiscreteHyper.ext ?_⟩
    · rw [← natDegree_toPoly r, ← natDegree_toPoly p, ← natDegree_toPoly q, h,
        Polynomial.natDegree_mul (toPoly_ne_zero p) (toPoly_ne_zero q)]
    · rw [← coeff_toPoly r i, h, ← hsum i]

/-- For a nonzero classical polynomial `P : Polynomial L` over a field `L`, the hyperfield root
multiplicity of `ofPoly P hP` at `⟨a⟩ : DiscreteHyper L` equals `P.rootMultiplicity a`. -/
theorem mult_ofPoly_eq_rootMultiplicity {L : Type*} [Field L] (P : Polynomial L) (hP : P ≠ 0)
    (a : L) :
    mult (⟨a⟩ : DiscreteHyper L) (ofPoly P hP) = P.rootMultiplicity a := by
  classical
  induction hd : P.natDegree generalizing P with
  | zero =>
    have hnot_root : ¬ P.IsRoot a := fun hr ↦ by
      rcases Polynomial.dvd_iff_isRoot.mpr hr with ⟨Q, rfl⟩
      have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hP
      have hdeg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ0
      rw [Polynomial.natDegree_X_sub_C] at hdeg
      omega
    rw [Polynomial.rootMultiplicity_eq_zero hnot_root]
    apply mult_eq_zero_of_not_mem_eval
    rw [zero_mem_eval_iff_exists_hmul]
    rintro ⟨q, hq⟩
    rw [mem_hmul_discrete_iff, toPoly_ofPoly, toPoly_X_sub_C] at hq
    exact hnot_root (Polynomial.dvd_iff_isRoot.mp ⟨toPoly q, hq⟩)
  | succ n ih =>
    by_cases hdvd : Polynomial.X - Polynomial.C a ∣ P
    · rcases hdvd with ⟨Q, rfl⟩
      have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hP
      have hdegQ : Q.natDegree = n := by
        have hdeg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ0
        rw [Polynomial.natDegree_X_sub_C] at hdeg
        omega
      have hq_mem : ofPoly ((Polynomial.X - Polynomial.C a) * Q) hP ∈
          (X_sub_C (⟨a⟩ : DiscreteHyper L)).hmul (ofPoly Q hQ0) := by
        rw [mem_hmul_discrete_iff, toPoly_ofPoly, toPoly_X_sub_C, toPoly_ofPoly]
      have hroot : (0 : DiscreteHyper L) ∈
          (ofPoly ((Polynomial.X - Polynomial.C a) * Q) hP).eval ⟨a⟩ :=
        (zero_mem_eval_iff_exists_hmul _ _).mpr ⟨ofPoly Q hQ0, hq_mem⟩
      rw [mult_eq_one_add_sSup hroot, Polynomial.rootMultiplicity_mul hP,
        Polynomial.rootMultiplicity_X_sub_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ← ih Q hQ0 hdegQ]
      congr 1
      have hset : {m : ℕ | ∃ q : HyperPoly (DiscreteHyper L),
          ofPoly ((Polynomial.X - Polynomial.C a) * Q) hP ∈
            (X_sub_C (⟨a⟩ : DiscreteHyper L)).hmul q ∧
          mult (⟨a⟩ : DiscreteHyper L) q = m} =
          {mult (⟨a⟩ : DiscreteHyper L) (ofPoly Q hQ0)} := by
        ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨q, hq, rfl⟩
          rw [mem_hmul_discrete_iff, toPoly_ofPoly, toPoly_X_sub_C] at hq
          have hqQ : toPoly q = Q := mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero a) hq.symm
          have hq_eq : q = ofPoly Q hQ0 := by rw [← ofPoly_toPoly q]; congr
          rw [hq_eq]
        · rintro rfl
          exact ⟨ofPoly Q hQ0, hq_mem, rfl⟩
      rw [hset, csSup_singleton]
    · have hnot_root : ¬ P.IsRoot a := fun hr ↦ hdvd (Polynomial.dvd_iff_isRoot.mpr hr)
      rw [Polynomial.rootMultiplicity_eq_zero hnot_root]
      apply mult_eq_zero_of_not_mem_eval
      rw [zero_mem_eval_iff_exists_hmul]
      rintro ⟨q, hq⟩
      rw [mem_hmul_discrete_iff, toPoly_ofPoly, toPoly_X_sub_C] at hq
      exact hdvd ⟨toPoly q, hq⟩

/-! ### 3. Multiplicity Comparison Examples and Maximal Multiplicity (Ex 1.2.9 & Prop 1.2.10) -/

/-- For `p(T) = T^2 - 3T + 2 ∈ ℝ[T]` and `p_bar(T) = T^2 - T + 1` over `𝕊`,
`p` is a corresponding polynomial of `p_bar` with respect to `realSignHom` and
`mult_1(p_bar) = 2 = mult_1(p) + mult_2(p)`. -/
theorem example_1_2_9_part1 :
    let P : Polynomial ℝ := Polynomial.X ^ 2 - Polynomial.C 3 * Polynomial.X + Polynomial.C 2
    have hP : P ≠ 0 := by
      intro h; have hc := congrArg (fun Q : Polynomial ℝ ↦ Q.coeff 2) h; norm_num [P] at hc
    ∃ p_bar : HyperPoly SignHyperfield,
      p_bar.deg = 2 ∧ p_bar.coeff 2 = 1 ∧ p_bar.coeff 1 = -1 ∧ p_bar.coeff 0 = 1 ∧
      IsCorrespondingPoly realSignHom p_bar (ofPoly P hP) ∧
      mult (1 : SignHyperfield) p_bar = 2 ∧
      P.rootMultiplicity 1 + P.rootMultiplicity 2 = 2 := by
  intro P hP
  let p := ofPoly P hP
  let p_bar := p.mapPoly realSignHom
  have hpdeg : P.natDegree = 2 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi; rcases i with _ | _ | _ | i <;> simp [P] at hi ⊢
    · apply Polynomial.le_natDegree_of_ne_zero; simp [P]
  have hc0 : p_bar.coeff 0 = 1 := by
    change realSignHom ⟨P.coeff 0⟩ = 1
    have h0 : P.coeff 0 = 2 := by simp [P]
    rw [h0]; exact realSignHom_of_pos (by norm_num)
  have hc1 : p_bar.coeff 1 = -1 := by
    change realSignHom ⟨P.coeff 1⟩ = -1
    have h1 : P.coeff 1 = -3 := by simp [P]
    rw [h1]; exact realSignHom_of_neg (by norm_num)
  have hc2 : p_bar.coeff 2 = 1 := by
    change realSignHom ⟨P.coeff 2⟩ = 1
    have h2 : P.coeff 2 = 1 := by simp [P]
    rw [h2]; exact realSignHom_of_pos (by norm_num)
  let q_bar := X_sub_C (1 : SignHyperfield)
  have hq_mem : p_bar ∈ (X_sub_C (1 : SignHyperfield)).hmul q_bar := by
    rw [mem_hmul_X_sub_C_iff]
    refine ⟨by simp [p_bar, p, hpdeg, q_bar], ?_, ?_, ?_⟩
    · rw [hc0]; decide
    · intro i hi1 hi2
      have hi_eq : i = 1 := by simp [q_bar] at hi2; omega
      subst hi_eq
      rw [hc1, coeff_X_sub_C_one, coeff_X_sub_C_zero]
      change (-1 : SignHyperfield) ∈ HyperAdd.hadd (-1) (-1)
      simp
    · simp [q_bar, hc2]
  have hmult_q : mult (1 : SignHyperfield) q_bar = 1 := by
    have hq_root : (0 : SignHyperfield) ∈ q_bar.eval 1 := by
      rw [eval_def]
      change (0 : SignHyperfield) ∈ haddList ((List.range 2).reverse.map
        (fun i ↦ q_bar.coeff i * (1 : SignHyperfield) ^ i))
      have hr : (List.range 2).reverse = [1, 0] := rfl
      rw [hr]
      simp [q_bar, haddList_cons_cons, haddList_singleton, haddLeft_singleton]
    have hge : 1 ≤ mult (1 : SignHyperfield) q_bar := (one_le_mult_iff 1 q_bar).mpr hq_root
    have hle : mult (1 : SignHyperfield) q_bar ≤ 1 := mult_le_deg 1 q_bar
    omega
  have hmult_pbar : mult (1 : SignHyperfield) p_bar = 2 := by
    have hge : 2 ≤ mult (1 : SignHyperfield) p_bar := by
      have h := succ_mult_le_of_hmul hq_mem; omega
    have hle : mult (1 : SignHyperfield) p_bar ≤ 2 := by
      have h := mult_le_deg (1 : SignHyperfield) p_bar
      simp only [p_bar, deg_mapPoly, p, deg_ofPoly, hpdeg] at h; exact h
    omega
  have hfac : P = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C 2) := by
    dsimp [P]
    simp only [map_ofNat, map_one]
    ring
  have hrm1 : P.rootMultiplicity 1 = 1 := by
    rw [hfac, Polynomial.rootMultiplicity_mul (hfac ▸ hP),
      Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_eq_zero]
    intro hr
    have hev : (1 : ℝ) - 2 = 0 := by simpa [Polynomial.IsRoot] using hr
    norm_num at hev
  have hrm2 : P.rootMultiplicity 2 = 1 := by
    have hfac2 : P = (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C 1) := by
      rw [hfac, mul_comm]
    rw [hfac2, Polynomial.rootMultiplicity_mul (hfac2 ▸ hP),
      Polynomial.rootMultiplicity_X_sub_C_self, Polynomial.rootMultiplicity_eq_zero]
    intro hr
    have hev : (2 : ℝ) - 1 = 0 := by simpa [Polynomial.IsRoot] using hr
    norm_num at hev
  refine ⟨p_bar, ?_, hc2, hc1, hc0, rfl, hmult_pbar, by omega⟩
  simp [p_bar, p, hpdeg]

/-- For `p_bar(T) = T^3 + 4T + 5` over `𝕍`, `mult_2(p_bar) = 2`, whereas its actual
corresponding complex polynomial `Q_corr(T) = T^3 + 4T + 5 ∈ ℂ[T]` has no roots of
modulus `2`. -/
theorem example_1_2_9_part2 :
    let Q_corr : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X + Polynomial.C 5
    have hQ : Q_corr ≠ 0 := by
      intro h; have hc := congrArg (fun P : Polynomial ℂ ↦ P.coeff 3) h; norm_num [Q_corr] at hc
    ∃ p_bar : HyperPoly ViroHyperfield,
      p_bar.deg = 3 ∧ p_bar.coeff 3 = 1 ∧ p_bar.coeff 2 = 0 ∧
      p_bar.coeff 1 = ⟨4⟩ ∧ p_bar.coeff 0 = ⟨5⟩ ∧
      IsCorrespondingPoly complexViroHom p_bar (ofPoly Q_corr hQ) ∧
      mult (⟨2⟩ : ViroHyperfield) p_bar = 2 ∧
      ∀ z : ℂ, complexViroHom ⟨z⟩ = ⟨2⟩ → Q_corr.rootMultiplicity z = 0 := by
  intro Q_corr hQ
  let p_bar := (ofPoly Q_corr hQ).mapPoly complexViroHom
  have hQdeg : Q_corr.natDegree = 3 := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi; rcases i with _ | _ | _ | _ | i <;> simp [Q_corr] at hi ⊢
    · apply Polynomial.le_natDegree_of_ne_zero; simp [Q_corr]
  have hc0 : p_bar.coeff 0 = ⟨5⟩ := by
    apply ViroHyperfield.ext
    change ‖Q_corr.coeff 0‖₊ = (5 : NNReal)
    have h0 : Q_corr.coeff 0 = 5 := by simp [Q_corr]
    rw [h0]; ext; norm_num
  have hc1 : p_bar.coeff 1 = ⟨4⟩ := by
    apply ViroHyperfield.ext
    change ‖Q_corr.coeff 1‖₊ = (4 : NNReal)
    have h1 : Q_corr.coeff 1 = 4 := by simp [Q_corr]
    rw [h1]; ext; norm_num
  have hc2 : p_bar.coeff 2 = 0 := by
    apply ViroHyperfield.ext
    change ‖Q_corr.coeff 2‖₊ = (0 : NNReal)
    have h2 : Q_corr.coeff 2 = 0 := by simp [Q_corr]
    rw [h2]; simp
  have hc3 : p_bar.coeff 3 = 1 := by
    apply ViroHyperfield.ext
    change ‖Q_corr.coeff 3‖₊ = (1 : NNReal)
    have h3 : Q_corr.coeff 3 = 1 := by simp [Q_corr]
    rw [h3]; simp
  let c1 : Fin 3 → ViroHyperfield := ![⟨(5 / 2 : NNReal)⟩, ⟨2⟩, 1]
  have hc1_lead : c1 (Fin.last 2) ≠ 0 := one_ne_zero
  let q1 := ofFn 2 c1 hc1_lead
  let c2 : Fin 2 → ViroHyperfield := ![⟨(5 / 4 : NNReal)⟩, 1]
  have hc2_lead : c2 (Fin.last 1) ≠ 0 := one_ne_zero
  let q2 := ofFn 1 c2 hc2_lead
  have hq2_1 : q2.coeff 1 = 1 := by dsimp [q2]; rw [coeff_ofFn_of_le 1 c2 hc2_lead (by omega)]; rfl
  have hq2_0 : q2.coeff 0 = ⟨(5 / 4 : NNReal)⟩ := by
    dsimp [q2]; rw [coeff_ofFn_of_le 1 c2 hc2_lead (by omega)]; rfl
  have hq1_2 : q1.coeff 2 = 1 := by dsimp [q1]; rw [coeff_ofFn_of_le 2 c1 hc1_lead (by omega)]; rfl
  have hq1_1 : q1.coeff 1 = ⟨2⟩ := by
    dsimp [q1]; rw [coeff_ofFn_of_le 2 c1 hc1_lead (by omega)]; rfl
  have hq1_0 : q1.coeff 0 = ⟨(5 / 2 : NNReal)⟩ := by
    dsimp [q1]; rw [coeff_ofFn_of_le 2 c1 hc1_lead (by omega)]; rfl
  have hq1_mem : q1 ∈ (X_sub_C (⟨2⟩ : ViroHyperfield)).hmul q2 := by
    rw [mem_hmul_X_sub_C_iff]
    refine ⟨rfl, ?_, ?_, by change q1.coeff 2 = q2.coeff 1; rw [hq1_2, hq2_1]⟩
    · apply ViroHyperfield.ext; apply NNReal.eq
      rw [hq1_0, ViroHyperfield.neg_eq_self, hq2_0, ViroHyperfield.val_mul]
      simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]; norm_num
    · intro i hi1 hi2
      have hi_eq : i = 1 := by simp [q2] at hi2; omega
      subst hi_eq
      rw [hq1_1, ViroHyperfield.neg_eq_self, Nat.sub_self, hq2_1, hq2_0, mul_one,
        ViroHyperfield.mem_hadd_iff]
      simp only [NNReal.coe_div, NNReal.coe_ofNat]; norm_num
  have hp_mem : p_bar ∈ (X_sub_C (⟨2⟩ : ViroHyperfield)).hmul q1 := by
    rw [mem_hmul_X_sub_C_iff]
    refine ⟨by simp [p_bar, deg_ofPoly, hQdeg, q1], ?_, ?_,
      by change p_bar.coeff 3 = q1.coeff 2; rw [hc3, hq1_2]⟩
    · apply ViroHyperfield.ext; apply NNReal.eq
      rw [hc0, ViroHyperfield.neg_eq_self, hq1_0, ViroHyperfield.val_mul]
      simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]; norm_num
    · intro i hi1 hi2
      rcases (by simp [q1] at hi2; omega : i = 1 ∨ i = 2) with rfl | rfl
      · rw [hc1, ViroHyperfield.neg_eq_self, Nat.sub_self, hq1_1, hq1_0,
          ViroHyperfield.mem_hadd_iff, ViroHyperfield.val_mul]
        simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat]; norm_num
      · rw [hc2, ViroHyperfield.neg_eq_self, hq1_2, hq1_1, mul_one,
          ViroHyperfield.mem_hadd_iff, ViroHyperfield.val_zero]
        simp only [NNReal.coe_ofNat, NNReal.coe_zero]; norm_num
  have hmult_ge2 : 2 ≤ mult (⟨2⟩ : ViroHyperfield) p_bar := by
    have h1 : 1 ≤ mult (⟨2⟩ : ViroHyperfield) q1 := by
      have h := succ_mult_le_of_hmul hq1_mem; omega
    have h2 : 2 ≤ mult (⟨2⟩ : ViroHyperfield) p_bar := by
      have h := succ_mult_le_of_hmul hp_mem; omega
    exact h2
  have hmult_le2 : mult (⟨2⟩ : ViroHyperfield) p_bar ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ mult (⟨2⟩ : ViroHyperfield) p_bar := by omega
    have hroot0 : (0 : ViroHyperfield) ∈ p_bar.eval ⟨2⟩ :=
      (one_le_mult_iff (⟨2⟩ : ViroHyperfield) p_bar).mp (by omega)
    obtain ⟨r1, hr1, hmr1⟩ := exists_hmul_mult_eq hroot0
    have hroot1 : (0 : ViroHyperfield) ∈ r1.eval ⟨2⟩ :=
      (one_le_mult_iff (⟨2⟩ : ViroHyperfield) r1).mp (by omega)
    obtain ⟨r2, hr2, hmr2⟩ := exists_hmul_mult_eq hroot1
    have hroot2 : (0 : ViroHyperfield) ∈ r2.eval ⟨2⟩ :=
      (one_le_mult_iff (⟨2⟩ : ViroHyperfield) r2).mp (by omega)
    rcases (mem_hmul_X_sub_C_iff (⟨2⟩ : ViroHyperfield) p_bar r1).mp hr1 with ⟨hd1, h01, _, htop1⟩
    rcases (mem_hmul_X_sub_C_iff (⟨2⟩ : ViroHyperfield) r1 r2).mp hr2 with ⟨hd2, h02, _, htop2⟩
    have hpdeg : p_bar.deg = 3 := by simp [p_bar, deg_ofPoly, hQdeg]
    have hr1_deg : r1.deg = 2 := by omega
    have hr2_deg : r2.deg = 1 := by omega
    have hr2_lead : r2.coeff 1 = 1 := by
      rw [hr2_deg] at htop2
      rw [hr1_deg, hc3] at htop1
      exact htop2.symm.trans htop1.symm
    rw [eval_def, hr2_deg] at hroot2
    have hr_list : (List.range 2).reverse = [1, 0] := rfl
    rw [hr_list] at hroot2
    simp only [List.map_cons, List.map_nil, hr2_lead, one_mul, pow_one, pow_zero, mul_one,
      haddList_cons_cons, haddList_singleton, haddLeft_singleton,
      Polygroup.zero_mem_hadd_iff, ViroHyperfield.neg_eq_self] at hroot2
    have hv := congrArg (fun w : ViroHyperfield ↦ (w.val : ℝ)) h01
    rw [hc0, ViroHyperfield.neg_eq_self, h02, ViroHyperfield.neg_eq_self, hroot2] at hv
    simp only [ViroHyperfield.val_mul, NNReal.coe_mul, NNReal.coe_ofNat] at hv
    norm_num at hv
  refine ⟨p_bar, by simp [p_bar, deg_ofPoly, hQdeg], hc3, hc2, hc1, hc0, rfl,
    le_antisymm hmult_le2 hmult_ge2, fun z hz ↦ ?_⟩
  rw [Polynomial.rootMultiplicity_eq_zero]
  intro hr
  have heval : Q_corr.eval z = 0 := hr
  have hnorm : ‖z‖ = 2 := by
    have hv := congrArg (fun w : ViroHyperfield ↦ (w.val : ℝ)) hz
    simpa [val_complexViroHom] using hv
  have hsq : z.re ^ 2 + z.im ^ 2 = 4 := by
    have hnsq := Complex.normSq_apply z
    rw [Complex.normSq_eq_norm_sq, hnorm] at hnsq
    linarith
  have hev_eq : z * (z * z) + 4 * z + 5 = 0 := by
    have h : z ^ 3 + 4 * z + 5 = 0 := by simpa [Q_corr] using heval
    rwa [pow_three] at h
  have hre : z.re ^ 3 - 3 * z.re * z.im ^ 2 + 4 * z.re + 5 = 0 := by
    have h := congrArg Complex.re hev_eq
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.zero_re] at h
    linarith
  have him : 3 * z.re ^ 2 * z.im - z.im ^ 3 + 4 * z.im = 0 := by
    have h := congrArg Complex.im hev_eq
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.zero_im] at h
    linarith
  have him_fac : z.im * (4 * z.re ^ 2) = 0 := by
    calc z.im * (4 * z.re ^ 2)
        = (3 * z.re ^ 2 * z.im - z.im ^ 3 + 4 * z.im) +
            z.im * (z.re ^ 2 + z.im ^ 2 - 4) := by ring
      _ = 0 + z.im * 0 := by rw [him, show z.re ^ 2 + z.im ^ 2 - 4 = 0 by linarith]
      _ = 0 := by ring
  rcases mul_eq_zero.mp him_fac with him0 | hre0
  · rw [him0] at hsq hre
    nlinarith [sq_nonneg (z.re + 2), sq_nonneg (z.re - 2)]
  · have hre_z : z.re = 0 := by nlinarith [sq_nonneg z.re]
    rw [hre_z] at hre
    norm_num at hre

/-- For `q(T) = T^3 + 2T - 3`, the pushforward under `z ↦ |z|` into `𝕍` has constant term `3`,
so it does not equal `T^3 + 4T + 5`. -/
theorem example_1_2_9_part2_erratum_counterexample :
    let Q_paper : Polynomial ℂ := Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X - Polynomial.C 3
    have hQ : Q_paper ≠ 0 := by
      intro h; have hc := congrArg (fun P : Polynomial ℂ ↦ P.coeff 3) h; norm_num [Q_paper] at hc
    ∃ p_bar : HyperPoly ViroHyperfield,
      p_bar.deg = 3 ∧ p_bar.coeff 3 = 1 ∧ p_bar.coeff 2 = 0 ∧
      p_bar.coeff 1 = ⟨4⟩ ∧ p_bar.coeff 0 = ⟨5⟩ ∧
      ¬ IsCorrespondingPoly complexViroHom p_bar (ofPoly Q_paper hQ) := by
  intro Q_paper hQ
  let c : Fin 4 → ViroHyperfield := ![⟨5⟩, ⟨4⟩, 0, 1]
  have hc : c (Fin.last 3) ≠ 0 := one_ne_zero
  let p_bar := ofFn 3 c hc
  have hc0 : p_bar.coeff 0 = ⟨5⟩ := by dsimp [p_bar]; rw [coeff_ofFn_of_le 3 c hc (by omega)]; rfl
  have hc1 : p_bar.coeff 1 = ⟨4⟩ := by dsimp [p_bar]; rw [coeff_ofFn_of_le 3 c hc (by omega)]; rfl
  have hc2 : p_bar.coeff 2 = 0 := by dsimp [p_bar]; rw [coeff_ofFn_of_le 3 c hc (by omega)]; rfl
  have hc3 : p_bar.coeff 3 = 1 := by dsimp [p_bar]; rw [coeff_ofFn_of_le 3 c hc (by omega)]; rfl
  refine ⟨p_bar, rfl, hc3, hc2, hc1, hc0, fun hcorr ↦ ?_⟩
  have h0 := congrArg (fun r : HyperPoly ViroHyperfield ↦ r.coeff 0) hcorr
  rw [coeff_mapPoly, coeff_ofPoly, hc0] at h0
  have hv := congrArg (fun w : ViroHyperfield ↦ (w.val : ℝ)) h0
  have hq0 : Q_paper.coeff 0 = -3 := by simp [Q_paper]
  simp only [val_complexViroHom, hq0, coe_nnNorm] at hv
  norm_num at hv

/-- For a monic polynomial `p(T) = T^n + c_{n-1}T^{n-1} + ⋯ + c_0` over a Krasner hyperfield `F`
satisfying `∀ x : F, x + x = {x}`, `mult_a(p) = n` if and only if `c_{n-k} = (-a)^k` for all
`1 ≤ k ≤ n`. -/
theorem eq_of_mult_eq_deg_of_hadd_self_singleton {F : Type*} [KrasnerHyperfield F]
    (hself : ∀ x : F, HyperAdd.hadd x x = {x}) (p : HyperPoly F) (hmonic : p.coeff p.deg = 1)
    (a : F) :
    mult a p = p.deg ↔ ∀ k : ℕ, 1 ≤ k → k ≤ p.deg → p.coeff (p.deg - k) = (-a) ^ k := by
  induction hn : p.deg generalizing p with
  | zero =>
    simp only [mult, hn, multAux, nonpos_iff_eq_zero, true_iff]
    intro k hk1 hk0; omega
  | succ n ih =>
    constructor
    · intro hmult
      have hroot : (0 : F) ∈ p.eval a := (one_le_mult_iff a p).mp (by omega)
      obtain ⟨q, hq, hmq⟩ := exists_hmul_mult_eq hroot
      rcases (mem_hmul_X_sub_C_iff a p q).mp hq with ⟨hdegq, h0, hmid, htop⟩
      have hqdeg : q.deg = n := by omega
      have hqmonic : q.coeff q.deg = 1 := by rw [← htop, hqdeg, ← hn, hmonic]
      have hqmult : mult a q = n := by omega
      have hqcoeff := (ih q hqmonic hqdeg).mp hqmult
      intro k hk1 hk
      rcases eq_or_lt_of_le hk with rfl | hklt
      · rw [Nat.sub_self, h0]
        have hqn : q.coeff 0 = (-a) ^ n := by
          rcases Nat.eq_zero_or_pos n with rfl | hnpos
          · rw [pow_zero, ← hqdeg]; exact hqmonic
          · have h := hqcoeff n hnpos le_rfl
            rwa [Nat.sub_self] at h
        rw [hqn, pow_succ']
      · have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp hklt
        have hidx : n + 1 - k = (n - k) + 1 := by omega
        rw [hidx]
        have hm := hmid (n - k + 1) (by omega) (by omega)
        have hsub : n - k + 1 - 1 = n - k := by omega
        rw [hsub] at hm
        rcases eq_or_lt_of_le hk1 with rfl | hk1'
        · have hn1 : n - 1 + 1 = n := by omega
          rw [hn1] at hm ⊢
          have hqn : q.coeff n = 1 := by rw [← hqdeg]; exact hqmonic
          have hqn1 : q.coeff (n - 1) = (-a) ^ 1 := hqcoeff 1 le_rfl hk_le_n
          rw [hqn, mul_one, hqn1, pow_one, hself (-a), Set.mem_singleton_iff] at hm
          simpa only [pow_one] using hm
        · have h1 : q.coeff (n - k + 1) = (-a) ^ (k - 1) := by
            have h := hqcoeff (k - 1) (by omega) (by omega)
            have hidx2 : n - (k - 1) = n - k + 1 := by omega
            rwa [hidx2] at h
          have h2 : q.coeff (n - k) = (-a) ^ k := hqcoeff k hk1 hk_le_n
          rw [h1, h2, ← pow_succ', Nat.sub_add_cancel hk1, hself ((-a) ^ k),
            Set.mem_singleton_iff] at hm
          exact hm
    · intro hcoeff
      let d : Fin (n + 1) → F := fun j ↦ (-a) ^ (n - j.1)
      have hd : d (Fin.last n) ≠ 0 := by
        dsimp [d]; rw [Nat.sub_self, pow_zero]; exact one_ne_zero
      let q := ofFn n d hd
      have hqmonic : q.coeff q.deg = 1 := by
        change (ofFn n d hd).coeff n = 1
        rw [coeff_ofFn_of_le n d hd le_rfl]
        dsimp [d]; rw [Nat.sub_self, pow_zero]
      have hqcoeff : ∀ k : ℕ, 1 ≤ k → k ≤ n → q.coeff (n - k) = (-a) ^ k := by
        intro k _ hk
        dsimp [q]; rw [coeff_ofFn_of_le n d hd (Nat.sub_le n k)]
        dsimp [d]; congr 1; omega
      have hqmult : mult a q = n := (ih q hqmonic rfl).mpr hqcoeff
      have hpmem : p ∈ (X_sub_C a).hmul q := by
        rw [mem_hmul_X_sub_C_iff]
        refine ⟨by simp [q, hn], ?_, ?_, ?_⟩
        · dsimp [q]; rw [coeff_ofFn_of_le n d hd (Nat.zero_le n)]
          simp only [d, Nat.sub_zero, ← pow_succ']
          have h0 := hcoeff (n + 1) (by omega) le_rfl
          rwa [Nat.sub_self] at h0
        · intro i hi1 hi2
          rw [deg_ofFn] at hi2
          dsimp [q]; rw [coeff_ofFn_of_le n d hd hi2, coeff_ofFn_of_le n d hd (by omega)]
          dsimp [d]
          have hpow : -a * (-a) ^ (n - i) = (-a) ^ (n - (i - 1)) := by
            have hexp : n - (i - 1) = (n - i) + 1 := by omega
            rw [hexp, pow_succ']
          rw [hpow, hself ((-a) ^ (n - (i - 1))), Set.mem_singleton_iff]
          have hc := hcoeff (n + 1 - i) (by omega) (by omega)
          have hidx : n + 1 - (n + 1 - i) = i := by omega
          have hidx2 : n + 1 - i = n - (i - 1) := by omega
          rw [hidx, hidx2] at hc
          exact hc
        · have hlead : p.coeff (n + 1) = 1 := by rw [← hn]; exact hmonic
          change p.coeff (n + 1) = (ofFn n d hd).coeff n
          rw [hlead, coeff_ofFn_of_le n d hd le_rfl]
          dsimp [d]; rw [Nat.sub_self, pow_zero]
      have hge : n + 1 ≤ mult a p := by
        have h := succ_mult_le_of_hmul hpmem; omega
      have hle : mult a p ≤ n + 1 := hn ▸ mult_le_deg a p
      omega

end HyperPoly
end Papers.arxiv_2010_09492
