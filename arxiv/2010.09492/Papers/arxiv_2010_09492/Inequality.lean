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

public import Papers.arxiv_2010_09492.CorrespondingPoly
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The Multiplicity Inequality and Root Behavior at Zero

This module formalizes Section 2.1 of Ziqi Liu's preprint *Examples on the sharpness of an
inequality about multiplicities over hyperfields* (`arXiv:2010.09492v1`):

1. **Root and multiplicity pushforward**: pushforward of polynomial evaluation and linear factors
   along `HyperfieldHom` (`image_eval_subset_eval_mapPoly`, `zero_mem_eval_mapPoly`
   [Proposition 2.1.1], `mapPoly_X_sub_C`, `mapPoly_mem_hmul`, `mult_le_mult_mapPoly`), the main
   multiplicity inequality `mult_b(p̄) ≥ ∑_{a ∈ f⁻¹(b)} mult_a(P)` and its splitting equality
   criterion (`sum_rootMultiplicity_le_mult_mapPoly`,
   `sum_rootMultiplicity_eq_mult_mapPoly_of_splits` [Theorem 2.1.2]).
2. **Constant term under maximal multiplicity**: `p.coeff 0 = (-a) ^ p.deg` when `p` is monic and
   `mult a p = p.deg` (`coeff_zero_of_mult_eq_deg` [Proposition 2.1.3], together with a
   counterexample to the subscript typo `c_n = (-a)^n` in the printed statement).
3. **Behavior of the root `0` and invariance under homomorphisms**: characterization of `0` as a
   root (`zero_mem_eval_zero_iff` [Proposition 2.1.4]), division by `T` preserving nonzero roots
   and their multiplicities (`divX`, `zero_mem_eval_divX_iff`, `mult_divX_eq_of_ne_zero`
   [Proposition 2.1.5]), multiplicity of `0` from the lowest non-vanishing coefficient
   (`mult_zero_eq_of_trailing_coeff` [Proposition 2.1.6]), and invariance `mult 0 (p.mapPoly f) =
   mult 0 p` under every hyperfield homomorphism (`mult_zero_mapPoly` [Remark 2.1.7 &
   Corollary 2.1.8]).

## Main declarations

- `Papers.arxiv_2010_09492.HyperPoly.zero_mem_eval_mapPoly`: root pushforward under a hyperfield
  homomorphism (Proposition 2.1.1).
- `Papers.arxiv_2010_09492.HyperPoly.sum_rootMultiplicity_le_mult_mapPoly`,
  `Papers.arxiv_2010_09492.HyperPoly.sum_rootMultiplicity_eq_mult_mapPoly_of_splits`: the
  multiplicity inequality and its equality criterion for splitting polynomials (Theorem 2.1.2).
- `Papers.arxiv_2010_09492.HyperPoly.coeff_zero_of_mult_eq_deg`: constant-term formula
  `c_0 = (-a)^n` at maximal multiplicity (Proposition 2.1.3).
- `Papers.arxiv_2010_09492.HyperPoly.zero_mem_eval_zero_iff`,
  `Papers.arxiv_2010_09492.HyperPoly.zero_mem_eval_divX_iff`,
  `Papers.arxiv_2010_09492.HyperPoly.mult_divX_eq_of_ne_zero`,
  `Papers.arxiv_2010_09492.HyperPoly.mult_zero_eq_of_trailing_coeff`,
  `Papers.arxiv_2010_09492.HyperPoly.mult_zero_mapPoly`: root `0` characterization, shift by `T`,
  and invariance of `mult 0` under hyperfield homomorphisms (Propositions 2.1.4–2.1.6 &
  Corollary 2.1.8).

## Source correspondence

- `main.tex` (`arXiv:2010.09492v1`):
  - Section 2.1: `HyperPoly.zero_mem_eval_mapPoly` (Proposition 2.1.1),
    `HyperPoly.sum_rootMultiplicity_le_mult_mapPoly` and
    `HyperPoly.sum_rootMultiplicity_eq_mult_mapPoly_of_splits` (Theorem 2.1.2),
    `HyperPoly.coeff_zero_of_mult_eq_deg` (Proposition 2.1.3),
    `HyperPoly.zero_mem_eval_zero_iff` (Proposition 2.1.4),
    `HyperPoly.zero_mem_eval_divX_iff` and `HyperPoly.mult_divX_eq_of_ne_zero` (Proposition 2.1.5),
    `HyperPoly.mult_zero_eq_of_trailing_coeff` (Proposition 2.1.6),
    `HyperfieldHom.map_eq_zero_iff` (Remark 2.1.7, proved in `Defs.lean`),
    `HyperPoly.mult_zero_mapPoly` (Corollary 2.1.8).

## Formalization notes

- Proposition 2.1.3 (`main.tex`, line 311) prints `c_n = (-a)^n`
  for `p(T) = T^n + c_{n-1}T^{n-1} + ⋯ + c_0`, whereas `c_n = 1` by monicity and lines 315–323 of
  the proof derive `c_0 = (-a)^n` (with a minor exponent slip `d_0 = (-a)^n` instead of
  `(-a)^{n-1}` at line 323). Formalized as `HyperPoly.coeff_zero_of_mult_eq_deg`, with
  `HyperPoly.prop_2_1_3_erratum_counterexample` refuting `p.coeff p.deg = (-a) ^ p.deg` on
  `p(T) = T - 2` over `ℝ`.
-/

public section

namespace Papers.arxiv_2010_09492
namespace HyperPoly

/-! ### 1. Pushforward of Roots and the Multiplicity Inequality (Prop 2.1.1 & Theorem 2.1.2) -/

/-- Mapping the linear factor `T - a` along a hyperfield homomorphism gives `T - f(a)`. -/
@[simp] theorem mapPoly_X_sub_C {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]
    (f : HyperfieldHom F₁ F₂) (a : F₁) :
    (X_sub_C a).mapPoly f = X_sub_C (f a) := by
  ext i
  · simp
  · rcases i with _ | _ | i
    · simp
    · simp
    · rw [coeff_mapPoly, coeff_X_sub_C_of_gt a (by omega),
        coeff_X_sub_C_of_gt (f a) (by omega), f.map_zero]

/-- Inclusion compatibility of `mapPoly` with polynomial hypermultiplication `hmul`. -/
theorem mapPoly_mem_hmul {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]
    (f : HyperfieldHom F₁ F₂) {p q r : HyperPoly F₁} (h : r ∈ p.hmul q) :
    r.mapPoly f ∈ (p.mapPoly f).hmul (q.mapPoly f) := by
  rcases mem_hmul_iff.mp h with ⟨hdeg, hcoeff⟩
  rw [mem_hmul_iff]
  refine ⟨by simp [hdeg], fun i ↦ ?_⟩
  rw [coeff_mapPoly]
  have himg := f.image_haddList_subset
    ((List.range (i + 1)).map (fun k ↦ p.coeff k * q.coeff (i - k)))
    ⟨r.coeff i, hcoeff i, rfl⟩
  rw [List.map_map] at himg
  convert himg using 2
  apply List.map_congr_left
  intro k _
  simp

/-- Inclusion compatibility of `mapPoly` with polynomial evaluation. -/
theorem image_eval_subset_eval_mapPoly {F₁ F₂ : Type*} [KrasnerHyperfield F₁]
    [KrasnerHyperfield F₂] (f : HyperfieldHom F₁ F₂) (p : HyperPoly F₁) (α : F₁) :
    f '' p.eval α ⊆ (p.mapPoly f).eval (f α) := by
  rw [eval_def, eval_def, deg_mapPoly]
  rintro _ ⟨x, hx, rfl⟩
  have himg := f.image_haddList_subset
    ((List.range (p.deg + 1)).reverse.map (fun i ↦ p.coeff i * α ^ i)) ⟨x, hx, rfl⟩
  rw [List.map_map] at himg
  convert himg using 2
  apply List.map_congr_left
  intro i _
  simp

/-- If `α` is a root of `p` over `F₁`, then `f α` is a root of `p.mapPoly f` over `F₂`. -/
theorem zero_mem_eval_mapPoly {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]
    (f : HyperfieldHom F₁ F₂) {p : HyperPoly F₁} {α : F₁} (hα : (0 : F₁) ∈ p.eval α) :
    (0 : F₂) ∈ (p.mapPoly f).eval (f α) :=
  image_eval_subset_eval_mapPoly f p α ⟨0, hα, f.map_zero⟩

/-- Root multiplicity does not decrease under polynomial pushforward along a hyperfield
homomorphism. -/
theorem mult_le_mult_mapPoly {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]
    (f : HyperfieldHom F₁ F₂) (p : HyperPoly F₁) (a : F₁) :
    mult a p ≤ mult (f a) (p.mapPoly f) := by
  induction hn : p.deg generalizing p with
  | zero =>
    have h0 := mult_le_deg a p
    omega
  | succ n ih =>
    by_cases ha : (0 : F₁) ∈ p.eval a
    · obtain ⟨q, hq, hmq⟩ := exists_hmul_mult_eq ha
      have hqdeg : q.deg = n := by
        have hd := ((mem_hmul_X_sub_C_iff a p q).mp hq).1
        omega
      have hmap : p.mapPoly f ∈ (X_sub_C (f a)).hmul (q.mapPoly f) := by
        simpa [mapPoly_X_sub_C] using mapPoly_mem_hmul f hq
      have hle := succ_mult_le_of_hmul hmap
      have hih := ih q hqdeg
      omega
    · rw [mult_eq_zero_of_not_mem_eval ha]
      exact Nat.zero_le _

/-- Equivalence between the filtered root-multiset count, finite root sum, and `finsum` over the
fiber `f ⁻¹' {b}` for a nonzero classical polynomial `P : Polynomial L`. -/
theorem finsum_rootMultiplicity_preimage_eq_card_filter {L F : Type*} [Field L]
    [KrasnerHyperfield F] (f : HyperfieldHom (DiscreteHyper L) F) (P : Polynomial L)
    (b : F) [DecidablePred (fun a : L ↦ f ⟨a⟩ = b)] :
    (∑ᶠ a ∈ {a : L | f ⟨a⟩ = b}, P.rootMultiplicity a) =
      (P.roots.filter (fun a ↦ f ⟨a⟩ = b)).card := by
  classical
  by_cases hP : P = 0
  · subst hP
    simp
  · let S : Finset L := P.roots.toFinset.filter (fun a ↦ f ⟨a⟩ = b)
    have hsupp : (Function.support (fun a : L ↦
        ∑ᶠ (_ : a ∈ {x : L | f ⟨x⟩ = b}), P.rootMultiplicity a) : Set L) ⊆ ↑S := by
      intro a ha
      rw [Function.mem_support] at ha
      by_cases hab : f ⟨a⟩ = b
      · have hrm : P.rootMultiplicity a ≠ 0 := by simpa [hab] using ha
        have hisRoot : P.IsRoot a := by
          by_contra hnot
          exact hrm (Polynomial.rootMultiplicity_eq_zero hnot)
        have hroot : a ∈ P.roots := (Polynomial.mem_roots hP).mpr hisRoot
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hroot, hab⟩)
      · simp [hab] at ha
    rw [finsum_eq_sum_of_support_subset _ hsupp]
    have hsum1 : (∑ a ∈ S, ∑ᶠ (_ : a ∈ {x : L | f ⟨x⟩ = b}), P.rootMultiplicity a) =
        ∑ a ∈ S, P.rootMultiplicity a := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hab : f ⟨a⟩ = b := (Finset.mem_filter.mp ha).2
      simp [hab]
    rw [hsum1]
    have hcard : (P.roots.filter (fun a ↦ f ⟨a⟩ = b)).card =
        ∑ a ∈ (P.roots.filter (fun a ↦ f ⟨a⟩ = b)).toFinset,
          (P.roots.filter (fun a ↦ f ⟨a⟩ = b)).count a :=
      (Multiset.toFinset_sum_count_eq _).symm
    rw [hcard]
    have htoFin : (P.roots.filter (fun a ↦ f ⟨a⟩ = b)).toFinset = S := by
      ext a
      simp [S]
    rw [htoFin]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hab : f ⟨a⟩ = b := (Finset.mem_filter.mp ha).2
    have hcnt : (P.roots.filter (fun x ↦ f ⟨x⟩ = b)).count a = P.roots.count a :=
      Multiset.count_filter_of_pos hab
    rw [hcnt, Polynomial.count_roots]

/-- Filtered root-multiset form of the multiplicity inequality: for any field `L`, Krasner
hyperfield `F`, homomorphism `f : DiscreteHyper L → F`, and nonzero `P : Polynomial L`, the
number of roots of `P` (counted with multiplicity) mapping to `b` under `f` is at most
`mult b ((ofPoly P hP).mapPoly f)`. -/
theorem card_roots_filter_le_mult_mapPoly {L F : Type*} [Field L] [KrasnerHyperfield F]
    (f : HyperfieldHom (DiscreteHyper L) F) (P : Polynomial L) (hP : P ≠ 0) (b : F)
    [DecidablePred (fun a : L ↦ f ⟨a⟩ = b)] :
    (P.roots.filter (fun a ↦ f ⟨a⟩ = b)).card ≤ mult b ((ofPoly P hP).mapPoly f) := by
  classical
  induction hn : P.natDegree generalizing P with
  | zero =>
    have hroots : P.roots = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro a ha
      rcases Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hP).mp ha) with ⟨Q, hPQ⟩
      have hQ : Q ≠ 0 := fun h0 ↦ hP (by rw [hPQ, h0, mul_zero])
      have hd := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ
      rw [← hPQ, hn, Polynomial.natDegree_X_sub_C] at hd
      omega
    simp [hroots]
  | succ n ih =>
    by_cases hex : ∃ a : L, a ∈ P.roots.filter (fun x ↦ f ⟨x⟩ = b)
    · obtain ⟨a, ha_mem⟩ := hex
      rw [Multiset.mem_filter] at ha_mem
      rcases ha_mem with ⟨ha_root, hab⟩
      have hdvd : Polynomial.X - Polynomial.C a ∣ P :=
        Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hP).mp ha_root)
      rcases hdvd with ⟨Q, hPQ⟩
      have hQ : Q ≠ 0 := by
        intro hQ0; rw [hQ0, mul_zero] at hPQ; exact hP hPQ
      have hdegQ : Q.natDegree = n := by
        have hdeg := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ
        rw [← hPQ, hn, Polynomial.natDegree_X_sub_C] at hdeg
        omega
      have hroots_eq : P.roots = {a} + Q.roots := by
        have hmul_ne : (Polynomial.X - Polynomial.C a) * Q ≠ 0 := hPQ ▸ hP
        rw [hPQ, Polynomial.roots_mul hmul_ne, Polynomial.roots_X_sub_C]
      have hcard : (P.roots.filter (fun x ↦ f ⟨x⟩ = b)).card =
          1 + (Q.roots.filter (fun x ↦ f ⟨x⟩ = b)).card := by
        rw [hroots_eq, Multiset.filter_add, Multiset.card_add, Multiset.filter_singleton,
          ite_eq_left_iff.mpr (fun h ↦ absurd hab h), Multiset.card_singleton]
      have hhmul_disc : ofPoly P hP ∈
          (X_sub_C (⟨a⟩ : DiscreteHyper L)).hmul (ofPoly Q hQ) := by
        rw [mem_hmul_discrete_iff, toPoly_ofPoly, toPoly_X_sub_C, toPoly_ofPoly]
        exact hPQ
      have hhmul_F : (ofPoly P hP).mapPoly f ∈
          (X_sub_C b).hmul ((ofPoly Q hQ).mapPoly f) := by
        have hm := mapPoly_mem_hmul f hhmul_disc
        rwa [mapPoly_X_sub_C, hab] at hm
      have hsucc := succ_mult_le_of_hmul hhmul_F
      have hih := ih Q hQ hdegQ
      omega
    · have hemp : P.roots.filter (fun x ↦ f ⟨x⟩ = b) = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro a ha
        exact hex ⟨a, ha⟩
      rw [hemp, Multiset.card_zero]
      exact Nat.zero_le _

/-- Multiplicity inequality for corresponding polynomials over a hyperfield: for any field `L`,
Krasner hyperfield `F`, homomorphism `f : DiscreteHyper L → F`, `p_bar : HyperPoly F`, and
corresponding polynomial `P : Polynomial L` (`P ≠ 0`),
`∑_{a ∈ f⁻¹(b)} mult_a(P) ≤ mult_b(p_bar)` for all `b : F`. -/
theorem sum_rootMultiplicity_le_mult_mapPoly {L F : Type*} [Field L] [KrasnerHyperfield F]
    (f : HyperfieldHom (DiscreteHyper L) F) {p_bar : HyperPoly F} {P : Polynomial L}
    (hP : P ≠ 0) (hcorr : IsCorrespondingPoly f p_bar (ofPoly P hP)) (b : F) :
    (∑ᶠ a ∈ {a : L | f ⟨a⟩ = b}, P.rootMultiplicity a) ≤ mult b p_bar := by
  classical
  rw [isCorrespondingPoly_iff] at hcorr
  rw [finsum_rootMultiplicity_preimage_eq_card_filter, ← hcorr]
  exact card_roots_filter_le_mult_mapPoly f P hP b

/-- Equivalence between uniform `Finset` sum bounds `∑_{b ∈ S} mult_b(p) ≤ deg(p)` and finite
support together with `∑ᶠ b, mult_b(p) ≤ deg(p)`. -/
theorem forall_finset_sum_mult_le_iff {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) :
    (∀ S : Finset F, ∑ b ∈ S, mult b p ≤ p.deg) ↔
      Function.HasFiniteSupport (fun b : F ↦ mult b p) ∧ (∑ᶠ b : F, mult b p) ≤ p.deg := by
  classical
  constructor
  · intro hS
    have hfin : (Function.support (fun b : F ↦ mult b p)).Finite := by
      by_contra hinf
      obtain ⟨S, hS_sub, hS_card⟩ := Set.Infinite.exists_subset_card_eq hinf (p.deg + 1)
      have hge : ∑ b ∈ S, 1 ≤ ∑ b ∈ S, mult b p := by
        refine Finset.sum_le_sum fun b hb ↦ ?_
        have hne : mult b p ≠ 0 := hS_sub hb
        omega
      rw [Finset.sum_const, smul_eq_mul, mul_one, hS_card] at hge
      have hle := hS S
      omega
    refine ⟨hfin, ?_⟩
    rw [finsum_eq_sum _ hfin]
    exact hS hfin.toFinset
  · rintro ⟨hfin, hle⟩ S
    rw [finsum_eq_sum _ hfin] at hle
    have hsub : ∑ b ∈ S, mult b p ≤ ∑ b ∈ S ∪ hfin.toFinset, mult b p :=
      Finset.sum_le_sum_of_subset Finset.subset_union_left
    have heq : ∑ b ∈ hfin.toFinset, mult b p = ∑ b ∈ S ∪ hfin.toFinset, mult b p := by
      refine Finset.sum_subset Finset.subset_union_right fun b _ hbnot ↦ ?_
      by_contra hne
      exact hbnot (hfin.mem_toFinset.mpr hne)
    omega

/-- Equality case of the multiplicity inequality: if `P : Polynomial L` (`P ≠ 0`) splits into
linear factors over `L` and `∑_{b ∈ S} mult_b(p_bar) ≤ deg(p_bar)` for every finite subset
`S ⊆ F`, then `∑_{a ∈ f⁻¹(b)} mult_a(P) = mult_b(p_bar)` for all `b : F`. -/
theorem sum_rootMultiplicity_eq_mult_mapPoly_of_splits {L F : Type*} [Field L]
    [KrasnerHyperfield F] (f : HyperfieldHom (DiscreteHyper L) F) {p_bar : HyperPoly F}
    {P : Polynomial L} (hP : P ≠ 0) (hcorr : IsCorrespondingPoly f p_bar (ofPoly P hP))
    (hsum : ∀ S : Finset F, ∑ b ∈ S, mult b p_bar ≤ p_bar.deg)
    (hsplits : P.Splits) (b : F) :
    (∑ᶠ a ∈ {a : L | f ⟨a⟩ = b}, P.rootMultiplicity a) = mult b p_bar := by
  classical
  rw [isCorrespondingPoly_iff] at hcorr
  rw [finsum_rootMultiplicity_preimage_eq_card_filter]
  let B : Finset F := insert b (P.roots.toFinset.image (fun a ↦ f ⟨a⟩))
  have hbB : b ∈ B := Finset.mem_insert_self _ _
  have hle_each : ∀ c ∈ B, (P.roots.filter (fun a ↦ f ⟨a⟩ = c)).card ≤ mult c p_bar := by
    intro c _
    rw [← hcorr]
    exact card_roots_filter_le_mult_mapPoly f P hP c
  have hpart : ∑ c ∈ B, (P.roots.filter (fun a ↦ f ⟨a⟩ = c)).card = P.roots.card := by
    have hcard_all : P.roots.card = ∑ a ∈ P.roots.toFinset, P.roots.count a :=
      (Multiset.toFinset_sum_count_eq P.roots).symm
    rw [hcard_all]
    have hterm : ∀ c ∈ B, (P.roots.filter (fun a ↦ f ⟨a⟩ = c)).card =
        ∑ a ∈ P.roots.toFinset with f ⟨a⟩ = c, P.roots.count a := by
      intro c _
      rw [← Multiset.toFinset_sum_count_eq (P.roots.filter (fun a ↦ f ⟨a⟩ = c))]
      have htf : (P.roots.filter (fun a ↦ f ⟨a⟩ = c)).toFinset =
          P.roots.toFinset.filter (fun a ↦ f ⟨a⟩ = c) := by
        ext a; simp
      rw [htf]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      exact Multiset.count_filter_of_pos (Finset.mem_filter.mp ha).2
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_biUnion]
    · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext a
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun ⟨_, _, ha, _⟩ ↦ ha, fun ha ↦ ⟨f ⟨a⟩, ?_, ha, rfl⟩⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha₁ ha₂
      exact hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)
  have hdeg_eq : P.roots.card = p_bar.deg := by
    rw [← hsplits.natDegree_eq_card_roots, ← hcorr, deg_mapPoly, deg_ofPoly]
  have hsum_ge : p_bar.deg ≤ ∑ c ∈ B, (P.roots.filter (fun a ↦ f ⟨a⟩ = c)).card := by
    omega
  have hsum_le : ∑ c ∈ B, mult c p_bar ≤ p_bar.deg := hsum B
  have hsum_eq : ∑ c ∈ B, (P.roots.filter (fun a ↦ f ⟨a⟩ = c)).card =
      ∑ c ∈ B, mult c p_bar := le_antisymm (Finset.sum_le_sum hle_each) (by omega)
  exact (Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq b hbB

/-! ### 2. Constant Term at Maximal Multiplicity (Proposition 2.1.3) -/

/-- General constant-term identity at maximal multiplicity: if `mult a p = p.deg`, then
`p.coeff 0 = p.coeff p.deg * (-a) ^ p.deg`. -/
theorem coeff_zero_of_mult_eq_deg_general {F : Type*} [KrasnerHyperfield F] {p : HyperPoly F}
    {a : F} (hmult : mult a p = p.deg) :
    p.coeff 0 = p.coeff p.deg * (-a) ^ p.deg := by
  induction hn : p.deg generalizing p with
  | zero =>
    simp
  | succ n ih =>
    have hroot : (0 : F) ∈ p.eval a := (one_le_mult_iff a p).mp (by omega)
    obtain ⟨q, hq, hmq⟩ := exists_hmul_mult_eq hroot
    rcases (mem_hmul_X_sub_C_iff a p q).mp hq with ⟨hpdeg, hc0, _, htop⟩
    have hqdeg : q.deg = n := by omega
    have hqmult : mult a q = q.deg := by omega
    have hih := ih hqmult hqdeg
    rw [hqdeg] at htop
    rw [hc0, hih, ← htop, pow_succ, mul_left_comm, mul_comm (-a)]

/-- For a monic polynomial `p(T) = T^n + c_{n-1}T^{n-1} + ⋯ + c_0` over a Krasner hyperfield `F`,
if `mult a p = p.deg`, then `p.coeff 0 = (-a) ^ p.deg`. -/
theorem coeff_zero_of_mult_eq_deg {F : Type*} [KrasnerHyperfield F] {p : HyperPoly F}
    (hmonic : p.coeff p.deg = 1) {a : F} (hmult : mult a p = p.deg) :
    p.coeff 0 = (-a) ^ p.deg := by
  rw [coeff_zero_of_mult_eq_deg_general hmult, hmonic, one_mul]

/-- For `p(T) = T - 2` over `ℝ`, `p.deg = 1`, `p.coeff 1 = 1`, `mult 2 p = 1`, and
`p.coeff p.deg ≠ (-2)^1`, whereas `p.coeff 0 = (-2)^1`. -/
theorem prop_2_1_3_erratum_counterexample :
    let p : HyperPoly (DiscreteHyper ℝ) := X_sub_C ⟨2⟩
    p.deg = 1 ∧ p.coeff p.deg = 1 ∧ mult (⟨2⟩ : DiscreteHyper ℝ) p = p.deg ∧
      p.coeff 0 = (-⟨2⟩) ^ p.deg ∧ p.coeff p.deg ≠ (-⟨2⟩) ^ p.deg := by
  intro p
  have hdeg : p.deg = 1 := rfl
  have hlead : p.coeff p.deg = 1 := by simp [p]
  have hroot : (0 : DiscreteHyper ℝ) ∈ p.eval ⟨2⟩ := by
    rw [eval_def]
    have hr : (List.range 2).reverse = [1, 0] := rfl
    change (0 : DiscreteHyper ℝ) ∈
      haddList ((List.range 2).reverse.map (fun i ↦ p.coeff i * (⟨2⟩ : DiscreteHyper ℝ) ^ i))
    rw [hr]
    simp [p, haddList_cons_cons, haddList_singleton, haddLeft_singleton, DiscreteHyper.hadd_def]
  have hmult : mult (⟨2⟩ : DiscreteHyper ℝ) p = 1 :=
    le_antisymm (mult_le_deg _ p) ((one_le_mult_iff _ p).mpr hroot)
  refine ⟨hdeg, hlead, hmult, ?_, ?_⟩
  · simp [p]
  · rw [hlead, hdeg, pow_one]
    intro h
    have hv := congrArg DiscreteHyper.val h
    change (1 : ℝ) = -2 at hv
    norm_num at hv

/-! ### 3. Behavior of Root `0` and Shift by `T` (Props 2.1.4–2.1.6 & Cor 2.1.8) -/

/-- `0` is a root of `p` if and only if the constant term `p.coeff 0` vanishes. -/
theorem zero_mem_eval_zero_iff {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F) :
    (0 : F) ∈ p.eval 0 ↔ p.coeff 0 = 0 := by
  rw [eval_zero, Set.mem_singleton_iff, eq_comm]

/-- Divide a polynomial `p` of degree `p.deg ≥ 1` by `T`, shifting coefficients `q_i = p_{i+1}`. -/
def divX {F : Type*} [Zero F] (p : HyperPoly F) (hdeg : 1 ≤ p.deg) : HyperPoly F where
  deg := p.deg - 1
  coeff i := p.coeff (i + 1)
  coeff_eq_zero_of_gt hi := p.coeff_eq_zero_of_gt (by omega)
  leading_ne_zero := by
    show p.coeff (p.deg - 1 + 1) ≠ 0
    rw [Nat.sub_add_cancel hdeg]
    exact p.leading_ne_zero

/-- Degree of `p.divX hdeg`. -/
@[simp, grind =] theorem deg_divX {F : Type*} [Zero F] (p : HyperPoly F) (hdeg : 1 ≤ p.deg) :
    (p.divX hdeg).deg = p.deg - 1 := by rfl

/-- Coefficients of `p.divX hdeg`. -/
@[simp, grind =] theorem coeff_divX {F : Type*} [Zero F] (p : HyperPoly F) (hdeg : 1 ≤ p.deg)
    (i : ℕ) : (p.divX hdeg).coeff i = p.coeff (i + 1) := by rfl

/-- Multiply a polynomial `q` by `T`, shifting coefficients `(mulX q)_0 = 0` and
`(mulX q)_{i+1} = q_i`. -/
def mulX {F : Type*} [Zero F] (q : HyperPoly F) : HyperPoly F where
  deg := q.deg + 1
  coeff
    | 0 => 0
    | i + 1 => q.coeff i
  coeff_eq_zero_of_gt {i} hi := by
    cases i with
    | zero => omega
    | succ j => exact q.coeff_eq_zero_of_gt (by omega)
  leading_ne_zero := q.leading_ne_zero

/-- Degree of `mulX q`. -/
@[simp, grind =] theorem deg_mulX {F : Type*} [Zero F] (q : HyperPoly F) :
    (mulX q).deg = q.deg + 1 := by rfl

/-- Zero-th coefficient of `mulX q`. -/
@[simp, grind =] theorem coeff_mulX_zero {F : Type*} [Zero F] (q : HyperPoly F) :
    (mulX q).coeff 0 = 0 := by rfl

/-- Successor coefficients of `mulX q`. -/
@[simp, grind =] theorem coeff_mulX_succ {F : Type*} [Zero F] (q : HyperPoly F) (i : ℕ) :
    (mulX q).coeff (i + 1) = q.coeff i := by rfl

/-- Left inverse `divX (mulX q) = q`. -/
@[simp] theorem divX_mulX {F : Type*} [Zero F] (q : HyperPoly F) :
    (mulX q).divX (by simp) = q := by
  ext i <;> simp

/-- Right inverse `mulX (p.divX hdeg) = p` when `p.coeff 0 = 0`. -/
theorem mulX_divX {F : Type*} [Zero F] {p : HyperPoly F} (hdeg : 1 ≤ p.deg) (hc0 : p.coeff 0 = 0) :
    mulX (p.divX hdeg) = p := by
  ext i
  · simp; omega
  · cases i with
    | zero => simp [hc0]
    | succ j => simp

/-- Evaluation of `p` when `p.coeff 0 = 0` equals `(· * a) '' (p.divX hdeg).eval a`. -/
theorem eval_eq_image_mul_divX {F : Type*} [KrasnerHyperfield F] {p : HyperPoly F}
    (hdeg : 1 ≤ p.deg) (hc0 : p.coeff 0 = 0) (a : F) :
    p.eval a = (· * a) '' (p.divX hdeg).eval a := by
  rw [eval_eq_haddList_range, eval_eq_haddList_range, image_mul_right_haddList]
  obtain ⟨m, hm⟩ : ∃ m, p.deg = m + 1 := ⟨p.deg - 1, (Nat.sub_add_cancel hdeg).symm⟩
  rw [hm, List.range_succ_eq_map, List.map_cons, hc0, MulZeroClass.zero_mul, haddList_cons_zero]
  have hdeg_div : (p.divX hdeg).deg = m := by simp [hm]
  rw [hdeg_div, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [pow_succ, mul_assoc]

/-- When `p.coeff 0 = 0` and `1 ≤ p.deg`, a nonzero element `a ≠ 0` is a root of `p` if and only if
it is a root of `p.divX hdeg`. -/
theorem zero_mem_eval_divX_iff {F : Type*} [KrasnerHyperfield F] {p : HyperPoly F}
    (hdeg : 1 ≤ p.deg) (hc0 : p.coeff 0 = 0) {a : F} (ha : a ≠ 0) :
    (0 : F) ∈ p.eval a ↔ (0 : F) ∈ (p.divX hdeg).eval a := by
  rw [eval_eq_image_mul_divX hdeg hc0 a]
  constructor
  · rintro ⟨w, hw, hwa⟩
    rcases mul_eq_zero.mp hwa with rfl | h0
    · exact hw
    · exact absurd h0 ha
  · intro hw
    exact ⟨0, hw, MulZeroClass.zero_mul a⟩

/-- Factorization correspondence between `p ∈ (T - a) ⊞_mul r` and `p.divX ⋯ ∈ (T - a) ⊞_mul q'`
when `p.coeff 0 = 0` and `a ≠ 0`. -/
private theorem mem_hmul_X_sub_C_iff_divX {F : Type*} [KrasnerHyperfield F] {p : HyperPoly F}
    (hdeg : 1 ≤ p.deg) (hc0 : p.coeff 0 = 0) {a : F} (ha : a ≠ 0) (r : HyperPoly F) :
    p ∈ (X_sub_C a).hmul r ↔
      1 ≤ r.deg ∧ r.coeff 0 = 0 ∧
        ∀ hr : 1 ≤ r.deg, p.divX hdeg ∈ (X_sub_C a).hmul (r.divX hr) := by
  have hna : -a ≠ 0 := fun h ↦ ha (by
    have hm : (0 : F) ∈ HyperAdd.hadd a (-a) := Polygroup.zero_mem_hadd_iff.mpr rfl
    rw [h, Polygroup.hadd_zero, Set.mem_singleton_iff] at hm
    exact hm.symm)
  constructor
  · intro hmem
    rcases (mem_hmul_X_sub_C_iff a p r).mp hmem with ⟨hpdeg, hr0_eq, hmid, htop⟩
    have hr0 : r.coeff 0 = 0 := by
      rw [hc0] at hr0_eq
      rcases mul_eq_zero.mp hr0_eq.symm with h | h
      · exact absurd h hna
      · exact h
    have hrdeg : 1 ≤ r.deg := by
      by_contra hlt
      have h0 : r.deg = 0 := by omega
      exact r.leading_ne_zero (h0 ▸ hr0)
    refine ⟨hrdeg, hr0, fun hr ↦ ?_⟩
    rw [mem_hmul_X_sub_C_iff]
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · have h1 := hmid 1 le_rfl hrdeg
      rw [Nat.sub_self, hr0, Polygroup.hadd_zero, Set.mem_singleton_iff] at h1
      simpa using h1
    · intro i hi1 hi2
      have hi_le : i + 1 ≤ r.deg := by simp at hi2; omega
      have h := hmid (i + 1) (by omega) hi_le
      simpa [Nat.sub_add_cancel hi1] using h
    · simp only [deg_divX, coeff_divX]
      have hidx1 : r.deg - 1 + 1 + 1 = r.deg + 1 := by omega
      have hidx2 : r.deg - 1 + 1 = r.deg := by omega
      rw [hidx1, hidx2]
      exact htop
  · rintro ⟨hrdeg, hr0, hdiv⟩
    have hmem := hdiv hrdeg
    rcases (mem_hmul_X_sub_C_iff a (p.divX hdeg) (r.divX hrdeg)).mp hmem with
      ⟨hd, h0, hmid, htop⟩
    rw [mem_hmul_X_sub_C_iff]
    refine ⟨by simp at hd; omega, ?_, ?_, ?_⟩
    · rw [hc0, hr0, MulZeroClass.mul_zero]
    · intro i hi1 hi2
      rcases eq_or_lt_of_le hi1 with rfl | hilt
      · rw [Nat.sub_self, hr0, Polygroup.hadd_zero, Set.mem_singleton_iff]
        simpa using h0
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, (Nat.sub_add_cancel hi1).symm⟩
        have hj1 : 1 ≤ j := by omega
        have hj2 : j ≤ (r.divX hrdeg).deg := by simp; omega
        simpa [Nat.sub_add_cancel hj1] using hmid j hj1 hj2
    · simp only [deg_divX, coeff_divX] at htop
      have hidx1 : r.deg - 1 + 1 + 1 = r.deg + 1 := by omega
      have hidx2 : r.deg - 1 + 1 = r.deg := by omega
      rwa [hidx1, hidx2] at htop

/-- When `p.coeff 0 = 0` and `1 ≤ p.deg`, dividing `p` by `T` preserves the multiplicity of every
nonzero root `a ≠ 0`. -/
theorem mult_divX_eq_of_ne_zero {F : Type*} [KrasnerHyperfield F] {p : HyperPoly F}
    (hdeg : 1 ≤ p.deg) (hc0 : p.coeff 0 = 0) {a : F} (ha : a ≠ 0) :
    mult a p = mult a (p.divX hdeg) := by
  induction hn : p.deg generalizing p with
  | zero => omega
  | succ n ih =>
    by_cases hroot : (0 : F) ∈ p.eval a
    · have hroot_div : (0 : F) ∈ (p.divX hdeg).eval a :=
        (zero_mem_eval_divX_iff hdeg hc0 ha).mp hroot
      rw [mult_eq_one_add_sSup hroot, mult_eq_one_add_sSup hroot_div]
      congr 2
      ext m; simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr_mem, rfl⟩
        have hiff := (mem_hmul_X_sub_C_iff_divX hdeg hc0 ha r).mp hr_mem
        rcases hiff with ⟨hrdeg, hr0, hdiv⟩
        have hr_n : r.deg = n := by
          have hd := ((mem_hmul_X_sub_C_iff a p r).mp hr_mem).1
          omega
        exact ⟨r.divX hrdeg, hdiv hrdeg, (ih hrdeg hr0 hr_n).symm⟩
      · rintro ⟨q', hq'_mem, rfl⟩
        let r := mulX q'
        have hrdeg : 1 ≤ r.deg := by simp [r]
        have hr0 : r.coeff 0 = 0 := by simp [r]
        have hr_div : r.divX hrdeg = q' := divX_mulX q'
        have hr_mem : p ∈ (X_sub_C a).hmul r := by
          rw [mem_hmul_X_sub_C_iff_divX hdeg hc0 ha r]
          exact ⟨hrdeg, hr0, fun hr ↦ by rwa [divX_mulX]⟩
        have hr_n : r.deg = n := by
          have hd := ((mem_hmul_X_sub_C_iff a p r).mp hr_mem).1
          omega
        refine ⟨r, hr_mem, ?_⟩
        rw [ih hrdeg hr0 hr_n, hr_div]
    · have hnot_div : (0 : F) ∉ (p.divX hdeg).eval a :=
        mt (zero_mem_eval_divX_iff hdeg hc0 ha).mpr hroot
      rw [mult_eq_zero_of_not_mem_eval hroot, mult_eq_zero_of_not_mem_eval hnot_div]

/-- Unique quotient characterization for `T - 0`: when `p.coeff 0 = 0` and `1 ≤ p.deg`,
`p ∈ (X_sub_C 0).hmul q` if and only if `q = p.divX hdeg`. -/
theorem mem_hmul_X_sub_C_zero_iff {F : Type*} [KrasnerHyperfield F] {p : HyperPoly F}
    (hdeg : 1 ≤ p.deg) (hc0 : p.coeff 0 = 0) (q : HyperPoly F) :
    p ∈ (X_sub_C (0 : F)).hmul q ↔ q = p.divX hdeg := by
  rw [mem_hmul_X_sub_C_iff]
  constructor
  · rintro ⟨hpdeg, _, hmid, htop⟩
    have hqdeg : q.deg = p.deg - 1 := by omega
    ext i
    · exact hqdeg
    · by_cases hi : i < q.deg
      · have hm := hmid (i + 1) (by omega) (by omega)
        rw [neg_zero, MulZeroClass.zero_mul, Polygroup.zero_hadd,
          Nat.add_sub_cancel, Set.mem_singleton_iff] at hm
        exact hm.symm
      · rcases eq_or_lt_of_le (not_lt.mp hi) with rfl | hgt
        · rw [coeff_divX, ← htop]
        · rw [q.coeff_eq_zero_of_gt hgt, (p.divX hdeg).coeff_eq_zero_of_gt (by simp; omega)]
  · rintro rfl
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [hc0, neg_zero, MulZeroClass.zero_mul]
    · intro i hi1 hi2
      rw [neg_zero, MulZeroClass.zero_mul, Polygroup.zero_hadd, Set.mem_singleton_iff,
        coeff_divX, Nat.sub_add_cancel hi1]
    · simp only [deg_divX, coeff_divX, Nat.sub_add_cancel hdeg]

/-- Step formula for `mult 0 p`: when `p.coeff 0 = 0` and `1 ≤ p.deg`,
`mult 0 p = 1 + mult 0 (p.divX hdeg)`. -/
theorem mult_zero_eq_one_add_mult_divX {F : Type*} [KrasnerHyperfield F] {p : HyperPoly F}
    (hdeg : 1 ≤ p.deg) (hc0 : p.coeff 0 = 0) :
    mult (0 : F) p = 1 + mult (0 : F) (p.divX hdeg) := by
  have hroot : (0 : F) ∈ p.eval 0 := (zero_mem_eval_zero_iff p).mpr hc0
  rw [mult_eq_one_add_sSup hroot]
  congr 1
  have hset : {m : ℕ | ∃ q : HyperPoly F, p ∈ (X_sub_C (0 : F)).hmul q ∧ mult (0 : F) q = m} =
      {mult (0 : F) (p.divX hdeg)} := by
    ext m; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨q, hq, rfl⟩
      rw [(mem_hmul_X_sub_C_zero_iff hdeg hc0 q).mp hq]
    · rintro rfl
      exact ⟨p.divX hdeg, (mem_hmul_X_sub_C_zero_iff hdeg hc0 _).mpr rfl, rfl⟩
  rw [hset, csSup_singleton]

/-- If `p.coeff j = 0` for all `j < k` and `p.coeff k ≠ 0`, then `0` is a root of `p` of
multiplicity `k`. -/
theorem mult_zero_eq_of_trailing_coeff {F : Type*} [KrasnerHyperfield F] (p : HyperPoly F)
    {k : ℕ} (hlow : ∀ j < k, p.coeff j = 0) (hk : p.coeff k ≠ 0) :
    mult (0 : F) p = k := by
  induction k generalizing p with
  | zero =>
    apply mult_eq_zero_of_not_mem_eval
    rwa [zero_mem_eval_zero_iff]
  | succ k ih =>
    have hc0 : p.coeff 0 = 0 := hlow 0 (Nat.zero_lt_succ k)
    have hkle : k + 1 ≤ p.deg := by
      by_contra hgt
      exact hk (p.coeff_eq_zero_of_gt (by omega))
    have hdeg : 1 ≤ p.deg := by omega
    rw [mult_zero_eq_one_add_mult_divX hdeg hc0,
      ih (p.divX hdeg) (fun j hj ↦ hlow (j + 1) (by omega)) hk]
    omega

/-- Every hyperfield homomorphism preserves the multiplicity of the root `0`:
`mult 0 (p.mapPoly f) = mult 0 p`. -/
@[simp] theorem mult_zero_mapPoly {F₁ F₂ : Type*} [KrasnerHyperfield F₁] [KrasnerHyperfield F₂]
    (f : HyperfieldHom F₁ F₂) (p : HyperPoly F₁) :
    mult (0 : F₂) (p.mapPoly f) = mult (0 : F₁) p := by
  classical
  have hex : ∃ i : ℕ, p.coeff i ≠ 0 := ⟨p.deg, p.leading_ne_zero⟩
  let k := Nat.find hex
  have hk_ne : p.coeff k ≠ 0 := Nat.find_spec hex
  have hk_low : ∀ j < k, p.coeff j = 0 := fun j hj ↦ not_not.mp (Nat.find_min hex hj)
  have hfk_ne : (p.mapPoly f).coeff k ≠ 0 := by
    rw [coeff_mapPoly]
    exact mt f.map_eq_zero_iff.mp hk_ne
  have hfk_low : ∀ j < k, (p.mapPoly f).coeff j = 0 := by
    intro j hj
    rw [coeff_mapPoly, hk_low j hj, f.map_zero]
  rw [mult_zero_eq_of_trailing_coeff p hk_low hk_ne,
    mult_zero_eq_of_trailing_coeff (p.mapPoly f) hfk_low hfk_ne]

end HyperPoly
end Papers.arxiv_2010_09492
