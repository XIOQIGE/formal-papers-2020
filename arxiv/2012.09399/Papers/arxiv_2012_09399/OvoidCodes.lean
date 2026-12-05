module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanat Abdukhalikov, Duy Ho, "Extended
   cyclic codes, maximal arcs and ovoids", arXiv:2012.09399, https://arxiv.org/abs/2012.09399.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2012_09399.CyclicStructure
public import Papers.arxiv_2012_09399.EllipticQuadrics
public import Papers.arxiv_2012_09399.ProjectiveCodes

import PaperLib.InformationTheory.Coding.PlotkinGriesmer
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Cyclic `[q^2 + 1, 4, q^2 - q]` Codes and Elliptic-Quadric Ovoids

Formalizes Section 5 (`sec-ovoids`, Theorem 5, plane sections of elliptic quadrics, and `q = 2, 4`
witnesses) of `arXiv:2012.09399v2` (`main.tex`) under standard Lean axioms:

1. `four_le_hammingMinDist_euclideanDual_of_ovoid_params` & `isKCap_of_ovoid_params`: Griesmer
   dual-distance bound `d(C^⊥) ≥ 4` and `(q ^ 2 + 1)`-cap / ovoid property.
2. `irreducible_checkPoly_of_ovoid_params`: irreducibility of monic degree-`4` divisors of
   `X ^ (q ^ 2 + 1) - 1` in characteristic `2`.
3. `plane_inter_ellipticQuadric_card`: every plane in `PG(3, 2^m)` meets an elliptic quadric in
   `1` or `q + 1` points.
4. `cyclic_ovoid_ellipticQuadric` & `cyclic_ovoidCode_of_ne_two`: Theorem 5 (`main.tex` L698–702).
5. `cyclic_ellipticQuadric_forward_code`, `exists_cyclic_ovoid_witness_q2`,
   `not_isOvoidCode_q2_witness`, `exists_cyclic_ovoid_witness_q4`: forward construction, concrete
   witnesses, and `q = 2` boundary example.

## Source correspondence

* `main.tex` (`arXiv:2012.09399v2`): Section 5 (`sec-ovoids`), Theorem 5 (`L698–702`).

## Source notes

In `main.tex` (`arXiv:2012.09399v2`), Section 5 defines an ovoid in `PG(3, q)` specifically for
`q ≠ 2` (L615–620: "A `(q^2+1)`-cap of `PG(3, q)`, `q ≠ 2`, is called an ovoid"), because the
`(q^2 + 1)`-cap bound itself requires `q ≠ 2`. However, L651 ("The elliptic quadric in `PG(3,q)`
is an ovoid.") and Theorem 5 (L698–702: "A cyclic code over `𝔽_q` with parameters `[q^2+1,4,q^2-q]`
is equivalent to an ovoid code obtained from an elliptic quadric in `PG(3,q)`.") omit restating
`q ≠ 2`. For `q = 2`, the cyclic `[5, 4, 2]` code `singleParityCheckCode (ZMod 2) (Fin 5)`
satisfies the parameter hypotheses of Theorem 5 and arises from an elliptic quadric (`5`-cap) in
`PG(3, 2)` (`exists_cyclic_ovoid_witness_q2`), yet is not an ovoid code
(`not_isOvoidCode_q2_witness`). Accordingly, `cyclic_ovoid_ellipticQuadric` and
`cyclic_ovoidCode_of_ne_two` guard the ovoid and ovoid-code conclusions with `Fintype.card F ≠ 2`.
-/

public section

namespace Papers.arxiv_2012_09399

open Matrix Polynomial Set TauCeti
open scoped LinearAlgebra.Projectivization

/-! ### 1. Griesmer Dual-Distance Lemma and Projective Cap Property -/

section GriesmerOvoidCap

private lemma griesmerBound_ovoid_cases {q w : ℕ} (hq : 2 ≤ q) (hw1 : 1 ≤ w) (hw3 : w ≤ 3) :
    q ^ 2 + 1 - w < griesmerBound q (5 - w) (q ^ 2 - q) := by
  have hq1 : 1 ≤ q := by omega
  have hq_le : q ≤ q ^ 2 := by nlinarith
  have hq4 : 4 ≤ q ^ 2 := by nlinarith
  have hdiv_num : q ^ 2 - 1 = q * (q - 1) + (q - 1) := by
    zify [hq1, show 1 ≤ q ^ 2 by nlinarith]; ring
  have hdiv1 : (q ^ 2 - q + q - 1) / q = q - 1 := by
    rw [Nat.sub_add_cancel hq_le, hdiv_num, Nat.mul_add_div (by omega : 0 < q),
      Nat.div_eq_of_lt (by omega : q - 1 < q), add_zero]
  have hdiv2 : (q - 1 + q - 1) / q = 1 := by
    rw [show q - 1 + q - 1 = q * 1 + (q - 2) by omega, Nat.mul_add_div (by omega : 0 < q),
      Nat.div_eq_of_lt (by omega : q - 2 < q), add_zero]
  have hdiv3 : (1 + q - 1) / q = 1 := by
    rw [show 1 + q - 1 = q by omega, Nat.div_self (by omega : 0 < q)]
  interval_cases w
  · rw [show 5 - 1 = 4 by rfl, griesmerBound_succ hq1, griesmerBound_succ hq1,
      griesmerBound_succ hq1, griesmerBound_one_middle, hdiv1, hdiv2, hdiv3]; omega
  · rw [show 5 - 2 = 3 by rfl, griesmerBound_succ hq1, griesmerBound_succ hq1,
      griesmerBound_one_middle, hdiv1, hdiv2]; omega
  · rw [show 5 - 3 = 2 by rfl, griesmerBound_succ hq1, griesmerBound_one_middle, hdiv1]; omega

private lemma euclideanDual_ne_bot_of_ovoid_params {F ι : Type*} [Field F] [Fintype F]
    [Fintype ι] {C : LinearCode F ι} (hLen : Fintype.card ι = Fintype.card F ^ 2 + 1)
    (hDim : Module.finrank F C = 4) : C.euclideanDual ≠ ⊥ := fun hbot ↦ by
  have hsum := Submodule.finrank_add_finrank_euclideanDual C
  rw [hDim, hLen, hbot, finrank_bot, add_zero] at hsum
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq4 : 4 ≤ Fintype.card F ^ 2 := by nlinarith
  omega

/-- Any linear `[q ^ 2 + 1, 4, q ^ 2 - q]` code over `𝔽_q` has Euclidean dual minimum distance at
least `4` (proven via the Griesmer bound on punctured subcodes). -/
theorem four_le_hammingMinDist_euclideanDual_of_ovoid_params {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] {C : LinearCode F ι}
    (hLen : Fintype.card ι = Fintype.card F ^ 2 + 1) (hDim : Module.finrank F C = 4)
    (hDist : (C : Set (ι → F)).hammingMinDist = Fintype.card F ^ 2 - Fintype.card F) :
    4 ≤ (C.euclideanDual : Set (ι → F)).hammingMinDist := by
  classical
  have hdual_ne := euclideanDual_ne_bot_of_ovoid_params hLen hDim
  by_contra hlt
  obtain ⟨c', hc', hc'0, hc'wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist
    (fun h ↦ hdual_ne (Submodule.toAddSubgroup_injective h))
  set w := hammingNorm c'
  have hw1 : 1 ≤ w := hammingNorm_pos_iff.mpr hc'0
  have hw3 : w ≤ 3 := by rw [Submodule.coe_toAddSubgroup] at hc'wt; omega
  let s : Set ι := Function.support c'
  have hs_card : s.ncard = w := (hammingNorm_eq_ncard_support c').symm
  obtain ⟨i₀, hi₀⟩ : s.Nonempty := (Set.ncard_pos (s := s)).mp (by omega)
  let s' : Set ι := s \ {i₀}
  have hs'_card : s'.ncard = w - 1 := (Set.ncard_sdiff_singleton_of_mem hi₀).trans (by rw [hs_card])
  let H : LinearCode F ι := C ⊓ Submodule.pi s' fun _ ↦ (⊥ : Submodule F F)
  have hH_dim : 5 - w ≤ Module.finrank F H := by
    have hsh := TauCeti.finrank_le_finrank_shorten_add_ncard_compl C s'ᶜ
    rw [TauCeti.finrank_shorten_eq, compl_compl, hDim, hs'_card] at hsh
    change 4 ≤ Module.finrank F H + (w - 1) at hsh; omega
  have hH_zero : ∀ x ∈ H, ∀ i ∈ s, x i = 0 := fun x hx i hi ↦ by
    by_cases hii₀ : i = i₀
    · subst hii₀
      have hdot : x ⬝ᵥ c' = 0 := Submodule.mem_euclideanDual.mp hc' x hx.1
      have hsum : x ⬝ᵥ c' = x i * c' i := Finset.sum_eq_single i (fun j _ hji ↦ by
        by_cases hjs : j ∈ s
        · simp [(Submodule.mem_bot F).mp (Submodule.mem_pi.mp hx.2 j ⟨hjs, hji⟩)]
        · simp [Function.notMem_support.mp hjs]) (fun h ↦ absurd (Finset.mem_univ i) h)
      rw [hsum] at hdot; exact (mul_eq_zero.mp hdot).resolve_right (Function.mem_support.mp hi)
    · exact (Submodule.mem_bot F).mp (Submodule.mem_pi.mp hx.2 i ⟨hi, hii₀⟩)
  let P : LinearCode F ↥(sᶜ) := puncture H sᶜ
  have hP_dim : 5 - w ≤ Module.finrank F P := by
    have hp := TauCeti.finrank_puncture_eq H sᶜ fun x hx hx0 ↦ funext fun i ↦ by
      by_cases hi : i ∈ s; exacts [hH_zero x hx i hi, hx0 ⟨i, hi⟩]
    change Module.finrank F P = Module.finrank F H at hp; omega
  have hP_ne : P ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hP_dim; omega
  have hP_len : Fintype.card ↥(sᶜ) = Fintype.card F ^ 2 + 1 - w := by
    have hcompl := Set.ncard_add_ncard_compl s
    rw [hs_card, Nat.card_eq_fintype_card, hLen, Set.ncard_eq_toFinset_card',
      Set.toFinset_card] at hcompl; omega
  have hP_dist : Fintype.card F ^ 2 - Fintype.card F ≤ (P : Set (↥(sᶜ) → F)).hammingMinDist := by
    refine (Set.le_hammingMinDist_iff_hammingNorm
      (fun h ↦ hP_ne (Submodule.toAddSubgroup_injective h))).mpr fun y hy hy0 ↦ ?_
    obtain ⟨x, hxH, hxy⟩ := mem_puncture.mp hy
    have hx0 : x ≠ 0 := fun h0 ↦ hy0 (funext fun j ↦ by rw [← hxy j, h0]; rfl)
    have hsupp : Function.support x = Subtype.val '' Function.support y := by
      ext i; simp only [Function.mem_support, Set.mem_image, Subtype.exists, Set.mem_compl_iff]
      refine ⟨fun hxi ↦ ?_, fun ⟨j, hjs, hyj, hj⟩ ↦ by subst hj; rwa [hxy ⟨j, hjs⟩]⟩
      have his : i ∉ s := fun hi ↦ hxi (hH_zero x hxH i hi)
      exact ⟨i, his, by rwa [← hxy ⟨i, his⟩], rfl⟩
    rw [← hDist, show hammingNorm y = hammingNorm x by
      rw [hammingNorm_eq_ncard_support, hammingNorm_eq_ncard_support, hsupp,
        Set.ncard_image_of_injective _ Subtype.val_injective]]
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hxH.1 hx0
  have hmono : griesmerBound (Fintype.card F) (5 - w) (Fintype.card F ^ 2 - Fintype.card F) ≤
      Fintype.card ↥(sᶜ) :=
    (TauCeti.griesmerBound_mono_right hP_dist (Fintype.card F) (5 - w)).trans
      ((TauCeti.griesmerBound_mono_middle hP_dim (Fintype.card F) _).trans
        (TauCeti.griesmerBound_le_card hP_ne))
  rw [hP_len] at hmono
  exact absurd hmono (not_le_of_gt (griesmerBound_ovoid_cases Fintype.one_lt_card hw1 hw3))

/-- For any full-row-rank `4 × ι` generator matrix `G` of a linear `[q ^ 2 + 1, 4, q ^ 2 - q]`
code `C`, the projective images of the columns of `G` form a `(q ^ 2 + 1)`-cap in `PG(3, q)`, and
when `q ≠ 2` they form an ovoid and `C` is an ovoid code. -/
theorem isKCap_of_ovoid_params {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    {C : LinearCode F ι} (hLen : Fintype.card ι = Fintype.card F ^ 2 + 1)
    (hDim : Module.finrank F C = 4)
    (hDist : (C : Set (ι → F)).hammingMinDist = Fintype.card F ^ 2 - Fintype.card F)
    {G : Matrix (Fin 4) ι F} (hG : C.IsGeneratorMatrix G) (hli : LinearIndependent F G.row) :
    ∃ hcol : ∀ j : ι, G.col j ≠ 0,
      Function.Injective (fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j)) ∧
        IsKCap F (Fintype.card F ^ 2 + 1)
          (Set.range fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j)) ∧
        IsPointSetCode C (Set.range fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j)) ∧
        (Fintype.card F ≠ 2 →
          IsOvoid F (Set.range fun j : ι ↦ Projectivization.mk F (G.col j) (hcol j)) ∧
            IsOvoidCode C) := by
  have hd4 := four_le_hammingMinDist_euclideanDual_of_ovoid_params hLen hDim hDist
  have hdual_ne := euclideanDual_ne_bot_of_ovoid_params hLen hDim
  have hC_ne_top : C ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card, hLen] at hDim
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hq4 : 4 ≤ Fintype.card F ^ 2 := by nlinarith
    omega
  obtain ⟨hcol, hinj⟩ := (isProjective_iff_three_le_hammingMinDist_euclideanDual hC_ne_top hG).mpr
    (by omega)
  let φ : ι → ℙ F (Fin 4 → F) := fun j ↦ Projectivization.mk F (G.col j) (hcol j)
  let O : Set (ℙ F (Fin 4 → F)) := Set.range φ
  have hPCM : LinearCode.IsParityCheckMatrix C.euclideanDual G :=
    LinearCode.isGeneratorMatrix_iff_isParityCheckMatrix_euclideanDual.mp hG
  have hcol_indep := (LinearCode.le_hammingMinDist_iff_linearIndepOn_col hdual_ne hPCM
    (by omega)).mp hd4
  have hO_card : O.ncard = Fintype.card F ^ 2 + 1 := by
    rw [← hLen, ← Nat.card_eq_fintype_card]; exact Set.ncard_range_of_injective hinj
  have hCap : IsKCap F (Fintype.card F ^ 2 + 1) O := by
    rw [isKCap_iff]; refine ⟨hO_card, fun L hL ↦ ?_⟩; by_contra hgt
    let T : Set (ℙ F (Fin 4 → F)) := {P : ℙ F (Fin 4 → F) | P ∈ O ∧ P.submodule ≤ L}
    obtain ⟨S₀, hS₀T, hS₀_card⟩ := Set.exists_subset_card_eq (Nat.lt_of_not_le hgt : 3 ≤ T.ncard)
    let s : Set ι := φ ⁻¹' S₀
    have hs_img : φ '' s = S₀ := by
      ext P; refine ⟨fun ⟨j, hj, h⟩ ↦ h ▸ hj, fun hP ↦ ?_⟩
      obtain ⟨j, hj⟩ := (hS₀T hP).1; exact ⟨j, by change φ j ∈ S₀; rw [hj]; exact hP, hj⟩
    have hs_card : s.ncard = 3 :=
      (Set.ncard_image_of_injective s hinj).symm.trans (hs_img ▸ hS₀_card)
    have hs_indep : LinearIndepOn F G.col s := hcol_indep s (by omega)
    have hspan_le : Submodule.span F (G.col '' s) ≤ L := by
      rw [Submodule.span_le]; rintro _ ⟨j, hj, rfl⟩
      have hjL := (TauCeti.rep_mem_iff_submodule_le (φ j) L).mpr (hS₀T hj).2
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F (G.col j) (hcol j)
      change u • G.col j = (φ j).rep at hu; rw [← hu, Units.smul_def] at hjL
      simpa using L.smul_mem (u⁻¹ : F) hjL
    have : Fintype s := Fintype.ofFinite s
    have hspan_dim : Module.finrank F (Submodule.span F (G.col '' s)) = 3 := by
      rw [show G.col '' s = Set.range (fun j : s ↦ G.col j) by ext v; simp,
        finrank_span_eq_card (hs_indep : LinearIndependent F (fun j : s ↦ G.col j)),
        Fintype.card_eq_nat_card, Nat.card_coe_set_eq, hs_card]
    have hle := Submodule.finrank_mono hspan_le; rw [hspan_dim, hL] at hle; omega
  have hPt : IsPointSetCode C O :=
    isPointSetCode_iff.mpr ⟨G, hG, hli, hcol,
      ⟨fun _ _ ↦ Set.mem_range_self _, fun _ _ _ _ h ↦ hinj h,
        fun _ ⟨j, hj⟩ ↦ ⟨j, Set.mem_univ j, hj⟩⟩⟩
  refine ⟨hcol, hinj, hCap, hPt, fun hq ↦ ?_⟩
  have hOv := isOvoid_iff.mpr ⟨hq, hCap⟩
  exact ⟨hOv, isOvoidCode_iff.mpr ⟨O, hOv, hPt⟩⟩

end GriesmerOvoidCap

/-! ### 2. Irreducibility of Degree-`4` Check Polynomials in Characteristic `2` -/

section CheckPolyIrreducibility

private lemma two_dvd_card_of_charP_two (F : Type*) [Field F] [Fintype F] [CharP F 2] :
    2 ∣ Fintype.card F := by
  have hord : addOrderOf (1 : F) = 2 := by
    rw [addOrderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨by rw [nsmul_eq_mul, Nat.cast_ofNat, mul_one, CharTwo.two_eq_zero],
      fun m hm hm0 ↦ by interval_cases m; simp⟩
  exact hord ▸ addOrderOf_dvd_card

private lemma coprime_sq_add_one_pow_sub_one {q d : ℕ} (hq : Even q) (hq2 : 2 ≤ q)
    (hd1 : 1 ≤ d) (hd3 : d ≤ 3) : Nat.Coprime (q ^ 2 + 1) (q ^ d - 1) := by
  have hodd : Odd (q ^ 2 + 1) := Even.add_one (hq.pow_of_ne_zero two_ne_zero)
  set g := Nat.gcd (q ^ 2 + 1) (q ^ d - 1)
  have hg1 : (g : ℤ) ∣ (q : ℤ) ^ 2 + 1 := by exact_mod_cast Nat.gcd_dvd_left (q ^ 2 + 1) _
  have hqd_ge : 1 ≤ q ^ d := Nat.one_le_pow d q (by omega)
  have hqd : (g : ℤ) ∣ (q : ℤ) ^ d - 1 := by
    have hcast : ((q ^ d - 1 : ℕ) : ℤ) = (q : ℤ) ^ d - 1 := by
      rw [Nat.cast_sub hqd_ge]; push_cast; rfl
    rw [← hcast]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have hdvd2 : g ∣ 2 := by
    rw [← Int.natCast_dvd_natCast]; change (g : ℤ) ∣ 2
    interval_cases d
    · rw [pow_one] at hqd
      rw [show (2 : ℤ) = ((q : ℤ) ^ 2 + 1) - ((q : ℤ) + 1) * ((q : ℤ) - 1) by ring]
      exact dvd_sub hg1 (dvd_mul_of_dvd_right hqd _)
    · rw [show (2 : ℤ) = ((q : ℤ) ^ 2 + 1) - ((q : ℤ) ^ 2 - 1) by ring]; exact dvd_sub hg1 hqd
    · have hadd : (g : ℤ) ∣ (q : ℤ) + 1 := by
        rw [show (q : ℤ) + 1 = ((q : ℤ) ^ 2 + 1) * q - ((q : ℤ) ^ 3 - 1) by ring]
        exact dvd_sub (dvd_mul_of_dvd_left hg1 _) hqd
      rw [show (2 : ℤ) = ((q : ℤ) ^ 2 + 1) - ((q : ℤ) - 1) * ((q : ℤ) + 1) by ring]
      exact dvd_sub hg1 (dvd_mul_of_dvd_right hadd _)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h | h
  · exact h
  · have hodd_g : Odd g := hodd.of_dvd_nat (Nat.gcd_dvd_left _ _)
    rw [h] at hodd_g; exact absurd hodd_g (by decide)

private lemma isRoot_one_of_irred_dvd {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {p : F[X]} (hp_mon : p.Monic) (hp_irr : Irreducible p) (hp_deg1 : 1 ≤ p.natDegree)
    (hp_deg3 : p.natDegree ≤ 3) (hp_dvd : p ∣ X ^ (Fintype.card F ^ 2 + 1) - 1) :
    p.IsRoot 1 := by
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_even : Even q := even_iff_two_dvd.mpr (two_dvd_card_of_charP_two F)
  let _ : Fact (Irreducible p) := ⟨hp_irr⟩
  let L := AdjoinRoot p; let r : L := AdjoinRoot.root p
  have hr_pow_n : r ^ (q ^ 2 + 1) = 1 := by
    have haev : aeval r (X ^ (q ^ 2 + 1) - 1 : F[X]) = 0 := by
      obtain ⟨k, hk⟩ := hp_dvd; rw [hk, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    simpa [sub_eq_zero] using haev
  have hr0 : r ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow (Nat.succ_ne_zero _)] at hr_pow_n)
  have : Module.Finite F L := hp_mon.finite_adjoinRoot
  have : Finite L := Module.finite_of_finite F
  let _ := Fintype.ofFinite L
  have hcard_L : Fintype.card L = q ^ p.natDegree := by
    rw [Module.card_eq_pow_finrank (K := F) (V := L)]
    change q ^ Module.finrank F (F[X] ⧸ Ideal.span {p}) = _
    rw [finrank_quotient_span_eq_natDegree]
  have hr_pow_card : r ^ (q ^ p.natDegree - 1) = 1 :=
    hcard_L ▸ FiniteField.pow_card_sub_one_eq_one r hr0
  have hord : orderOf r ∣ Nat.gcd (q ^ 2 + 1) (q ^ p.natDegree - 1) :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hr_pow_n) (orderOf_dvd_of_pow_eq_one hr_pow_card)
  rw [coprime_sq_add_one_pow_sub_one hq_even hq2 hp_deg1 hp_deg3, Nat.dvd_one] at hord
  have hr1 : r = 1 := orderOf_eq_one_iff.mp hord
  have haev : aeval r p = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rw [hr1, show (1 : L) = algebraMap F L 1 from (map_one _).symm, aeval_algebraMap_apply] at haev
  exact (algebraMap F L).injective (by simpa using haev)

private lemma irred_dvd_X_pow_sq_add_one_eq_X_sub_one_or_deg_four {F : Type*} [Field F]
    [Fintype F] [CharP F 2] {p : F[X]} (hp_mon : p.Monic) (hp_irr : Irreducible p)
    (hp_deg : p.natDegree ≤ 4) (hp_dvd : p ∣ X ^ (Fintype.card F ^ 2 + 1) - 1) :
    p = X - 1 ∨ p.natDegree = 4 := by
  by_cases hp4 : p.natDegree = 4
  · exact Or.inr hp4
  · left
    have hroot := isRoot_one_of_irred_dvd hp_mon hp_irr hp_irr.natDegree_pos (by omega) hp_dvd
    obtain ⟨u, hu⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hu0 : u ≠ 0 := fun h0 ↦ hp_mon.ne_zero (by rw [hu, h0, mul_zero])
    have hu_unit : IsUnit u := (hp_irr.isUnit_or_isUnit hu).resolve_left fun h1 ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit h1; rw [natDegree_X_sub_C] at this; omega
    have hp1 : p.natDegree = 1 := by
      have := natDegree_mul (X_sub_C_ne_zero (1 : F)) hu0
      rw [← hu, natDegree_X_sub_C, Polynomial.natDegree_eq_zero_of_isUnit hu_unit] at this
      exact this
    exact X_sub_one_factor_eq_of_isRoot hp_mon hp1 hroot

private lemma exists_monic_irreducible_factor {F : Type*} [Field F] {f : F[X]}
    (hf0 : f ≠ 0) (hf_deg : 0 < f.natDegree) :
    ∃ p : F[X], p.Monic ∧ Irreducible p ∧ p ∣ f := by
  have hnu : ¬ IsUnit f := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨p₀, hp₀_irr, hp₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hf0
  let p : F[X] := C p₀.leadingCoeff⁻¹ * p₀
  have hp_unit : IsUnit (C p₀.leadingCoeff⁻¹ : F[X]) :=
    IsUnit.map (C : F →+* F[X]) (inv_ne_zero (leadingCoeff_ne_zero.mpr hp₀_irr.ne_zero)).isUnit
  have hp_mon : p.Monic := by
    simpa only [p, mul_comm] using Polynomial.monic_mul_leadingCoeff_inv hp₀_irr.ne_zero
  have hp_irr : Irreducible p := (Associated.irreducible_iff ⟨hp_unit.unit, by
    dsimp [p]; rw [← hp_unit.unit_spec, mul_comm]⟩).mp hp₀_irr
  exact ⟨p, hp_mon, hp_irr, (hp_unit.mul_left_dvd).mpr hp₀_dvd⟩

/-- Over a finite field `F` of characteristic `2` (`q = |F|`), every monic degree-`4` divisor
`h ∣ X ^ (q ^ 2 + 1) - 1` is irreducible. -/
theorem irreducible_checkPoly_of_ovoid_params {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {h : F[X]} (hh_mon : h.Monic) (hh_deg : h.natDegree = 4)
    (hh_dvd : h ∣ X ^ (Fintype.card F ^ 2 + 1) - 1) : Irreducible h := by
  have hodd : Odd (Fintype.card F ^ 2 + 1) :=
    Even.add_one ((even_iff_two_dvd.mpr (two_dvd_card_of_charP_two F)).pow_of_ne_zero two_ne_zero)
  have hsq : Squarefree h :=
    (squarefree_X_pow_sub_one_of_odd_char_two hodd).squarefree_of_dvd hh_dvd
  obtain ⟨p, hp_mon, hp_irr, hp_dvd⟩ := exists_monic_irreducible_factor hh_mon.ne_zero (by omega)
  have hp_le : p.natDegree ≤ 4 := hh_deg ▸ Polynomial.natDegree_le_of_dvd hp_dvd hh_mon.ne_zero
  rcases irred_dvd_X_pow_sq_add_one_eq_X_sub_one_or_deg_four hp_mon hp_irr hp_le
      (dvd_trans hp_dvd hh_dvd) with rfl | hp4
  · obtain ⟨q₁, hq₁⟩ := hp_dvd
    have hq₁0 : q₁ ≠ 0 := fun h0 ↦ hh_mon.ne_zero (by rw [hq₁, h0, mul_zero])
    have hX1 : (X - 1 : F[X]) ≠ 0 := by rw [← C_1]; exact X_sub_C_ne_zero 1
    have hq₁_deg : q₁.natDegree = 3 := by
      have := natDegree_mul hX1 hq₁0
      rw [← hq₁, hh_deg, ← C_1, natDegree_X_sub_C] at this; omega
    obtain ⟨p₂, hp₂_mon, hp₂_irr, hp₂_dvd⟩ := exists_monic_irreducible_factor hq₁0 (by omega)
    have hp₂_le : p₂.natDegree ≤ 3 := hq₁_deg ▸ Polynomial.natDegree_le_of_dvd hp₂_dvd hq₁0
    have hp₂_h : p₂ ∣ h := dvd_trans hp₂_dvd (hq₁ ▸ dvd_mul_left q₁ _)
    rcases irred_dvd_X_pow_sq_add_one_eq_X_sub_one_or_deg_four hp₂_mon hp₂_irr (by omega)
        (dvd_trans hp₂_h hh_dvd) with rfl | hp₂4
    · have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit
        (hsq (X - 1) (hq₁ ▸ mul_dvd_mul_left (X - 1) hp₂_dvd))
      rw [← C_1, natDegree_X_sub_C] at hdeg0; omega
    · omega
  · obtain ⟨u, hu⟩ := hp_dvd
    have hu0 : u ≠ 0 := fun h0 ↦ hh_mon.ne_zero (by rw [hu, h0, mul_zero])
    have hu_deg : u.natDegree = 0 := by
      have := natDegree_mul hp_irr.ne_zero hu0; rw [← hu, hh_deg, hp4] at this; omega
    have hu_unit : IsUnit u := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg]
      exact IsUnit.map C (isUnit_iff_ne_zero.mpr fun hc0 ↦ hu0 (by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hu_deg, hc0, map_zero]))
    obtain ⟨u_unit, rfl⟩ := hu_unit
    exact (Associated.irreducible_iff ⟨u_unit, hu.symm⟩).mp hp_irr

end CheckPolyIrreducibility

/-! ### 3. Plane Sections of Elliptic Quadrics in `PG(3, 2^m)` -/

section PlaneSections

private lemma exists_sq_eq_char_two {F : Type*} [Field F] [Finite F] [CharP F 2] (x : F) :
    ∃ r : F, r ^ 2 = x :=
  Finite.surjective_of_injective (fun a b hab ↦ sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
    (by rw [CharTwo.sub_eq_add, CharTwo.add_sq, hab, CharTwo.add_self_eq_zero]))) x

private lemma eq_of_sq_eq_char_two {F : Type*} [Field F] [CharP F 2] {a b : F}
    (h : a ^ 2 = b ^ 2) : a = b :=
  sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := 2)
    (by rw [CharTwo.sub_eq_add, CharTwo.add_sq, h, CharTwo.add_self_eq_zero]))

private lemma ker_polarBilin_comp_eq_bot {F : Type*} [Field F] {a : F}
    (hirr : Irreducible (X ^ 2 + C a * X + 1 : F[X])) (e : (Fin 4 → F) ≃ₗ[F] (Fin 4 → F)) :
    LinearMap.ker ((ellipticQuadForm F a).comp e.toLinearMap).polarBilin = ⊥ := by
  have ha2 : a ^ 2 - 4 ≠ 0 := fun h0 ↦ by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp
        (show a ^ 2 = (2 : F) ^ 2 by linear_combination h0) with rfl | rfl
    · have hfac : (X ^ 2 + C (2 : F) * X + 1 : F[X]) = (X + 1) * (X + 1) := by
        simp only [C_ofNat]; ring
      rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
        exact absurd (natDegree_eq_zero_of_isUnit hu) (by simp)
    · have hfac : (X ^ 2 + C (-2 : F) * X + 1 : F[X]) = (X - 1) * (X - 1) := by
        simp only [C_neg, C_ofNat]; ring
      rcases hirr.isUnit_or_isUnit hfac with hu | hu <;>
        exact absurd (natDegree_eq_zero_of_isUnit hu) (by rw [← C_1, natDegree_X_sub_C]; decide)
  rw [Submodule.eq_bot_iff]; intro x hx; apply e.injective; rw [map_zero]
  have hpol_eq (u y : Fin 4 → F) :
      QuadraticMap.polar (ellipticQuadForm F a) u y =
        2 * u 0 * y 0 + a * (u 0 * y 1 + u 1 * y 0) + 2 * u 1 * y 1 +
          u 2 * y 3 + u 3 * y 2 := by
    simp only [QuadraticMap.polar, ellipticQuadForm_apply, Pi.add_apply]; ring
  have hpol (i : Fin 4) :
      QuadraticMap.polar (ellipticQuadForm F a) (e x) (Pi.single i 1) = 0 := by
    have hxy := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (e.symm (Pi.single i 1))
    simpa [QuadraticMap.polar] using hxy
  have h0 : 2 * e x 0 + a * e x 1 = 0 := by simpa [hpol_eq] using hpol 0
  have h1 : a * e x 0 + 2 * e x 1 = 0 := by simpa [hpol_eq] using hpol 1
  have hx3 : e x 3 = 0 := by simpa [hpol_eq] using hpol 2
  have hx2 : e x 2 = 0 := by simpa [hpol_eq] using hpol 3
  have hx0 : e x 0 = 0 :=
    (mul_eq_zero.mp (by linear_combination a * h1 - 2 * h0)).resolve_left ha2
  have hx1 : e x 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination a * h0 - 2 * h1)).resolve_left ha2
  ext i; fin_cases i <;> assumption

private lemma exists_ker_restrict_ne_zero {F V : Type*} [Field F] [CharP F 2] [AddCommGroup V]
    [Module F V] (Q : QuadraticForm F V) (H : Submodule F V) (hH : Module.finrank F H = 3) :
    ∃ v₀ : H, v₀ ≠ 0 ∧ ∀ y : H, QuadraticMap.polar (Q.restrict H) v₀ y = 0 := by
  let B : LinearMap.BilinForm F H := (Q.restrict H).polarBilin
  have hB_alt (x : H) : B x x = 0 := by
    change QuadraticMap.polar Q (x : V) (x : V) = 0
    rw [QuadraticMap.polar_self, nsmul_eq_mul, Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
  have hB_symm (x y : H) : B x y = B y x := QuadraticMap.polar_comm Q (x : V) (y : V)
  have : Module.Finite F H := Module.finite_of_finrank_pos (by omega)
  let b : Module.Basis (Fin 3) F H := (Module.finBasis F H).reindex (finCongr hH)
  let v : H := B (b 1) (b 2) • b 0 + B (b 2) (b 0) • b 1 + B (b 0) (b 1) • b 2
  have hv_pol : ∀ y : H, B v y = 0 := by
    have hvb (i : Fin 3) : B v (b i) = 0 := by
      fin_cases i <;> simp only [v, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul]
      · change B (b 1) (b 2) * B (b 0) (b 0) + B (b 2) (b 0) * B (b 1) (b 0) +
            B (b 0) (b 1) * B (b 2) (b 0) = 0
        rw [hB_alt, hB_symm (b 1) (b 0), mul_zero, zero_add, mul_comm (B (b 2) (b 0)),
          CharTwo.add_self_eq_zero]
      · change B (b 1) (b 2) * B (b 0) (b 1) + B (b 2) (b 0) * B (b 1) (b 1) +
            B (b 0) (b 1) * B (b 2) (b 1) = 0
        rw [hB_alt, hB_symm (b 2) (b 1), mul_zero, add_zero, mul_comm (B (b 0) (b 1)),
          CharTwo.add_self_eq_zero]
      · change B (b 1) (b 2) * B (b 0) (b 2) + B (b 2) (b 0) * B (b 1) (b 2) +
            B (b 0) (b 1) * B (b 2) (b 2) = 0
        rw [hB_alt, hB_symm (b 0) (b 2), mul_zero, add_zero, mul_comm (B (b 1) (b 2)),
          CharTwo.add_self_eq_zero]
    intro y; rw [← b.sum_repr y, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hvb i, smul_zero]
  by_cases hv0 : v = 0
  · have hcoeff := Fintype.linearIndependent_iff.mp b.linearIndependent
      ![B (b 1) (b 2), B (b 2) (b 0), B (b 0) (b 1)]
      (by simpa [v, Fin.sum_univ_three, add_assoc] using hv0)
    refine ⟨b 0, b.ne_zero 0, fun y ↦ ?_⟩
    have hb0 (i : Fin 3) : B (b 0) (b i) = 0 := by
      fin_cases i
      · exact hB_alt (b 0)
      · exact hcoeff 2
      · rw [hB_symm]; exact hcoeff 1
    change B (b 0) y = 0; rw [← b.sum_repr y, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hb0 i, smul_zero]
  · exact ⟨v, hv0, hv_pol⟩

/-- Every projective plane `H` (`finrank F H = 3`) in `PG(3, 2^m)` meets an elliptic quadric in
either `1` point (tangent plane) or `q + 1` points (secant plane). -/
theorem plane_inter_ellipticQuadric_card {F : Type*} [Field F] [Fintype F] [CharP F 2]
    {QSet : Set (ℙ F (Fin 4 → F))} (hQ : IsEllipticQuadric F QSet)
    (H : Submodule F (Fin 4 → F)) (hH : Module.finrank F H = 3) :
    {P : ℙ F (Fin 4 → F) | P ∈ QSet ∧ P.submodule ≤ H}.ncard = 1 ∨
      {P : ℙ F (Fin 4 → F) | P ∈ QSet ∧ P.submodule ≤ H}.ncard = Fintype.card F + 1 := by
  classical
  have hQ_cap := (isKCap_iff.mp (isKCap_ellipticQuadric hQ)).2
  rw [isEllipticQuadric_def] at hQ; obtain ⟨a, hirr, e, rfl⟩ := hQ
  let Q : QuadraticForm F (Fin 4 → F) := (ellipticQuadForm F a).comp e.toLinearMap
  let Q_H : QuadraticForm F H := Q.restrict H
  let T_H : Set (ℙ F H) := {P : ℙ F H | Q_H P.rep = 0}
  have himg_H : Projectivization.map H.subtype H.subtype_injective '' T_H =
      {P : ℙ F (Fin 4 → F) | P ∈ {P | ellipticQuadForm F a (e P.rep) = 0} ∧ P.submodule ≤ H} := by
    ext P; constructor
    · rintro ⟨PH, hPH, rfl⟩; rw [Set.mem_ofPred_eq] at hPH
      induction PH using Projectivization.ind with | h v hv =>
      rw [Projectivization.map_mk]
      have hQv : Q (v : Fin 4 → F) = 0 := (quadraticForm_rep_eq_zero_iff F Q_H hv).mp hPH
      refine ⟨(quadraticForm_rep_eq_zero_iff F Q (Subtype.coe_ne_coe.mpr hv)).mpr hQv, ?_⟩
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]; exact v.2
    · rintro ⟨hPQ, hPH⟩
      have hvH : P.rep ∈ H := (TauCeti.rep_mem_iff_submodule_le P H).mpr hPH
      let vH : H := ⟨P.rep, hvH⟩
      have hvH0 : vH ≠ 0 := fun h ↦ P.rep_ne_zero (congrArg Subtype.val h)
      refine ⟨Projectivization.mk F vH hvH0, ?_, ?_⟩
      · rw [Set.mem_ofPred_eq, quadraticForm_rep_eq_zero_iff F Q_H hvH0]; exact hPQ
      · rw [Projectivization.map_mk]; exact P.mk_rep
  rw [← himg_H, Set.ncard_image_of_injective _
    (Projectivization.map_injective H.subtype H.subtype_injective)]
  obtain ⟨v₀, hv₀0, hv₀_pol⟩ := exists_ker_restrict_ne_zero Q H hH
  obtain ⟨W, hcompl⟩ := Submodule.exists_isCompl (Submodule.span F {v₀})
  have hW_dim : Module.finrank F W = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v₀}) W
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, hH, finrank_bot, add_zero,
      finrank_span_singleton hv₀0] at hsum; omega
  have hQ_split (c : F) (w : H) : Q_H (c • v₀ + w) = c ^ 2 * Q_H v₀ + Q_H w := by
    rw [QuadraticMap.map_add Q_H, QuadraticMap.map_smul, smul_eq_mul, ← sq,
      QuadraticMap.polar_smul_left, smul_eq_mul, hv₀_pol w, mul_zero, add_zero]
  by_cases hQv₀ : Q_H v₀ = 0
  · left
    have hW_aniso : ∀ w ∈ W, Q_H w = 0 → w = 0 := fun w hwW hQw ↦ by_contra fun hw0 ↦ by
      let L : Submodule F H := Submodule.span F (Set.range ![v₀, w])
      have hli : LinearIndependent F ![v₀, w] := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        have hs : c 0 • v₀ + c 1 • w = 0 := by simpa [Fin.sum_univ_two] using hc
        have hmem : c 0 • v₀ ∈ Submodule.span F {v₀} ⊓ W :=
          ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _),
            eq_neg_of_add_eq_zero_left hs ▸ W.neg_mem (W.smul_mem _ hwW)⟩
        rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
        have hc0 : c 0 = 0 := (smul_eq_zero.mp hmem).resolve_right hv₀0
        have hc1 : c 1 = 0 := (smul_eq_zero.mp (by simpa [hc0] using hs)).resolve_right hw0
        fin_cases i <;> assumption
      have hL2 : Module.finrank F L = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
      have hL_map : Module.finrank F (L.map H.subtype) = 2 := by
        rw [(Submodule.equivMapOfInjective H.subtype H.subtype_injective L).symm.finrank_eq, hL2]
      have hL_sub : Projectivization.map H.subtype H.subtype_injective ''
          {P : ℙ F H | P.submodule ≤ L} ⊆
          {P : ℙ F (Fin 4 → F) | P ∈ {P | ellipticQuadForm F a (e P.rep) = 0} ∧
            P.submodule ≤ L.map H.subtype} := by
        rintro _ ⟨P, hPL, rfl⟩
        rw [Set.mem_ofPred_eq, ← TauCeti.rep_mem_iff_submodule_le] at hPL
        have hL_pair : L = Submodule.span F {v₀, w} := congrArg (Submodule.span F) (by
          ext z; simp; tauto)
        obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp (hL_pair ▸ hPL)
        have hQP : Q_H P.rep = 0 := by
          rw [← hc, hQ_split c₀ (c₁ • w), hQv₀, mul_zero, zero_add, QuadraticMap.map_smul, hQw,
            smul_zero]
        refine ⟨?_, ?_⟩
        · rw [Set.mem_ofPred_eq, ← P.mk_rep, Projectivization.map_mk]
          exact (quadraticForm_rep_eq_zero_iff F Q (Subtype.coe_ne_coe.mpr P.rep_ne_zero)).mpr hQP
        · rw [← P.mk_rep, Projectivization.map_mk, Projectivization.submodule_mk,
            Submodule.span_singleton_le_iff_mem]; exact Submodule.mem_map_of_mem hPL
      have hle := (Set.ncard_le_ncard hL_sub (Set.toFinite _)).trans (hQ_cap _ hL_map)
      rw [Set.ncard_image_of_injective _
        (Projectivization.map_injective H.subtype H.subtype_injective),
        ncard_line_points L hL2] at hle
      have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card; omega
    have hT_eq : T_H = {Projectivization.mk F v₀ hv₀0} := by
      ext P; simp only [T_H, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hQP ↦ ?_, fun hP ↦ hP ▸ (quadraticForm_rep_eq_zero_iff F Q_H hv₀0).mpr hQv₀⟩
      obtain ⟨u, hu, w, hwW, hsum⟩ := Submodule.mem_sup.mp
        (hcompl.sup_eq_top ▸ Submodule.mem_top : P.rep ∈ _)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [← hsum, hQ_split c w, hQv₀, mul_zero, zero_add] at hQP
      rw [hW_aniso w hwW hQP, add_zero] at hsum
      rw [← P.mk_rep, Projectivization.mk_eq_mk_iff']; exact ⟨c, hsum⟩
    rw [hT_eq, Set.ncard_singleton]
  · right
    obtain ⟨r, hr⟩ := exists_sq_eq_char_two (Q_H v₀)
    have hr0 : r ≠ 0 := fun h0 ↦ hQv₀ (by rw [← hr, h0]; simp)
    let v₀' : H := r⁻¹ • v₀
    have hv₀'0 : v₀' ≠ 0 := smul_ne_zero (inv_ne_zero hr0) hv₀0
    have hQv₀' : Q_H v₀' = 1 := by
      rw [QuadraticMap.map_smul, smul_eq_mul, ← sq, inv_pow, hr, inv_mul_cancel₀ hQv₀]
    have hv₀'_pol : ∀ y : H, QuadraticMap.polar Q_H v₀' y = 0 := fun y ↦ by
      rw [QuadraticMap.polar_smul_left, smul_eq_mul, hv₀_pol y, mul_zero]
    have hQ_split' (c : F) (w : H) : Q_H (c • v₀' + w) = c ^ 2 + Q_H w := by
      rw [QuadraticMap.map_add Q_H, QuadraticMap.map_smul, hQv₀', smul_eq_mul, mul_one, ← sq,
        QuadraticMap.polar_smul_left, smul_eq_mul, hv₀'_pol w, mul_zero, add_zero]
    let φ : (F × W) →ₗ[F] H :=
      { toFun := fun p ↦ p.1 • v₀' + (p.2 : H)
        map_add' := fun _ _ ↦ by simp [add_smul]; abel
        map_smul' := fun c _ ↦ by simp [smul_add, smul_smul] }
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun p q hpq ↦ ?_, fun x ↦ ?_⟩
      · have hdiff : (p.1 - q.1) • v₀' = ((q.2 - p.2 : W) : H) := by
          dsimp [φ] at hpq
          rw [sub_smul, Submodule.coe_sub, sub_eq_sub_iff_add_eq_add]
          exact hpq.trans (add_comm _ _)
        have hmem : (p.1 - q.1) • v₀' ∈ Submodule.span F {v₀} ⊓ W :=
          ⟨Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)),
            hdiff ▸ (q.2 - p.2).2⟩
        rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
        have h1 : p.1 = q.1 := sub_eq_zero.mp ((smul_eq_zero.mp hmem).resolve_right hv₀'0)
        rw [h1, sub_self, zero_smul] at hdiff
        exact Prod.ext h1 (sub_eq_zero.mp (Subtype.ext hdiff.symm)).symm
      · obtain ⟨u, hu, w, hwW, hsum⟩ := Submodule.mem_sup.mp
          (hcompl.sup_eq_top ▸ Submodule.mem_top : x ∈ _)
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        refine ⟨(c * r, ⟨w, hwW⟩), ?_⟩
        dsimp [φ]; rw [← hsum, smul_smul, mul_assoc, mul_inv_cancel₀ hr0, mul_one]
    let eH : H ≃ₗ[F] (F × W) := (LinearEquiv.ofBijective φ hφ_bij).symm
    have heH_symm (c : F) (w : W) : eH.symm (c, w) = c • v₀' + (w : H) := rfl
    choose sqrt hsqrt using exists_sq_eq_char_two (F := F)
    have hsqrt_mul (t x : F) : sqrt (t ^ 2 * x) = t * sqrt x :=
      eq_of_sq_eq_char_two (by rw [hsqrt, mul_pow, hsqrt])
    have hπW_ne (P : T_H) : (eH P.1.rep).2 ≠ 0 := fun h0 ↦ by
      have hc : P.1.rep = (eH P.1.rep).1 • v₀' + ((eH P.1.rep).2 : H) :=
        (eH.symm_apply_apply _).symm
      rw [h0, Submodule.coe_zero, add_zero] at hc
      have hQP : Q_H P.1.rep = 0 := P.2
      rw [hc, QuadraticMap.map_smul, hQv₀', smul_eq_mul, mul_one, ← sq] at hQP
      rw [eq_zero_of_pow_eq_zero hQP, zero_smul] at hc; exact P.1.rep_ne_zero hc
    have hinv_ne (w : W) (hw : w ≠ 0) : sqrt (Q_H (w : H)) • v₀' + (w : H) ≠ 0 := fun h0 ↦ by
      have hne : ((sqrt (Q_H (w : H)), w) : F × W) ≠ 0 := fun h ↦ hw (congrArg Prod.snd h)
      exact hne (eH.symm.injective (by simpa [heH_symm] using h0))
    have hinv_mem (w : W) (hw : w ≠ 0) :
        Projectivization.mk F (sqrt (Q_H (w : H)) • v₀' + (w : H)) (hinv_ne w hw) ∈ T_H := by
      rw [Set.mem_ofPred_eq, quadraticForm_rep_eq_zero_iff F Q_H (hinv_ne w hw), hQ_split',
        hsqrt, CharTwo.add_self_eq_zero]
    let eBij : T_H ≃ ℙ F W :=
      { toFun := fun P ↦ Projectivization.mk F (eH P.1.rep).2 (hπW_ne P)
        invFun := fun pw ↦ ⟨Projectivization.mk F (sqrt (Q_H (pw.rep : H)) • v₀' + (pw.rep : H))
          (hinv_ne pw.rep pw.rep_ne_zero), hinv_mem pw.rep pw.rep_ne_zero⟩
        left_inv := fun P ↦ Subtype.ext <| by
          obtain ⟨t, ht⟩ := Projectivization.exists_smul_eq_mk_rep F (eH P.1.rep).2 (hπW_ne P)
          have hc : P.1.rep = (eH P.1.rep).1 • v₀' + ((eH P.1.rep).2 : H) :=
            (eH.symm_apply_apply _).symm
          have hc_sq : (eH P.1.rep).1 ^ 2 = Q_H ((eH P.1.rep).2 : H) := by
            have hQ0 : Q_H P.1.rep = 0 := P.2
            rw [hc, hQ_split'] at hQ0; rwa [CharTwo.add_eq_zero] at hQ0
          have hc_eq : sqrt (Q_H ((eH P.1.rep).2 : H)) = (eH P.1.rep).1 :=
            eq_of_sq_eq_char_two (by rw [hsqrt, hc_sq])
          have htw : ((Projectivization.mk F (eH P.1.rep).2 (hπW_ne P)).rep : H) =
              (t : F) • ((eH P.1.rep).2 : H) := congrArg Subtype.val ht.symm
          rw [← P.1.mk_rep, Projectivization.mk_eq_mk_iff']
          refine ⟨t, ?_⟩
          rw [htw, QuadraticMap.map_smul, smul_eq_mul, ← sq, hsqrt_mul, hc_eq]
          conv_lhs => rw [hc]
          rw [smul_add, smul_smul]
        right_inv := fun pw ↦ by
          obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F
            (sqrt (Q_H (pw.rep : H)) • v₀' + (pw.rep : H)) (hinv_ne pw.rep pw.rep_ne_zero)
          have hW_eq : (eH (Projectivization.mk F (sqrt (Q_H (pw.rep : H)) • v₀' + (pw.rep : H))
              (hinv_ne pw.rep pw.rep_ne_zero)).rep).2 = (u : F) • pw.rep := by
            rw [← hu, Units.smul_def, map_smul, ← heH_symm, eH.apply_symm_apply]; rfl
          change Projectivization.mk F (eH _).2 _ = pw
          conv_rhs => rw [← pw.mk_rep]
          rw [Projectivization.mk_eq_mk_iff']; exact ⟨u, hW_eq.symm⟩ }
    rw [← Nat.card_coe_set_eq T_H, Nat.card_congr eBij,
      Projectivization.card_of_finrank_two F W hW_dim, Nat.card_eq_fintype_card]

end PlaneSections

/-! ### 4. Main Theorem 5 (`main.tex` L698–702) -/

section MainTheorem

/-- **Theorem 5 (`main.tex` L698–702)**: every cyclic `[q ^ 2 + 1, 4, q ^ 2 - q]`
code over a finite field of characteristic `2` is obtained from an elliptic quadric in `PG(3, q)`
(hence is a `(q ^ 2 + 1)`-cap code, monomially equivalent to `pointSetCode QSet`, and for `q ≠ 2`
an ovoid code). -/
theorem cyclic_ovoid_ellipticQuadric {F : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] {C : LinearCode F (Fin (Fintype.card F ^ 2 + 1))}
    (hCyc : IsCyclicCode C) (hDim : Module.finrank F C = 4)
    (hDist : (C : Set (Fin (Fintype.card F ^ 2 + 1) → F)).hammingMinDist =
      Fintype.card F ^ 2 - Fintype.card F) :
    ∃ QSet : Set (ℙ F (Fin 4 → F)),
      IsEllipticQuadric F QSet ∧ IsKCap F (Fintype.card F ^ 2 + 1) QSet ∧
        IsPointSetCode C QSet ∧ IsMonomialEquivalent C (pointSetCode QSet) ∧
        (Fintype.card F ≠ 2 → IsOvoid F QSet ∧ IsOvoidCode C) := by
  let q := Fintype.card F; let n := q ^ 2 + 1
  obtain ⟨g, h, _, hh_mon, hgh, _, hC_rec, _, _, hh_deg⟩ :=
    exists_checkPoly_of_isCyclicCode hCyc
  rw [hDim] at hh_deg
  have hh_dvd : h ∣ X ^ n - 1 := ⟨g, by rw [← hgh, mul_comm]⟩
  have hh_irred : Irreducible h := irreducible_checkPoly_of_ovoid_params hh_mon hh_deg hh_dvd
  obtain ⟨K, E, _, _, _, _, _, _, _, _, hKF, hEK⟩ := exists_quartic_tower_char_two F
  have hEF : Module.finrank F E = 4 := finrank_tower_four F K E hKF hEK
  obtain ⟨γ, hγ_root⟩ := exists_root_of_irreducible_natDegree_four hEF hh_irred hh_deg
  have hγn : γ ^ n = 1 := by
    have haev : aeval γ (X ^ n - 1 : F[X]) = 0 := by
      obtain ⟨k, hk⟩ := hh_dvd; rw [hk, map_mul, hγ_root, zero_mul]
    simpa [sub_eq_zero] using haev
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega : 0 < _)
  let b : Module.Basis (Fin 4) F E := (Module.finBasis F E).reindex (finCongr hEF)
  let G : Matrix (Fin 4) (Fin n) F := basisEvalMatrix n b γ⁻¹
  obtain ⟨hG_rec, _, hli⟩ := generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_irred
    (Nat.add_one_ne_zero _) b hγn hh_mon hh_irred hγ_root hh_deg
  have hG : C.IsGeneratorMatrix G :=
    (LinearCode.isGeneratorMatrix_def C G).mpr (hG_rec.trans hC_rec.symm)
  obtain ⟨hcol, hinj, _, _, _⟩ := isKCap_of_ovoid_params (Fintype.card_fin n) hDim hDist hG hli
  let φ : Fin n → {u : E // u ∈ unitCircle K E} := fun j ↦
    ⟨γ⁻¹ ^ (j : ℕ), (mem_unitCircle_iff_pow_eq_one hKF hEK).mpr (by
      rw [← pow_mul, mul_comm (j : ℕ) n, pow_mul, inv_pow, hγn, inv_one, one_pow])⟩
  let ψ : {u : E // u ∈ unitCircle K E} → ℙ F (Fin 4 → F) := fun u ↦
    Projectivization.mapEquiv b.equivFun
      (Projectivization.mk F (u : E) (ne_zero_of_mem_unitCircle u.2))
  have hcomp : (fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)) = ψ ∘ φ := by
    funext j
    change Projectivization.mk F (G.col j) (hcol j) =
      Projectivization.mapEquiv b.equivFun (Projectivization.mk F (γ⁻¹ ^ (j : ℕ)) _)
    rw [Projectivization.mapEquiv_mk]; congr 1; ext r; simp [G]
  have hφ_inj : Function.Injective φ := Function.Injective.of_comp (f := ψ) (hcomp ▸ hinj)
  have : Fintype {u : E // u ∈ unitCircle K E} := Fintype.ofFinite _
  have hcard_uc : Fintype.card {u : E // u ∈ unitCircle K E} = n := by
    rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, ncard_unitCircle_eq hKF hEK]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [Fintype.card_fin, hcard_uc]⟩
  have hrange : Set.range (fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)) =
      unitCircleProj F K E b := by
    rw [hcomp, Set.range_comp, hφ_bij.surjective.range_eq, Set.image_univ, unitCircleProj_def]
    dsimp only [ψ]; exact Set.range_comp _ _
  have hPt : IsPointSetCode C (unitCircleProj F K E b) := by
    rw [← hrange]
    exact isPointSetCode_iff.mpr ⟨G, hG, hli, hcol,
      ⟨fun _ _ ↦ Set.mem_range_self _, fun _ _ _ _ h ↦ hinj h,
        fun _ ⟨j, hj⟩ ↦ ⟨j, Set.mem_univ j, hj⟩⟩⟩
  refine ⟨unitCircleProj F K E b, isEllipticQuadric_unitCircle_tower hKF hEK b,
    isKCap_unitCircle_tower hKF hEK b, hPt,
    isMonomialEquivalent_pointSetCode_of_isPointSetCode hPt, fun hq ↦ ?_⟩
  have hOv := isOvoid_unitCircle_tower hKF hEK b hq
  exact ⟨hOv, isOvoidCode_iff.mpr ⟨unitCircleProj F K E b, hOv, hPt⟩⟩

/-- Specialization of `cyclic_ovoid_ellipticQuadric` for `q ≠ 2` directly giving an ovoid
and an ovoid code. -/
theorem cyclic_ovoidCode_of_ne_two {F : Type*} [Field F] [Fintype F] [CharP F 2] [DecidableEq F]
    {C : LinearCode F (Fin (Fintype.card F ^ 2 + 1))} (hq : Fintype.card F ≠ 2)
    (hCyc : IsCyclicCode C) (hDim : Module.finrank F C = 4)
    (hDist : (C : Set (Fin (Fintype.card F ^ 2 + 1) → F)).hammingMinDist =
      Fintype.card F ^ 2 - Fintype.card F) :
    ∃ QSet : Set (ℙ F (Fin 4 → F)),
      IsEllipticQuadric F QSet ∧ IsOvoid F QSet ∧ IsPointSetCode C QSet ∧ IsOvoidCode C := by
  obtain ⟨QSet, hQ, _, hPt, _, hOv⟩ := cyclic_ovoid_ellipticQuadric hCyc hDim hDist
  exact ⟨QSet, hQ, (hOv hq).1, hPt, (hOv hq).2⟩

end MainTheorem

/-! ### 5. Forward Construction and Non-Vacuity Witnesses (`q = 2` and `q = 4`) -/

section ForwardAndWitnesses

private lemma forward_weights_of_ellipticQuadric {F ι : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] [Fintype ι] {C : LinearCode F ι} {QSet : Set (ℙ F (Fin 4 → F))}
    (hQ : IsEllipticQuadric F QSet) (hPt : IsPointSetCode C QSet) :
    (∀ c ∈ C, c ≠ 0 → hammingNorm c = Fintype.card F ^ 2 - Fintype.card F ∨
        hammingNorm c = Fintype.card F ^ 2) ∧
      (∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = Fintype.card F ^ 2 - Fintype.card F) ∧
      (∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = Fintype.card F ^ 2) ∧
      (C : Set (ι → F)).hammingMinDist = Fintype.card F ^ 2 - Fintype.card F := by
  have hQ_card : QSet.ncard = Fintype.card F ^ 2 + 1 := ncard_ellipticQuadric hQ
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq_le : Fintype.card F ≤ Fintype.card F ^ 2 := by nlinarith
  have hq4 : 4 ≤ Fintype.card F ^ 2 := by nlinarith
  have hall : ∀ c ∈ C, c ≠ 0 →
      hammingNorm c = Fintype.card F ^ 2 - Fintype.card F ∨
        hammingNorm c = Fintype.card F ^ 2 := fun c hc hc0 ↦ by
    obtain ⟨H, hH, hwt⟩ :=
      (forall_hammingNorm_of_isPointSetCode hPt (hammingNorm c)).mp ⟨c, hc, hc0, rfl⟩
    rcases plane_inter_ellipticQuadric_card hQ H (by omega) with h1 | hq1
    · right; rw [← hwt, hQ_card, h1]; omega
    · left; rw [← hwt, hQ_card, hq1]; omega
  have hex_min : ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = Fintype.card F ^ 2 - Fintype.card F := by
    obtain ⟨S₀, hS₀Q, hS₀_card⟩ := Set.exists_subset_card_eq (show 3 ≤ QSet.ncard by omega)
    obtain ⟨P₁, hP₁⟩ := (Set.ncard_pos (s := S₀)).mp (by omega)
    let S₁ := S₀ \ {P₁}
    have hP₁n : P₁ ∉ S₁ := fun h ↦ h.2 rfl
    have hS₁_card : S₁.ncard = 2 := (Set.ncard_sdiff_singleton_of_mem hP₁).trans (by rw [hS₀_card])
    obtain ⟨P₂, P₃, hP₂₃, hS₁_eq⟩ := Set.ncard_eq_two.mp hS₁_card
    have hP₂S₁ : P₂ ∈ S₁ := by rw [hS₁_eq]; exact Set.mem_insert _ _
    have hP₃S₁ : P₃ ∈ S₁ := by rw [hS₁_eq]; exact Set.mem_insert_of_mem _ rfl
    have hP₁₂ : P₁ ≠ P₂ := fun h ↦ hP₁n (h ▸ hP₂S₁)
    have hP₁₃ : P₁ ≠ P₃ := fun h ↦ hP₁n (h ▸ hP₃S₁)
    let L : Submodule F (Fin 4 → F) := (Projectivization.joinLine P₁ P₂).submodule
    have hL2 : Module.finrank F L = 2 :=
      Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hP₁₂
    have hP₁L : P₁.submodule ≤ L := (Submodule.mem_projectivization_iff_submodule_le L P₁).mp
      (by rw [Projectivization.Subspace.submodule.symm_apply_apply]
          exact Projectivization.mem_joinLine_left P₁ P₂)
    have hP₂L : P₂.submodule ≤ L := (Submodule.mem_projectivization_iff_submodule_le L P₂).mp
      (by rw [Projectivization.Subspace.submodule.symm_apply_apply]
          exact Projectivization.mem_joinLine_right P₁ P₂)
    have hcard3 : ({P₁, P₂, P₃} : Set (ℙ F (Fin 4 → F))).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hP₁₂, hP₁₃]), Set.ncard_pair hP₂₃]
    have hP₃_nL : ¬ P₃.submodule ≤ L := fun hle ↦ by
      have hcap := (isKCap_iff.mp (isKCap_ellipticQuadric hQ)).2 L hL2
      have hsub : ({P₁, P₂, P₃} : Set (ℙ F (Fin 4 → F))) ⊆
          {P : ℙ F (Fin 4 → F) | P ∈ QSet ∧ P.submodule ≤ L} := by
        rintro P (rfl | rfl | rfl)
        exacts [⟨hS₀Q hP₁, hP₁L⟩, ⟨hS₀Q hP₂S₁.1, hP₂L⟩, ⟨hS₀Q hP₃S₁.1, hle⟩]
      have hle2 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hcap; omega
    let H : Submodule F (Fin 4 → F) := L ⊔ P₃.submodule
    have hH3 : Module.finrank F H = 3 := by
      have hinf : L ⊓ P₃.submodule = ⊥ := by
        by_contra hne
        have hpos := Module.finrank_pos_iff (R := F).mpr (Submodule.nontrivial_iff_ne_bot.mpr hne)
        have hle1 : Module.finrank F ↥(L ⊓ P₃.submodule) ≤ 1 :=
          P₃.finrank_submodule ▸ Submodule.finrank_mono inf_le_right
        exact hP₃_nL ((Submodule.eq_of_le_of_finrank_eq (inf_le_right : L ⊓ P₃.submodule ≤ _)
          (by rw [P₃.finrank_submodule]; omega)) ▸ inf_le_left)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq L P₃.submodule
      rw [hinf, finrank_bot, add_zero, hL2, P₃.finrank_submodule] at hsum; exact hsum
    have hge3 : 3 ≤ {P : ℙ F (Fin 4 → F) | P ∈ QSet ∧ P.submodule ≤ H}.ncard := by
      have hsub : ({P₁, P₂, P₃} : Set (ℙ F (Fin 4 → F))) ⊆
          {P : ℙ F (Fin 4 → F) | P ∈ QSet ∧ P.submodule ≤ H} := by
        rintro P (rfl | rfl | rfl)
        exacts [⟨hS₀Q hP₁, le_sup_of_le_left hP₁L⟩,
          ⟨hS₀Q hP₂S₁.1, le_sup_of_le_left hP₂L⟩, ⟨hS₀Q hP₃S₁.1, le_sup_right⟩]
      exact hcard3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
    have hHq : {P : ℙ F (Fin 4 → F) | P ∈ QSet ∧ P.submodule ≤ H}.ncard = Fintype.card F + 1 := by
      rcases plane_inter_ellipticQuadric_card hQ H hH3 with h1 | hq1 <;> [omega; exact hq1]
    refine (forall_hammingNorm_of_isPointSetCode hPt _).mpr ⟨H, by omega, ?_⟩
    rw [hQ_card, hHq]; omega
  have hex_max : ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = Fintype.card F ^ 2 := by
    rcases (isEllipticQuadric_def F _).mp hQ with ⟨a, hirr, e, rfl⟩
    let Q : QuadraticForm F (Fin 4 → F) := (ellipticQuadForm F a).comp e.toLinearMap
    have hQ_eq : {P : ℙ F (Fin 4 → F) | ellipticQuadForm F a (e P.rep) = 0} =
        {P : ℙ F (Fin 4 → F) | Q P.rep = 0} := rfl
    have hpart := (ellipticQuadForm_isPartialOvoid hirr).image_mapEquiv_of_isSimilitudeWith
      (Q₂ := Q) (u := 1) (e := e.symm) (fun x ↦ by simp [Q])
    have himg : Projectivization.mapEquiv e.symm ''
        Projectivization.projectiveQuadric (ellipticQuadForm F a) =
        {P : ℙ F (Fin 4 → F) | Q P.rep = 0} := by
      ext P; rw [Set.mem_image_equiv]
      exact (Projectivization.mapEquiv_mem_projectiveQuadric_iff_of_isSimilitudeWith
        (Q₁ := ellipticQuadForm F a) (Q₂ := Q) (u := 1) (e := e.symm)
        (fun x ↦ by simp [Q]) ((Projectivization.mapEquiv e.symm).symm P)).symm.trans (by
          rw [(Projectivization.mapEquiv e.symm).apply_symm_apply,
            Projectivization.mem_projectiveQuadric_iff_rep, Set.mem_ofPred_eq])
    rw [himg] at hpart
    have hQ_card' : {P : ℙ F (Fin 4 → F) | Q P.rep = 0}.ncard = Fintype.card F ^ 2 + 1 := hQ_card
    obtain ⟨P, hPQ⟩ := (Set.ncard_pos (s := {P : ℙ F (Fin 4 → F) | Q P.rep = 0})).mp
      (by rw [hQ_card']; omega)
    let H : Submodule F (Fin 4 → F) := LinearMap.ker (Q.polarBilin P.rep)
    have hker : LinearMap.ker Q.polarBilin = ⊥ := ker_polarBilin_comp_eq_bot hirr e
    have hne0 : Q.polarBilin P.rep ≠ 0 := fun h0 ↦ P.rep_ne_zero <|
      (Submodule.mem_bot F).mp (hker ▸ LinearMap.mem_ker.mpr h0)
    have hH3 : Module.finrank F H = 3 := by
      have hrn := (Q.polarBilin P.rep).finrank_range_add_finrank_ker
      have hpos : 0 < Module.finrank F (LinearMap.range (Q.polarBilin P.rep)) :=
        Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr
          (LinearMap.range_eq_bot.not.mpr hne0))
      have hle := Submodule.finrank_le (LinearMap.range (Q.polarBilin P.rep))
      rw [Module.finrank_self] at hle
      rw [Module.finrank_fin_fun] at hrn
      change Module.finrank F (LinearMap.range (Q.polarBilin P.rep)) + Module.finrank F H = 4 at hrn
      omega
    have hH_eq : {R : ℙ F (Fin 4 → F) | R ∈ {P | Q P.rep = 0} ∧ R.submodule ≤ H} = {P} := by
      ext R; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun ⟨hRQ, hRH⟩ ↦ by_contra fun hne ↦ ?_, fun hR ↦ hR ▸ ⟨hPQ, ?_⟩⟩
      · rw [← TauCeti.rep_mem_iff_submodule_le, LinearMap.mem_ker,
          QuadraticMap.polarBilin_apply_apply] at hRH
        exact hpart.2 P hPQ R hRQ (Ne.symm hne)
          (Projectivization.arePolarOrthogonal_iff_rep.mpr hRH)
      · rw [← TauCeti.rep_mem_iff_submodule_le, LinearMap.mem_ker,
          QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, nsmul_eq_mul,
          Nat.cast_ofNat, CharTwo.two_eq_zero, zero_mul]
    refine (forall_hammingNorm_of_isPointSetCode hPt _).mpr ⟨H, by omega, ?_⟩
    rw [hQ_eq, hQ_card', hH_eq, Set.ncard_singleton]; omega
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by
    obtain ⟨c, hcC, hc0, _⟩ := hex_min; exact hc0 (by simpa [hbot] using hcC)
  have hmin : (C : Set (ι → F)).hammingMinDist = Fintype.card F ^ 2 - Fintype.card F := by
    obtain ⟨c₀, hc₀C, hc₀0, hc₀_wt⟩ := hex_min
    refine le_antisymm (hc₀_wt ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem hc₀C hc₀0)
      ((Set.le_hammingMinDist_iff_hammingNorm (fun h ↦ hC_ne
        (Submodule.toAddSubgroup_injective h))).mpr fun x hx hx0 ↦ ?_)
    rcases hall x hx hx0 with h1 | h2 <;> omega
  exact ⟨hall, hex_min, hex_max, hmin⟩

/-- **Forward construction**: for any char-`2` tower `E / K / F` (`[K : F] = [E : K] = 2`), any
generator `γ` of `unitCircleSubgroup K E`, and any `F`-basis `b` of `E`, the matrix
`basisEvalMatrix (q ^ 2 + 1) b ((γ : Eˣ) : E)⁻¹` generates a cyclic `[q ^ 2 + 1, 4, q ^ 2 - q]`
code whose nonzero codeword weights are `{q ^ 2 - q, q ^ 2}` and which is obtained from
`unitCircleProj F K E b` (an ovoid code when `q ≠ 2`). -/
theorem cyclic_ellipticQuadric_forward_code {F K E : Type*} [Field F] [Fintype F] [CharP F 2]
    [DecidableEq F] [Field K] [Finite K] [Algebra F K] [Field E] [Finite E] [Algebra F E]
    [Algebra K E] [IsScalarTower F K E] (hKF : Module.finrank F K = 2)
    (hEK : Module.finrank K E = 2) (b : Module.Basis (Fin 4) F E)
    {γ : unitCircleSubgroup K E} (hγ_gen : Subgroup.zpowers γ = ⊤) :
    let q := Fintype.card F
    let C : LinearCode F (Fin (q ^ 2 + 1)) :=
      (basisEvalMatrix (q ^ 2 + 1) b ((γ : Eˣ) : E)⁻¹).generatedBy
    IsCyclicCode C ∧ Module.finrank F C = 4 ∧
      (C : Set (Fin (q ^ 2 + 1) → F)).hammingMinDist = q ^ 2 - q ∧
      {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} = {q ^ 2 - q, q ^ 2} ∧
      IsEllipticQuadric F (unitCircleProj F K E b) ∧
      IsPointSetCode C (unitCircleProj F K E b) ∧
      (q ≠ 2 → IsOvoid F (unitCircleProj F K E b) ∧ IsOvoidCode C) := by
  classical
  let q := Fintype.card F; let n := q ^ 2 + 1
  let _ := Fintype.ofFinite K; let _ := Fintype.ofFinite E
  let g₀ : E := ((γ : Eˣ) : E)
  have hg₀n : g₀ ^ n = 1 :=
    (mem_unitCircle_iff_pow_eq_one hKF hEK).mp (mem_unitCircleSubgroup_iff_mem_unitCircle.mp γ.2)
  have hEF : Module.finrank F E = 4 := finrank_tower_four F K E hKF hEK
  have : Module.Finite F E := Module.finite_of_finrank_pos (by omega : 0 < _)
  have hg₀_int : IsIntegral F g₀ := Algebra.IsIntegral.isIntegral g₀
  let h : F[X] := minpoly F g₀
  have hh_mon : h.Monic := minpoly.monic hg₀_int
  have hh_irred : Irreducible h := minpoly.irreducible hg₀_int
  have hh_root : aeval g₀ h = 0 := minpoly.aeval F g₀
  have hh_dvd : h ∣ X ^ n - 1 := minpoly.dvd F g₀ (by simp [hg₀n])
  have hh_le : h.natDegree ≤ 4 := by
    rw [← IntermediateField.adjoin.finrank hg₀_int, ← hEF]
    exact Submodule.finrank_le (IntermediateField.adjoin F ({g₀} : Set E)).toSubmodule
  let fUC : unitCircleSubgroup K E → {u : E // u ∈ unitCircle K E} := fun u ↦
    ⟨((u : Eˣ) : E), mem_unitCircleSubgroup_iff_mem_unitCircle.mp u.2⟩
  have hfUC_bij : Function.Bijective fUC :=
    ⟨fun _ _ hab ↦ Subtype.ext (Units.ext (congrArg Subtype.val hab)),
      fun ⟨u, hu⟩ ↦ ⟨⟨Units.mk0 u (ne_zero_of_mem_unitCircle hu),
        mem_unitCircleSubgroup_iff_mem_unitCircle.mpr hu⟩, rfl⟩⟩
  have hcard_uc : Nat.card (unitCircleSubgroup K E) = n := by
    rw [Nat.card_congr (Equiv.ofBijective fUC hfUC_bij), Nat.card_coe_set_eq,
      ncard_unitCircle_eq hKF hEK]
  have hord : orderOf γ = n := by
    rw [← Nat.card_zpowers, hγ_gen, Nat.card_congr Subgroup.topEquiv.toEquiv, hcard_uc]
  have hg₀_ne1 : g₀ ≠ 1 := fun h1 ↦ by
    have hγ1 : γ = 1 := Subtype.ext (Units.ext h1)
    rw [hγ1, orderOf_one] at hord
    have hq2 : 2 ≤ q := Fintype.one_lt_card; have hq4 : 4 ≤ q ^ 2 := by nlinarith
    change 1 = q ^ 2 + 1 at hord; omega
  have hh_ne : h ≠ X - 1 := fun heq ↦ hg₀_ne1 <| by
    have h0 := hh_root; rw [heq, map_sub, aeval_X, map_one, sub_eq_zero] at h0; exact h0
  have hh_deg : h.natDegree = 4 :=
    (irred_dvd_X_pow_sq_add_one_eq_X_sub_one_or_deg_four hh_mon hh_irred hh_le hh_dvd).resolve_left
      hh_ne
  let G : Matrix (Fin 4) (Fin n) F := basisEvalMatrix n b g₀⁻¹
  let C : LinearCode F (Fin n) := G.generatedBy
  obtain ⟨hC_rec, _, hli⟩ := generatedBy_evalMatrix_eq_cyclicCodeOfGenPoly_of_irred
    (Nat.add_one_ne_zero _) b hg₀n hh_mon hh_irred hh_root hh_deg
  have hC_cyc : IsCyclicCode C := by
    change IsCyclicCode G.generatedBy; rw [hC_rec]; exact isCyclicCode_recursiveCode h
  have hC_dim : Module.finrank F C = 4 := by
    change Module.finrank F G.generatedBy = 4; rw [hC_rec, finrank_recursiveCode hh_dvd, hh_deg]
  have hcol : ∀ j : Fin n, G.col j ≠ 0 := fun j hj ↦ by
    have hpow0 : g₀⁻¹ ^ (j : ℕ) = 0 :=
      b.equivFun.injective (by ext r; simpa [G] using congrFun hj r)
    exact inv_ne_zero (Units.ne_zero (γ : Eˣ)) (eq_zero_of_pow_eq_zero hpow0)
  have hpow_bij : Function.Bijective (fun j : Fin n ↦ (γ⁻¹ ^ (j : ℕ) : unitCircleSubgroup K E)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j hij ↦ Fin.ext <| by
      have hord_inv : orderOf γ⁻¹ = n := by rw [orderOf_inv, hord]
      rcases le_total (i : ℕ) (j : ℕ) with hle | hle
      · have hmul : γ⁻¹ ^ (i : ℕ) * γ⁻¹ ^ ((j : ℕ) - (i : ℕ)) = γ⁻¹ ^ (i : ℕ) * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact hij.symm
        have hdvd := orderOf_dvd_of_pow_eq_one (mul_left_cancel hmul); rw [hord_inv] at hdvd
        have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega : (j : ℕ) - (i : ℕ) < n); omega
      · have hmul : γ⁻¹ ^ (j : ℕ) * γ⁻¹ ^ ((i : ℕ) - (j : ℕ)) = γ⁻¹ ^ (j : ℕ) * 1 := by
          rw [← pow_add, Nat.add_sub_of_le hle, mul_one]; exact hij
        have hdvd := orderOf_dvd_of_pow_eq_one (mul_left_cancel hmul); rw [hord_inv] at hdvd
        have := Nat.eq_zero_of_dvd_of_lt hdvd (by omega : (i : ℕ) - (j : ℕ) < n); omega,
      by rw [Fintype.card_fin, Fintype.card_eq_nat_card, hcard_uc]⟩
  let ψ : {u : E // u ∈ unitCircle K E} → ℙ F (Fin 4 → F) := fun u ↦
    Projectivization.mapEquiv b.equivFun
      (Projectivization.mk F (u : E) (ne_zero_of_mem_unitCircle u.2))
  have hψ_inj : Function.Injective ψ :=
    (Projectivization.mapEquiv b.equivFun).injective.comp (injective_mk_unitCircle hEK)
  have hcomp : (fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)) =
      ψ ∘ fUC ∘ (fun j : Fin n ↦ γ⁻¹ ^ (j : ℕ)) := by
    funext j
    change Projectivization.mk F (G.col j) (hcol j) =
      Projectivization.mapEquiv b.equivFun
        (Projectivization.mk F (((γ⁻¹ ^ (j : ℕ) : unitCircleSubgroup K E) : Eˣ) : E) _)
    rw [Projectivization.mapEquiv_mk]; congr 1; ext r; simp [G, g₀]
  have hbij : Set.BijOn (fun j : Fin n ↦ Projectivization.mk F (G.col j) (hcol j)) Set.univ
      (unitCircleProj F K E b) := by
    rw [unitCircleProj_def]
    refine ⟨fun j _ ↦ ?_, fun j₁ _ j₂ _ h ↦ ?_, fun P hP ↦ ?_⟩
    · change Projectivization.mk F (G.col j) (hcol j) ∈ _
      rw [congrFun hcomp j]; exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · dsimp only at h; rw [congrFun hcomp j₁, congrFun hcomp j₂] at h
      exact hpow_bij.injective (hfUC_bij.injective (hψ_inj h))
    · obtain ⟨_, ⟨u, rfl⟩, rfl⟩ := hP
      obtain ⟨u', hu'⟩ := hfUC_bij.surjective u; obtain ⟨j, hj⟩ := hpow_bij.surjective u'
      have hj' : γ⁻¹ ^ (j : ℕ) = u' := hj
      refine ⟨j, Set.mem_univ _, ?_⟩
      change Projectivization.mk F (G.col j) (hcol j) = _
      rw [congrFun hcomp j, Function.comp_apply, Function.comp_apply, hj', hu']
  have hPt : IsPointSetCode C (unitCircleProj F K E b) :=
    isPointSetCode_iff.mpr ⟨G, (LinearCode.isGeneratorMatrix_def C G).mpr rfl, hli, hcol, hbij⟩
  have hQ := isEllipticQuadric_unitCircle_tower hKF hEK b
  obtain ⟨hall, hex_min, hex_max, hmin⟩ := forward_weights_of_ellipticQuadric hQ hPt
  have hweights : {w : ℕ | ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = w} = {q ^ 2 - q, q ^ 2} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨c, hc, hc0, hw⟩ ↦ hw ▸ hall c hc hc0,
      fun hw ↦ hw.elim (fun h ↦ h ▸ hex_min) (fun h ↦ h ▸ hex_max)⟩
  refine ⟨hC_cyc, hC_dim, hmin, hweights, hQ, hPt, fun hq ↦ ?_⟩
  have hOv := isOvoid_unitCircle_tower hKF hEK b hq
  exact ⟨hOv, isOvoidCode_iff.mpr ⟨unitCircleProj F K E b, hOv, hPt⟩⟩

/-- Concrete `q = 2` non-vacuity witness: `singleParityCheckCode (ZMod 2) (Fin 5)` is a cyclic
`[5, 4, 2]` code over `ZMod 2`, instantiating `cyclic_ovoid_ellipticQuadric`. -/
theorem exists_cyclic_ovoid_witness_q2 :
    let C := singleParityCheckCode (ZMod 2) (Fin 5)
    IsCyclicCode C ∧ Module.finrank (ZMod 2) C = 4 ∧
      (C : Set (Fin 5 → ZMod 2)).hammingMinDist = 2 ∧
      ∃ QSet : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2)),
        IsEllipticQuadric (ZMod 2) QSet ∧ IsKCap (ZMod 2) 5 QSet ∧
          IsPointSetCode C QSet ∧ IsMonomialEquivalent C (pointSetCode QSet) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hCyc : IsCyclicCode (singleParityCheckCode (ZMod 2) (Fin 5)) :=
    isCyclicCode_singleParityCheckCode 5
  have hDim : Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 5)) = 4 := by
    rw [finrank_singleParityCheckCode, Fintype.card_fin]
  have hDist : (singleParityCheckCode (ZMod 2) (Fin 5) : Set (Fin 5 → ZMod 2)).hammingMinDist =
      2 := hammingMinDist_singleParityCheckCode (by simp)
  obtain ⟨QSet, hQ, hCap, hPt, hEq, _⟩ := cyclic_ovoid_ellipticQuadric hCyc hDim hDist
  exact ⟨hCyc, hDim, hDist, QSet, hQ, hCap, hPt, hEq⟩

/-- Concrete `q = 2` boundary counterexample showing why `q ≠ 2` is required for the ovoid-code
conclusion in `main.tex` L587 and Theorem `\label{ovoid}` (L628–632, `arXiv:2012.09399v1`): for
`F = ZMod 2` (`q = 2`), the cyclic `[5, 4, 2]` code `C := singleParityCheckCode (ZMod 2) (Fin 5)`
satisfies the parameter hypotheses of Theorem `\label{ovoid}` and is obtained from an elliptic
quadric (`5`-cap) in `PG(3, 2)`, yet `¬ IsOvoidCode C` because `main.tex` L551–552 defines
ovoids strictly for `q ≠ 2`. -/
theorem not_isOvoidCode_q2_witness :
    let C := singleParityCheckCode (ZMod 2) (Fin 5)
    Fintype.card (ZMod 2) = 2 ∧
      Fintype.card (Fin 5) = Fintype.card (ZMod 2) ^ 2 + 1 ∧
      IsCyclicCode C ∧ Module.finrank (ZMod 2) C = 4 ∧
      (C : Set (Fin 5 → ZMod 2)).hammingMinDist =
        Fintype.card (ZMod 2) ^ 2 - Fintype.card (ZMod 2) ∧
      (∃ QSet : Set (ℙ (ZMod 2) (Fin 4 → ZMod 2)),
        IsEllipticQuadric (ZMod 2) QSet ∧ IsKCap (ZMod 2) 5 QSet ∧
          IsPointSetCode C QSet) ∧
      ¬ IsOvoidCode C := by
  obtain ⟨hCyc, hDim, hDist, QSet, hQ, hCap, hPt, _⟩ := exists_cyclic_ovoid_witness_q2
  refine ⟨ZMod.card 2, by rw [ZMod.card, Fintype.card_fin]; norm_num, hCyc, hDim,
    by rw [hDist, ZMod.card]; norm_num, ⟨QSet, hQ, hCap, hPt⟩, fun hOvCode ↦ ?_⟩
  obtain ⟨O, hOv, _⟩ := isOvoidCode_iff.mp hOvCode
  exact (isOvoid_iff.mp hOv).1 (ZMod.card 2)

/-- Concrete `q = 4` non-vacuity witness: over `GaloisField 2 2`,
`cyclic_ellipticQuadric_forward_code` produces a cyclic `[17, 4, 12]` ovoid code satisfying all
hypotheses of `cyclic_ovoidCode_of_ne_two`. -/
theorem exists_cyclic_ovoid_witness_q4 (h2 : Fact (Nat.Prime 2)) [Fintype (GaloisField 2 2)]
    [DecidableEq (GaloisField 2 2)] :
    ∃ C : LinearCode (GaloisField 2 2) (Fin (Fintype.card (GaloisField 2 2) ^ 2 + 1)),
      Fintype.card (GaloisField 2 2) = 4 ∧
      Fintype.card (GaloisField 2 2) ^ 2 + 1 = 17 ∧
      Fintype.card (GaloisField 2 2) ^ 2 - Fintype.card (GaloisField 2 2) = 12 ∧
      IsCyclicCode C ∧ Module.finrank (GaloisField 2 2) C = 4 ∧
      (C : Set (Fin (Fintype.card (GaloisField 2 2) ^ 2 + 1) → GaloisField 2 2)).hammingMinDist =
        12 ∧
      IsOvoidCode C ∧
      ∃ QSet : Set (ℙ (GaloisField 2 2) (Fin 4 → GaloisField 2 2)),
        IsEllipticQuadric (GaloisField 2 2) QSet ∧
        IsOvoid (GaloisField 2 2) QSet ∧ IsPointSetCode C QSet := by
  have hcard4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]; norm_num
  obtain ⟨K, E, _, _, _, _, _, _, _, _, hKF, hEK⟩ :=
    exists_quartic_tower_char_two (GaloisField 2 2)
  have hEF : Module.finrank (GaloisField 2 2) E = 4 :=
    finrank_tower_four (GaloisField 2 2) K E hKF hEK
  have : Module.Finite (GaloisField 2 2) E := Module.finite_of_finrank_pos (by omega : 0 < _)
  let b : Module.Basis (Fin 4) (GaloisField 2 2) E :=
    (Module.finBasis (GaloisField 2 2) E).reindex (finCongr hEF)
  have hcyc : IsCyclic (unitCircleSubgroup K E) := isCyclic_unitCircleSubgroup
  obtain ⟨γ, hγ⟩ := hcyc.exists_generator
  have hγ_gen : Subgroup.zpowers γ = ⊤ := Subgroup.ext fun x ↦ iff_of_true (hγ x) trivial
  obtain ⟨hC_cyc, hC_dim, hC_dist, _, hQ, hPt, hOv⟩ :=
    cyclic_ellipticQuadric_forward_code hKF hEK b hγ_gen
  have hne2 : Fintype.card (GaloisField 2 2) ≠ 2 := by rw [hcard4]; decide
  obtain ⟨hOvoid, hOvoidCode⟩ := hOv hne2
  refine ⟨_, hcard4, by rw [hcard4]; norm_num, by rw [hcard4]; norm_num, hC_cyc, hC_dim,
    by rw [hC_dist, hcard4]; norm_num, hOvoidCode, unitCircleProj (GaloisField 2 2) K E b,
    hQ, hOvoid, hPt⟩

end ForwardAndWitnesses

end Papers.arxiv_2012_09399

end
