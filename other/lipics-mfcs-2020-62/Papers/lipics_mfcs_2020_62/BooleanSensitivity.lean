module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sophie Laplante, Reza Naserasr, and Anupa
   Sunny, "Sensitivity Lower Bounds from Linear Dependencies", lipics-mfcs-2020-62, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2020.62. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Computability.QueryComplexity.Measures
public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Degree
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import Papers.lipics_mfcs_2020_62.LinearDependencies
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Foundations.BooleanAnalysis.Symmetrization
import CslibFrontier.Foundations.Data.BitString.Parity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boolean Sensitivity, Degree Bounds, and the Sensitivity Conjecture

This module formalizes Sections 2.2, 2.3, 3, and 5.2 of Sophie Laplante, Reza Naserasr, and Anupa
Sunny, *Sensitivity Lower Bounds from Linear Dependencies* (LIPIcs MFCS 2020,
`lipics-mfcs-2020-62`, DOI: `10.4230/LIPIcs.MFCS.2020.62`). Section 5.3 (Chakraborty's
function) is formalized in `Papers.lipics_mfcs_2020_62.Chakraborty`.

## Main definitions

- `Papers.lipics_mfcs_2020_62.IsParityBalanced`: Definition 5 (parity-balanced Boolean function).
- `Papers.lipics_mfcs_2020_62.multilinearIndicator`,
  `Papers.lipics_mfcs_2020_62.multilinearPoly`: `P_v` and `P_f` of Section 2.3.

## Main results

- `Papers.lipics_mfcs_2020_62.yao_shi_iff`: full-degree characterization via parity balance
  (`deg(f) = n ↔ ¬ IsParityBalanced f` for `1 ≤ n`).
- `Papers.lipics_mfcs_2020_62.theorem7_blockSensitivity_le_degree_sq`: Theorem 7 (Tal's bound
  `bs(f) ≤ deg(f)²`).
- `Papers.lipics_mfcs_2020_62.problem6_blockSensitivity_le_sensitivity_pow_four`: Problem 6
  (`bs(f) ≤ s(f)⁴`).
- `Papers.lipics_mfcs_2020_62.theorem8_gotsman_linial`: Theorem 8 (Gotsman–Linial).
- `Papers.lipics_mfcs_2020_62.corollary4_degree_le_sensitivityFor_mul` and
  `Papers.lipics_mfcs_2020_62.corollary4_adjacent_pair`: Corollary 4 and its adjacent-pair
  strengthening.
- `Papers.lipics_mfcs_2020_62.corollary20_blockSensitivity_le_sensitivityFor_sq`: Corollary 20.
-/

public section

namespace Papers.lipics_mfcs_2020_62

open Cslib Cslib.BitString Cslib.QueryComplexity Finset SimpleGraph

private theorem flipBit_eq_update {n : ℕ} (x : BitString n) (i : Fin n) :
    flipBit x i = Function.update x i (!x i) := by
  funext k
  by_cases h : k = i
  · subst h; simp
  · rw [flipBit_apply_of_ne x h, Function.update_of_ne h]

/-! ### Sections 2.2–2.3: Multilinear representation, Definition 5, and Yao–Shi -/

/-- The indicator polynomial `P_v(x) = ∏_{i : v_i = 1} x_i ∏_{j : v_j = 0} (1 - x_j)`
of Section 2.3. -/
def multilinearIndicator {n : ℕ} (v : BitString n) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, if v i = true then x i else 1 - x i

/-- On `{0, 1}ⁿ`, `P_v(u)` equals `1` if `u = v` and `0` otherwise. -/
theorem multilinearIndicator_eval_bitVal {n : ℕ} (v u : BitString n) :
    multilinearIndicator v (fun i => bitVal ℝ (u i)) = if u = v then 1 else 0 := by
  by_cases huv : u = v
  · subst huv
    simp only [ite_true, multilinearIndicator]
    exact prod_eq_one fun i _ => by cases u i <;> simp
  · simp only [huv, ite_false, multilinearIndicator]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp huv
    refine prod_eq_zero (mem_univ i) ?_
    cases hu : u i <;> cases hv : v i <;> simp_all

/-- The multilinear polynomial `P_f(x) = ∑_{v : f(v) = 1} P_v(x)` representing `f`
(Section 2.3). -/
def multilinearPoly {n : ℕ} (f : BooleanFunction n) (x : Fin n → ℝ) : ℝ :=
  ∑ v ∈ univ.filter (fun v => f v = true), multilinearIndicator v x

/-- `P_f` agrees with `f` (read in `{0, 1}`) on all of `{0, 1}ⁿ`. -/
theorem multilinearPoly_eval_bitVal {n : ℕ} (f : BooleanFunction n) (u : BitString n) :
    multilinearPoly f (fun i => bitVal ℝ (u i)) = bitVal ℝ (f u) := by
  rw [multilinearPoly]
  simp only [multilinearIndicator_eval_bitVal]
  by_cases hfu : f u = true
  · rw [sum_eq_single u]
    · simp [hfu]
    · intro v _ hvu
      simp [Ne.symm hvu]
    · intro hnot
      exact (hnot (mem_filter.mpr ⟨mem_univ u, hfu⟩)).elim
  · have hzero : ∀ v ∈ univ.filter (fun v => f v = true), (if u = v then (1 : ℝ) else 0) = 0 := by
      intro v hv
      have hne : u ≠ v := fun h => hfu (h ▸ (mem_filter.mp hv).2)
      simp [hne]
    rw [sum_eq_zero hzero]
    have hbf : f u = false := Bool.eq_false_iff.mpr hfu
    simp [hbf]

/-- **Definition 5**: A Boolean function `f` is parity-balanced if the number of even-parity
inputs where `f` evaluates to `true` equals the number of odd-parity inputs where `f` evaluates
to `true`. -/
def IsParityBalanced {n : ℕ} (f : BooleanFunction n) : Prop :=
  #(univ.filter fun x => f x = true ∧ parity n x = false) =
    #(univ.filter fun x => f x = true ∧ parity n x = true)

private theorem fourierCoeff_bitVal_univ_eq {n : ℕ} (f : BooleanFunction n) :
    fourierCoeff (fun x => bitVal ℝ (f x)) univ =
      ((#(univ.filter fun x => f x = true ∧ parity n x = false) : ℝ) -
        (#(univ.filter fun x => f x = true ∧ parity n x = true) : ℝ)) / 2 ^ n := by
  rw [fourierCoeff_eq_sum, Fintype.card_fin]
  congr 1
  let sE := univ.filter fun x : BitString n => f x = true ∧ parity n x = false
  let sO := univ.filter fun x : BitString n => f x = true ∧ parity n x = true
  have hchi : ∀ x : BitString n, chi ℝ univ x = (-1 : ℝ) ^ (parity n x).toNat := fun x =>
    chi_eq_neg_one_pow_parityOn univ x
  have hsplit : ∑ x : BitString n, bitVal ℝ (f x) * chi ℝ univ x =
      ∑ x ∈ sE ∪ sO, bitVal ℝ (f x) * chi ℝ univ x := by
    rw [← sum_filter_of_ne (p := fun x => f x = true)]
    · refine sum_congr ?_ fun _ _ => rfl
      ext x
      simp only [sE, sO, mem_union, mem_filter, mem_univ, true_and]
      cases parity n x <;> simp
    · intro x _ hnz
      by_contra hnot
      apply hnz
      have hf : f x = false := Bool.eq_false_iff.mpr hnot
      simp [hf]
  have hdisj : Disjoint sE sO := by
    rw [Finset.disjoint_left]
    intro x hxE hxO
    simp only [sE, sO, mem_filter, mem_univ, true_and] at hxE hxO
    simp_all
  rw [hsplit, sum_union hdisj]
  have hE : ∑ x ∈ sE, bitVal ℝ (f x) * chi ℝ univ x = (#sE : ℝ) := by
    calc ∑ x ∈ sE, bitVal ℝ (f x) * chi ℝ univ x
        = ∑ _x ∈ sE, (1 : ℝ) := by
          refine sum_congr rfl fun x hx => ?_
          simp only [sE, mem_filter, mem_univ, true_and] at hx
          rw [hx.1, bitVal_true, hchi, hx.2]
          norm_num
      _ = (#sE : ℝ) := by simp
  have hO : ∑ x ∈ sO, bitVal ℝ (f x) * chi ℝ univ x = -(#sO : ℝ) := by
    calc ∑ x ∈ sO, bitVal ℝ (f x) * chi ℝ univ x
        = ∑ _x ∈ sO, (-1 : ℝ) := by
          refine sum_congr rfl fun x hx => ?_
          simp only [sO, mem_filter, mem_univ, true_and] at hx
          rw [hx.1, bitVal_true, hchi, hx.2]
          norm_num
      _ = -(#sO : ℝ) := by simp
  rw [hE, hO, sub_eq_add_neg]

private theorem fourierCoeff_signVal_univ_ne_zero_iff_degree_eq {n : ℕ} (hn : 1 ≤ n)
    (f : BooleanFunction n) :
    fourierCoeff (fun x => signVal (f x)) univ ≠ 0 ↔ degree f = n := by
  constructor
  · intro hne
    have hle := card_le_degree_of_fourierCoeff_ne_zero hne
    rw [card_univ, Fintype.card_fin] at hle
    exact le_antisymm (degree_le_card f) hle
  · intro hdeg
    have hpos : BitString.totalDegree (fun x => signVal (f x)) ≠ 0 := by
      rw [← degree_eq_totalDegree_signVal, hdeg]
      omega
    obtain ⟨S, hScard, hne⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hpos
    rw [← degree_eq_totalDegree_signVal, hdeg] at hScard
    have hS : S = univ := eq_univ_of_card S (by simpa [Fintype.card_fin] using hScard)
    rwa [← hS]

/-- **Yao–Shi lemma (`1 ≤ n`)**: For `1 ≤ n`, `deg(f) = n` if and only if `f` is not
parity-balanced. -/
theorem yao_shi_iff {n : ℕ} (hn : 1 ≤ n) (f : BooleanFunction n) :
    degree f = n ↔ ¬ IsParityBalanced f := by
  have huniv_ne : (univ : Finset (Fin n)) ≠ ∅ :=
    nonempty_iff_ne_empty.mp ⟨⟨0, hn⟩, mem_univ _⟩
  have hrel : fourierCoeff (fun x => signVal (f x)) univ =
      (-2 : ℝ) * fourierCoeff (fun x => bitVal ℝ (f x)) univ := by
    have hfun : (fun x => signVal (f x)) =
        fun x => (1 : ℝ) - 2 * bitVal ℝ (f x) := funext fun x => by
      simp [signVal_eq_one_sub_two_mul_bitVal]
    rw [hfun, fourierCoeff_sub, fourierCoeff_const, fourierCoeff_const_mul]
    simp [huniv_ne]
  rw [← fourierCoeff_signVal_univ_ne_zero_iff_degree_eq hn, hrel, mul_ne_zero_iff,
    and_iff_right (by norm_num), fourierCoeff_bitVal_univ_eq, div_ne_zero_iff,
    and_iff_left (pow_ne_zero _ two_ne_zero), sub_ne_zero]
  exact not_congr ⟨fun h => Nat.cast_injective h, fun h => by rw [h]⟩

/-- For any `n : ℕ` (including `n = 0`), if `f` is not parity-balanced then `deg(f) = n`. -/
theorem degree_eq_card_of_not_isParityBalanced {n : ℕ} {f : BooleanFunction n}
    (h : ¬ IsParityBalanced f) : degree f = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.le_zero.mp (degree_le_card f)
  · exact (yao_shi_iff hn f).mpr h

/-! ### Section 3: Theorem 7 (Tal), Problem 6, and Theorem 8 (Gotsman–Linial) -/

private theorem comp_mem_lowDegree_mul {ι κ : Type*}
    {D E : ℕ} {p : (ι → Bool) → ℝ} (hp : p ∈ lowDegree ℝ ι D)
    {φ : (κ → Bool) → (ι → Bool)}
    (hφ : ∀ i : ι, (fun z => bitVal ℝ (φ z i)) ∈ lowDegree ℝ κ E) :
    (fun z => p (φ z)) ∈ lowDegree ℝ κ (D * E) := by
  rw [lowDegree] at hp
  induction hp using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨S, hS, rfl⟩ := hq
    have hfun : (fun z => monomial ℝ S (φ z)) =
        ∏ i ∈ S, (fun z => bitVal ℝ (φ z i)) := by
      funext z
      simp [monomial, Finset.prod_apply]
    rw [hfun]
    exact lowDegree_mono (Nat.mul_le_mul_right E hS)
      (prod_mem_lowDegree S fun i _ => hφ i)
  | zero => exact Submodule.zero_mem _
  | add f₁ f₂ _ _ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂
  | smul r f₁ _ ih => exact Submodule.smul_mem _ r ih

private def signedCopy {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n) (b : Bool) :
    BooleanFunction n :=
  fun z => Bool.xor (f z) (Bool.xor (f x₀) b)

private theorem signedCopy_self {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n) (b : Bool) :
    signedCopy f x₀ b x₀ = b := by
  simp [signedCopy]

private theorem signedCopy_ne_of_ne {n : ℕ} (f : BooleanFunction n) (x₀ z : BitString n) (b : Bool)
    (h : f z ≠ f x₀) : signedCopy f x₀ b z = !b := by
  simp only [signedCopy]
  cases hf : f z <;> cases hx : f x₀ <;> cases b <;> simp_all

private theorem signedCopy_mem_lowDegree {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n)
    (b : Bool) :
    (fun z => bitVal ℝ (signedCopy f x₀ b z)) ∈ lowDegree ℝ (Fin n) (degree f) := by
  have hf : (fun z => bitVal ℝ (f z)) ∈ lowDegree ℝ (Fin n) (degree f) :=
    degree_le_iff_mem_lowDegree.mp le_rfl
  by_cases h : (f x₀ ^^ b) = true
  · have heq : (fun z => bitVal ℝ (signedCopy f x₀ b z)) = 1 - fun z => bitVal ℝ (f z) := by
      funext z
      simp only [signedCopy, h, Bool.xor_true, Pi.sub_apply, Pi.one_apply, bitVal_not]
    rw [heq]
    exact one_sub_mem_lowDegree hf
  · have hfalse : (f x₀ ^^ b) = false := Bool.eq_false_iff.mpr h
    have heq : (fun z => bitVal ℝ (signedCopy f x₀ b z)) = fun z => bitVal ℝ (f z) := by
      funext z
      simp [signedCopy, hfalse]
    rwa [heq]

private def iterBase {n : ℕ} (x₀ : BitString n) : (m : ℕ) → BitString (n ^ m)
  | 0 => fun _ => false
  | _ + 1 => fun k => x₀ (finProdFinEquiv.symm k).2

private def iterFn {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n) :
    (m : ℕ) → BooleanFunction (n ^ m)
  | 0 => fun x => x ⟨0, by simp⟩
  | m + 1 => fun z =>
    iterFn f x₀ m fun i =>
      signedCopy f x₀ (iterBase x₀ m i) (fun j => z (finProdFinEquiv (i, j)))

private def iterFamilies {n : ℕ} (F : Finset (Block n)) : (m : ℕ) → Finset (Block (n ^ m))
  | 0 => {univ}
  | m + 1 => (iterFamilies F m ×ˢ F).image
      (fun p => (p.1 ×ˢ p.2).map finProdFinEquiv.toEmbedding)

private theorem iterFn_degree_le {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n) (m : ℕ) :
    degree (iterFn f x₀ m) ≤ degree f ^ m := by
  induction m with
  | zero =>
    rw [degree_le_iff_mem_lowDegree]
    have hmem : (fun x : BitString (n ^ 0) => bitVal ℝ (iterFn f x₀ 0 x)) ∈
        lowDegree ℝ (Fin (n ^ 0)) 1 := by
      simpa [iterFn] using bitVal_mem_lowDegree (R := ℝ) (⟨0, by simp⟩ : Fin (n ^ 0))
    simpa [pow_zero] using hmem
  | succ m ih =>
    rw [degree_le_iff_mem_lowDegree, pow_succ (degree f) m]
    have hm : (fun y => bitVal ℝ (iterFn f x₀ m y)) ∈ lowDegree ℝ (Fin (n ^ m)) (degree f ^ m) :=
      degree_le_iff_mem_lowDegree.mp ih
    refine comp_mem_lowDegree_mul hm fun i => ?_
    refine BitString.comp_mem_lowDegree (φ := fun z j => z (finProdFinEquiv (i, j)))
      (fun j => bitVal_mem_lowDegree _) (signedCopy_mem_lowDegree f x₀ (iterBase x₀ m i))

private theorem iterFamilies_sensitive_and_card {n : ℕ} (f : BooleanFunction n) (x₀ : BitString n)
    (F : Finset (Block n)) (hF : IsSensitiveFamily f x₀ F) (m : ℕ) :
    IsSensitiveFamily (iterFn f x₀ m) (iterBase x₀ m) (iterFamilies F m) ∧
      #(iterFamilies F m) = (#F) ^ m := by
  induction m with
  | zero =>
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro B hB
      simp only [iterFamilies, mem_singleton] at hB
      subst hB
      change iterFn f x₀ 0 (flipBlock univ (iterBase x₀ 0)) ≠ iterFn f x₀ 0 (iterBase x₀ 0)
      simp only [iterFn, flipBlock_apply_of_mem (mem_univ _), iterBase]
      decide
    · intro P hP Q hQ hPQ
      simp only [iterFamilies, mem_coe, mem_singleton] at hP hQ
      exact (hPQ (hP.trans hQ.symm)).elim
    · rw [iterFamilies, card_singleton, pow_zero]
  | succ m ih =>
    obtain ⟨ihFam, ihCard⟩ := ih
    have hdisj : ∀ p₁ ∈ iterFamilies F m ×ˢ F, ∀ p₂ ∈ iterFamilies F m ×ˢ F, p₁ ≠ p₂ →
        Disjoint ((p₁.1 ×ˢ p₁.2).map finProdFinEquiv.toEmbedding)
          ((p₂.1 ×ˢ p₂.2).map finProdFinEquiv.toEmbedding) := by
      rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hne
      rw [mem_product] at h₁ h₂
      rw [Finset.disjoint_left]
      intro k hk₁ hk₂
      simp only [mem_map, Equiv.toEmbedding_apply, Prod.exists, mem_product] at hk₁ hk₂
      rcases hk₁ with ⟨i₁, j₁, ⟨hi₁, hj₁⟩, hk₁eq⟩
      rcases hk₂ with ⟨i₂, j₂, ⟨hi₂, hj₂⟩, hk₂eq⟩
      have heq := finProdFinEquiv.injective (hk₁eq.trans hk₂eq.symm)
      rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
      by_cases hA : A₁ = A₂
      · subst hA
        have hB : B₁ ≠ B₂ := fun h => hne (by rw [h])
        exact Finset.disjoint_left.mp (hF.2 h₁.2 h₂.2 hB) hj₁ hj₂
      · exact Finset.disjoint_left.mp (ihFam.2 h₁.1 h₂.1 hA) hi₁ hi₂
    have hnonempty : ∀ B ∈ F, B.Nonempty := fun B hB =>
      Finset.nonempty_iff_ne_empty.mpr fun h0 => hF.1 B hB (by simp [h0])
    have hnonempty_iter : ∀ A ∈ iterFamilies F m, A.Nonempty := fun A hA =>
      Finset.nonempty_iff_ne_empty.mpr fun h0 => ihFam.1 A hA (by simp [h0])
    have hinj : Set.InjOn (fun p : Block (n ^ m) × Block n =>
        ((p.1 ×ˢ p.2).map finProdFinEquiv.toEmbedding : Block (n ^ (m + 1))))
        (↑(iterFamilies F m ×ˢ F) : Set (Block (n ^ m) × Block n)) := by
      rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hmap
      rw [mem_coe, mem_product] at h₁ h₂
      by_contra hne
      have hd := hdisj _ (mem_product.mpr h₁) _ (mem_product.mpr h₂) hne
      have hmap' : (A₁ ×ˢ B₁).map finProdFinEquiv.toEmbedding =
          (A₂ ×ˢ B₂).map finProdFinEquiv.toEmbedding := hmap
      rw [hmap', disjoint_self] at hd
      obtain ⟨i, hi⟩ := hnonempty_iter A₁ h₁.1
      obtain ⟨j, hj⟩ := hnonempty B₁ h₁.2
      have hmem : finProdFinEquiv (i, j) ∈ (A₂ ×ˢ B₂).map finProdFinEquiv.toEmbedding := by
        rw [← hmap']
        exact mem_map.mpr ⟨(i, j), mem_product.mpr ⟨hi, hj⟩, rfl⟩
      rw [hd] at hmem
      simp at hmem
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro C hC
      simp only [iterFamilies, mem_image, mem_product, Prod.exists] at hC
      rcases hC with ⟨A, B, ⟨hA, hB⟩, rfl⟩
      have hinner : ∀ i : Fin (n ^ m),
          signedCopy f x₀ (iterBase x₀ m i)
            (fun j => flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
              (iterBase x₀ (m + 1)) (finProdFinEquiv (i, j))) =
          flipBlock A (iterBase x₀ m) i := by
        intro i
        by_cases hiA : i ∈ A
        · have hvec : (fun j : Fin n =>
              flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                (iterBase x₀ (m + 1)) (finProdFinEquiv (i, j))) = flipBlock B x₀ := by
            funext j
            by_cases hjB : j ∈ B
            · have hmem : finProdFinEquiv (i, j) ∈ (A ×ˢ B).map finProdFinEquiv.toEmbedding :=
                mem_map.mpr ⟨(i, j), mem_product.mpr ⟨hiA, hjB⟩, rfl⟩
              have hfl : flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                  (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) =
                  !(iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) :=
                flipBlock_apply_of_mem hmem
              rw [hfl, flipBlock_apply_of_mem hjB, iterBase]
              simp
            · have hmem : finProdFinEquiv (i, j) ∉ (A ×ˢ B).map finProdFinEquiv.toEmbedding := by
                intro h
                simp only [mem_map, Equiv.toEmbedding_apply, Prod.exists, mem_product] at h
                rcases h with ⟨i', j', ⟨_, hj'⟩, heq⟩
                rcases Prod.ext_iff.mp (finProdFinEquiv.injective heq) with ⟨_, rfl⟩
                exact hjB hj'
              have hfl : flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                  (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) =
                  (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) :=
                flipBlock_apply_of_notMem hmem
              rw [hfl, flipBlock_apply_of_notMem hjB, iterBase]
              simp
          rw [hvec, signedCopy_ne_of_ne f x₀ (flipBlock B x₀) (iterBase x₀ m i) (hF.1 B hB),
            flipBlock_apply_of_mem hiA]
        · have hvec : (fun j : Fin n =>
              flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                (iterBase x₀ (m + 1)) (finProdFinEquiv (i, j))) = x₀ := by
            funext j
            have hmem : finProdFinEquiv (i, j) ∉ (A ×ˢ B).map finProdFinEquiv.toEmbedding := by
              intro h
              simp only [mem_map, Equiv.toEmbedding_apply, Prod.exists, mem_product] at h
              rcases h with ⟨i', j', ⟨hi', _⟩, heq⟩
              rcases Prod.ext_iff.mp (finProdFinEquiv.injective heq) with ⟨rfl, _⟩
              exact hiA hi'
            have hfl : flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding)
                (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) =
                (iterBase x₀ (m + 1) : BitString (n ^ m * n)) (finProdFinEquiv (i, j)) :=
              flipBlock_apply_of_notMem hmem
            rw [hfl, iterBase]
            simp
          rw [hvec, signedCopy_self, flipBlock_apply_of_notMem hiA]
      have hlhs : iterFn f x₀ (m + 1)
          (flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding) (iterBase x₀ (m + 1))) =
          iterFn f x₀ m (flipBlock A (iterBase x₀ m)) := by
        simp only [iterFn]
        congr 1
        funext i
        exact hinner i
      have hrhs : iterFn f x₀ (m + 1) (iterBase x₀ (m + 1)) = iterFn f x₀ m (iterBase x₀ m) := by
        simp only [iterFn]
        congr 1
        funext i
        have hvec : (fun j : Fin n => iterBase x₀ (m + 1) (finProdFinEquiv (i, j))) = x₀ := by
          funext j; simp [iterBase]
        rw [hvec, signedCopy_self]
      change iterFn f x₀ (m + 1)
          (flipBlock ((A ×ˢ B).map finProdFinEquiv.toEmbedding) (iterBase x₀ (m + 1))) ≠
          iterFn f x₀ (m + 1) (iterBase x₀ (m + 1))
      rw [hlhs, hrhs]
      exact ihFam.1 A hA
    · intro P₁ hP₁ P₂ hP₂ hne
      simp only [iterFamilies, mem_coe, mem_image] at hP₁ hP₂
      rcases hP₁ with ⟨p₁, hp₁, rfl⟩
      rcases hP₂ with ⟨p₂, hp₂, rfl⟩
      exact hdisj p₁ hp₁ p₂ hp₂ (fun h => hne (by rw [h]))
    · rw [iterFamilies, card_image_of_injOn hinj, card_product, ihCard, pow_succ]

/-- **Theorem 7 (Nisan–Szegedy, Tal [16])**: For every Boolean function `f`,
`bs(f) ≤ deg(f)²`. -/
theorem theorem7_blockSensitivity_le_degree_sq {n : ℕ} (f : BooleanFunction n) :
    blockSensitivity f ≤ degree f ^ 2 := by
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup univ univ_nonempty (blockSensitivityAt f)
  obtain ⟨F, hF, hFcard⟩ := exists_mem_eq_sup (sensitiveFamilies f x₀)
    ⟨∅, mem_sensitiveFamilies.mpr ⟨by simp, by simp⟩⟩ card
  rw [mem_sensitiveFamilies] at hF
  have hbs_eq : #F = blockSensitivity f := by
    have hbs_def : blockSensitivity f = univ.sup (blockSensitivityAt f) := rfl
    have hbsAt_def : blockSensitivityAt f x₀ = (sensitiveFamilies f x₀).sup card := rfl
    rw [hbs_def, hx₀, hbsAt_def, hFcard]
  have hpow : ∀ m : ℕ, (blockSensitivity f : ℝ) ^ m ≤ 2 * ((degree f : ℝ) ^ 2) ^ m := by
    intro m
    obtain ⟨hFam, hcard⟩ := iterFamilies_sensitive_and_card f x₀ F hF m
    have hns := blockSensitivity_le_two_mul_degree_sq (iterFn f x₀ m)
    have hbs_le : blockSensitivity f ^ m ≤ 2 * (degree f ^ 2) ^ m := by
      calc blockSensitivity f ^ m
          = #(iterFamilies F m) := by rw [← hbs_eq, hcard]
        _ ≤ blockSensitivity (iterFn f x₀ m) := card_le_blockSensitivity hFam
        _ ≤ 2 * degree (iterFn f x₀ m) ^ 2 := hns
        _ ≤ 2 * (degree f ^ m) ^ 2 :=
            Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (iterFn_degree_le f x₀ m) 2)
        _ = 2 * (degree f ^ 2) ^ m := by rw [← pow_mul, mul_comm m 2, pow_mul]
    exact_mod_cast hbs_le
  by_contra hlt
  push Not at hlt
  rcases Nat.eq_zero_or_pos (degree f) with hd0 | hdpos
  · have h1 := hpow 1
    rw [pow_one, hd0, Nat.cast_zero, sq, mul_zero, pow_one, mul_zero] at h1
    have hpos : (0 : ℝ) < blockSensitivity f := by exact_mod_cast lt_of_le_of_lt (by omega) hlt
    linarith
  · have hden : (0 : ℝ) < (degree f : ℝ) ^ 2 := by positivity
    have hratio : 1 < (blockSensitivity f : ℝ) / ((degree f : ℝ) ^ 2) :=
      (one_lt_div hden).mpr (by exact_mod_cast hlt)
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 : ℝ) hratio
    have hpowm := hpow m
    rw [div_pow, lt_div_iff₀ (pow_pos hden m)] at hm
    linarith

private noncomputable def liftInput {n d : ℕ} (S : Finset (Fin n)) (c : BitString n)
    (e : Fin d ≃ S) (u : BitString d) : BitString n :=
  fun i => if hi : i ∈ S then u (e.symm ⟨i, hi⟩) else c i

private theorem liftInput_degree_le {n d : ℕ} (S : Finset (Fin n)) (c : BitString n)
    (e : Fin d ≃ S) (f : BooleanFunction n) :
    degree (fun u => f (liftInput S c e u)) ≤ degree f := by
  rw [degree_le_iff_mem_lowDegree]
  have hf : (fun x => bitVal ℝ (f x)) ∈ lowDegree ℝ (Fin n) (degree f) :=
    degree_le_iff_mem_lowDegree.mp le_rfl
  refine BitString.comp_mem_lowDegree (φ := liftInput S c e) (fun i => ?_) hf
  by_cases hi : i ∈ S
  · have heq : (fun u => bitVal ℝ (liftInput S c e u i)) =
        fun u => bitVal ℝ (u (e.symm ⟨i, hi⟩)) := by
      funext u
      simp [liftInput, hi]
    rw [heq]
    exact bitVal_mem_lowDegree _
  · have heq : (fun u => bitVal ℝ (liftInput S c e u i)) = fun _ => bitVal ℝ (c i) := by
      funext u
      simp [liftInput, hi]
    rw [heq]
    exact const_mem_lowDegree 1 _

private theorem liftInput_sensitivityAt_le {n d : ℕ} (S : Finset (Fin n)) (c : BitString n)
    (e : Fin d ≃ S) (f : BooleanFunction n) (u : BitString d) :
    sensitivityAt (fun v => f (liftInput S c e v)) u ≤ sensitivityAt f (liftInput S c e u) := by
  let f' : BooleanFunction d := fun v => f (liftInput S c e v)
  have himg : (sensitiveCoords f' u).image (fun j => (e j).1) ⊆
      sensitiveCoords f (liftInput S c e u) := by
    intro i hi
    rw [mem_image] at hi
    rcases hi with ⟨j, hj, rfl⟩
    rw [mem_sensitiveCoords] at hj ⊢
    change f' (Function.update u j (!u j)) ≠ f' u at hj
    change f (Function.update (liftInput S c e u) (e j).1 (!liftInput S c e u (e j).1)) ≠
        f (liftInput S c e u)
    have hupd : Function.update (liftInput S c e u) (e j).1 (!liftInput S c e u (e j).1) =
        liftInput S c e (Function.update u j (!u j)) := by
      funext k
      by_cases hk : k = (e j).1
      · subst hk
        simp only [Function.update_self, liftInput, (e j).2, ↓reduceDIte, Subtype.coe_eta,
          Equiv.symm_apply_apply]
      · rw [Function.update_of_ne hk]
        by_cases hkS : k ∈ S
        · have hkj : e.symm ⟨k, hkS⟩ ≠ j := by
            intro heq
            apply hk
            have := congrArg (fun t => (e t).1) heq
            simpa using this
          simp [liftInput, hkS, Function.update_of_ne hkj]
        · simp [liftInput, hkS]
    rwa [hupd]
  calc sensitivityAt f' u
      = #(sensitiveCoords f' u) := rfl
    _ = #((sensitiveCoords f' u).image (fun j => (e j).1)) := by
        symm
        refine card_image_of_injective _ fun j₁ j₂ h => ?_
        exact e.injective (Subtype.ext h)
    _ ≤ #(sensitiveCoords f (liftInput S c e u)) := card_le_card himg

private theorem exists_restriction_full_degree_fourier {n d : ℕ} {f : BooleanFunction n}
    {S : Finset (Fin n)} (e : Fin d ≃ S)
    (hne : fourierCoeff (fun x => signVal (f x)) S ≠ 0) :
    ∃ c : BitString n,
      fourierCoeff (fun u => signVal (f (liftInput S c e u))) univ ≠ 0 := by
  let fw : BitString n × BitString d ≃ BitString n × BitString d :=
    { toFun := fun p => (liftInput S p.1 e p.2, fun j => p.1 (e j).1)
      invFun := fun q => (fun i => if hi : i ∈ S then q.2 (e.symm ⟨i, hi⟩) else q.1 i,
        fun j => q.1 (e j).1)
      left_inv := fun ⟨c, u⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · by_cases hi : i ∈ S <;> simp [liftInput, hi]
        · simp [liftInput, (e j).2]
      right_inv := fun ⟨x, v⟩ => by
        refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
        · by_cases hi : i ∈ S <;> simp [liftInput, hi]
        · simp [(e j).2] }
  have hchi : ∀ (c : BitString n) (u : BitString d),
      chi ℝ univ u = chi ℝ S (liftInput S c e u) := by
    intro c u
    rw [chi_eq_prod_signVal, chi_eq_prod_signVal]
    have hprod : ∏ i ∈ S, signVal (liftInput S c e u i) =
        ∏ x : S, signVal (liftInput S c e u x.1) := by
      rw [← Finset.prod_coe_sort S]
    rw [hprod, ← e.prod_comp]
    refine prod_congr rfl fun j _ => ?_
    simp [liftInput, (e j).2]
  have hsum_eq : ∑ c : BitString n, ∑ u : BitString d,
      signVal (f (liftInput S c e u)) * chi ℝ univ u =
      2 ^ d * ∑ x : BitString n, signVal (f x) * chi ℝ S x := by
    calc ∑ c : BitString n, ∑ u : BitString d,
          signVal (f (liftInput S c e u)) * chi ℝ univ u
        = ∑ p : BitString n × BitString d,
            signVal (f (liftInput S p.1 e p.2)) * chi ℝ univ p.2 := by
          rw [Fintype.sum_prod_type]
      _ = ∑ p : BitString n × BitString d,
            signVal (f (liftInput S p.1 e p.2)) * chi ℝ S (liftInput S p.1 e p.2) := by
          refine Fintype.sum_congr _ _ fun ⟨c, u⟩ => ?_
          rw [hchi c u]
      _ = ∑ q : BitString n × BitString d, signVal (f q.1) * chi ℝ S q.1 :=
          Fintype.sum_equiv fw _ _ (fun ⟨c, u⟩ => rfl)
      _ = ∑ _v : BitString d, ∑ x : BitString n, signVal (f x) * chi ℝ S x := by
          rw [Fintype.sum_prod_type_right]
      _ = 2 ^ d * ∑ x : BitString n, signVal (f x) * chi ℝ S x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast; rfl
  have hnonzero : ∑ c : BitString n,
      ∑ u : BitString d, signVal (f (liftInput S c e u)) * chi ℝ univ u ≠ 0 := by
    rw [hsum_eq, mul_ne_zero_iff]
    refine ⟨pow_ne_zero _ two_ne_zero, ?_⟩
    rw [fourierCoeff_eq_sum, div_ne_zero_iff] at hne
    exact hne.1
  obtain ⟨c, _, hc⟩ := exists_ne_zero_of_sum_ne_zero hnonzero
  refine ⟨c, ?_⟩
  rw [fourierCoeff_eq_sum, div_ne_zero_iff]
  exact ⟨hc, pow_ne_zero _ two_ne_zero⟩

/-- **Theorem 8 (Gotsman–Linial [7])**: For any monotone function `h : ℕ → ℝ`, the following are
equivalent (`2 * #S ≠ 2 ^ n` matches `#S ≠ 2 ^ (n - 1)` for `1 ≤ n` and also covers `n = 0`):
1. For every induced subgraph `S` of `H_n` with `2 * |S| ≠ 2 ^ n`, some vertex has degree `≥ h(n)`
   in `S` or in `V(H_n) \ S`.
2. For every Boolean function `f : BitString n → Bool`, `s(f) ≥ h(deg(f))`. -/
theorem theorem8_gotsman_linial {h : ℕ → ℝ} (_hh : Monotone h) :
    (∀ (n : ℕ) (S : Finset (BitString n)), 2 * #S ≠ 2 ^ n →
      (∃ x ∈ S, h n ≤ (inducedDegree S x : ℝ)) ∨
        (∃ x ∈ Sᶜ, h n ≤ (inducedDegree Sᶜ x : ℝ))) ↔
    (∀ (n : ℕ) (f : BooleanFunction n), h (degree f) ≤ (sensitivity f : ℝ)) := by
  constructor
  · intro hgraph n f
    rcases Nat.eq_zero_or_pos (degree f) with hd0 | hdpos
    · have hS0 : 2 * #(univ : Finset (BitString 0)) ≠ 2 ^ 0 := by decide
      rcases hgraph 0 univ hS0 with ⟨x, _, hx⟩ | ⟨x, hx, _⟩
      · have hdeg0 : inducedDegree (univ : Finset (BitString 0)) x = 0 := by
          have hle := inducedDegree_le_dim (univ : Finset (BitString 0)) x
          omega
        rw [hdeg0, Nat.cast_zero] at hx
        rw [hd0]
        exact hx.trans (Nat.cast_nonneg _)
      · simp only [compl_univ, notMem_empty] at hx
    · set d := degree f
      have hpos_td : BitString.totalDegree (fun x => signVal (f x)) ≠ 0 := by
        rw [← degree_eq_totalDegree_signVal]; omega
      obtain ⟨T, hTcard, hTfourier⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hpos_td
      rw [← degree_eq_totalDegree_signVal] at hTcard
      have e : Fin d ≃ T := (finCongr hTcard.symm).trans T.equivFin.symm
      obtain ⟨c, hc⟩ := exists_restriction_full_degree_fourier e hTfourier
      let f' : BooleanFunction d := fun u => f (liftInput T c e u)
      let S : Finset (BitString d) := univ.filter fun u => f' u = parity d u
      have hcard_ne : 2 * #S ≠ 2 ^ d := by
        intro heq
        apply hc
        rw [fourierCoeff_eq_sum]
        have hsum : ∑ u : BitString d, signVal (f' u) * chi ℝ univ u = 0 := by
          have hterm : ∀ u : BitString d, signVal (f' u) * chi ℝ univ u =
              if u ∈ S then (1 : ℝ) else -1 := by
            intro u
            rw [chi_eq_signVal_parityOn, ← signVal_xor]
            change signVal (f' u ^^ parity d u) = _
            have hu : u ∈ S ↔ f' u = parity d u := by simp [S]
            by_cases hmem : u ∈ S
            · have heq' : f' u = parity d u := hu.mp hmem
              simp [hmem, heq']
            · have hne' : f' u ≠ parity d u := fun h => hmem (hu.mpr h)
              have hxor : (f' u ^^ parity d u) = true := by
                cases hf : f' u <;> cases hp : parity d u <;> simp_all
              simp [hmem, hxor]
          simp_rw [hterm, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg]
          have hc_add := Finset.card_filter_add_card_filter_not (s :=
            univ) (fun u : BitString d => u ∈ S)
          have hcard_univ : #(univ : Finset (BitString d)) = 2 ^ d := by simp
          rw [hcard_univ] at hc_add
          have hSfilt : #{u : BitString d | u ∈ S} = #S := by
            rw [filter_mem_eq_inter, univ_inter]
          have hSc : (#{u : BitString d | u ∉ S} : ℝ) = (2 ^ d : ℝ) - (#S : ℝ) := by
            have hle_S : #S ≤ 2 ^ d := by rw [← hcard_univ]; exact card_le_univ S
            have : #{u : BitString d | u ∉ S} = 2 ^ d - #S := by omega
            rw [this, Nat.cast_sub hle_S]
            push_cast; rfl
          rw [hSfilt, hSc]
          have heqR : 2 * (#S : ℝ) = (2 ^ d : ℝ) := by exact_mod_cast heq
          linarith
        rw [hsum, zero_div]
      have hsens_pt : ∀ (K : Finset (BitString d)) (hK : ∀ u ∈ K, ∀ v ∈ K,
          (hypercubeGraph d).Adj u v → f' u ≠ f' v) (u : BitString d),
          u ∈ K → inducedDegree K u ≤ sensitivityAt f' u := by
        intro K hK u huK
        rw [inducedDegree_eq_card_flipBit]
        refine card_le_sensitivityAt fun j hj => ?_
        rw [mem_filter] at hj
        change f' (Function.update u j (!u j)) ≠ f' u
        rw [← flipBit_eq_update]
        exact (hK u huK (flipBit u j) hj.2 (adj_flipBit u j)).symm
      rcases hgraph d S hcard_ne with ⟨u, huS, hu_deg⟩ | ⟨u, huSc, hu_deg⟩
      · have hK : ∀ a ∈ S, ∀ b ∈ S, (hypercubeGraph d).Adj a b → f' a ≠ f' b := by
          intro a ha b hb hadj
          simp only [S, mem_filter, mem_univ, true_and] at ha hb
          have hpar := parity_ne_of_adj hadj
          rw [ha, hb]
          exact hpar
        have hle1 : (inducedDegree S u : ℝ) ≤ sensitivityAt f' u := by
          exact_mod_cast hsens_pt S hK u huS
        have hle2 : (sensitivityAt f' u : ℝ) ≤ sensitivityAt f (liftInput T c e u) := by
          exact_mod_cast liftInput_sensitivityAt_le T c e f u
        exact hu_deg.trans (hle1.trans (hle2.trans
          (Nat.cast_le.mpr (sensitivityAt_le_sensitivity _ _))))
      · have hK : ∀ a ∈ Sᶜ, ∀ b ∈ Sᶜ, (hypercubeGraph d).Adj a b → f' a ≠ f' b := by
          intro a ha b hb hadj
          simp only [S, mem_compl, mem_filter, mem_univ, true_and] at ha hb
          have hpar := parity_ne_of_adj hadj
          have h1 : f' a = !parity d a := Bool.eq_not_iff.mpr ha
          have h2 : f' b = !parity d b := Bool.eq_not_iff.mpr hb
          intro heq
          apply hpar
          rw [h1, h2] at heq
          cases pa : parity d a <;> cases pb : parity d b <;> simp_all
        have hle1 : (inducedDegree Sᶜ u : ℝ) ≤ sensitivityAt f' u := by
          exact_mod_cast hsens_pt Sᶜ hK u huSc
        have hle2 : (sensitivityAt f' u : ℝ) ≤ sensitivityAt f (liftInput T c e u) := by
          exact_mod_cast liftInput_sensitivityAt_le T c e f u
        exact hu_deg.trans (hle1.trans (hle2.trans
          (Nat.cast_le.mpr (sensitivityAt_le_sensitivity _ _))))
  · intro hsens n S hS
    let f : BooleanFunction n := fun x => Bool.xor (decide (x ∈ S)) (parity n x)
    have hf_fourier : fourierCoeff (fun x => signVal (f x)) univ ≠ 0 := by
      have hprod : ∀ x : BitString n, signVal (f x) * chi ℝ univ x =
          if x ∈ S then (-1 : ℝ) else 1 := by
        intro x
        rw [chi_eq_signVal_parityOn, ← signVal_xor]
        have hxor : (f x ^^ parityOn univ x) = decide (x ∈ S) := by
          change Bool.xor (Bool.xor (decide (x ∈ S)) (parity n x)) (parity n x) = decide (x ∈ S)
          simp
        rw [hxor]
        by_cases hx : x ∈ S <;> simp [hx]
      rw [fourierCoeff_eq_sum, div_ne_zero_iff]
      refine ⟨?_, pow_ne_zero _ two_ne_zero⟩
      have hsum : ∑ x : BitString n, signVal (f x) * chi ℝ univ x =
          (2 ^ n : ℝ) - 2 * (#S : ℝ) := by
        simp only [hprod, sum_ite, sum_const, nsmul_eq_mul, mul_neg, mul_one]
        have hc := Finset.card_filter_add_card_filter_not (s := univ)
          (fun x : BitString n => x ∈ S)
        have hcard_univ : #(univ : Finset (BitString n)) = 2 ^ n := by simp
        rw [hcard_univ] at hc
        have hSfilt : #{x : BitString n | x ∈ S} = #S := by
          rw [filter_mem_eq_inter, univ_inter]
        have hcomp : (#{x : BitString n | x ∉ S} : ℝ) = (2 ^ n : ℝ) - (#S : ℝ) := by
          have hle_S : #S ≤ 2 ^ n := by rw [← hcard_univ]; exact card_le_univ S
          have : #{x : BitString n | x ∉ S} = 2 ^ n - #S := by omega
          rw [this, Nat.cast_sub hle_S]
          push_cast; rfl
        rw [hSfilt]
        linarith
      rw [hsum, sub_ne_zero]
      exact_mod_cast hS.symm
    have hdeg : degree f = n := by
      refine le_antisymm (degree_le_card f) ?_
      have hle := card_le_degree_of_fourierCoeff_ne_zero hf_fourier
      rwa [card_univ, Fintype.card_fin] at hle
    have hs := hsens n f
    rw [hdeg] at hs
    obtain ⟨x, _, hx_eq⟩ := exists_mem_eq_sup univ univ_nonempty (sensitivityAt f)
    have hx_le : h n ≤ (sensitivityAt f x : ℝ) := by
      rw [sensitivity] at hs
      rwa [hx_eq] at hs
    have hsens_eq : ∀ y : BitString n,
        (y ∈ S → sensitivityAt f y = inducedDegree S y) ∧
        (y ∈ Sᶜ → sensitivityAt f y = inducedDegree Sᶜ y) := by
      intro y
      have hcoord : ∀ i : Fin n, IsSensitiveCoord f y i ↔
          ((y ∈ S ∧ flipBit y i ∈ S) ∨ (y ∈ Sᶜ ∧ flipBit y i ∈ Sᶜ)) := by
        intro i
        change f (Function.update y i (!y i)) ≠ f y ↔ _
        rw [← flipBit_eq_update]
        have hpar : parity n (flipBit y i) = !parity n y := by
          have := parity_ne_of_adj (adj_flipBit y i)
          cases ha : parity n y <;> cases hb : parity n (flipBit y i) <;> simp_all
        simp only [f, hpar, mem_compl]
        by_cases hy : y ∈ S <;> by_cases hfy : flipBit y i ∈ S <;>
          cases parity n y <;> simp [hy, hfy]
      have hsensAt_def : sensitivityAt f y = #(sensitiveCoords f y) := rfl
      constructor
      · intro hyS
        rw [hsensAt_def, inducedDegree_eq_card_flipBit]
        congr 1
        ext i
        simp only [mem_sensitiveCoords, mem_filter, mem_univ, true_and, hcoord]
        constructor
        · rintro (⟨_, h⟩ | ⟨hnot, _⟩)
          · exact h
          · exact (mem_compl.mp hnot hyS).elim
        · intro hfi
          exact Or.inl ⟨hyS, hfi⟩
      · intro hySc
        rw [hsensAt_def, inducedDegree_eq_card_flipBit]
        congr 1
        ext i
        simp only [mem_sensitiveCoords, mem_filter, mem_univ, true_and, hcoord]
        constructor
        · rintro (⟨h, _⟩ | ⟨_, hfi⟩)
          · exact (mem_compl.mp hySc h).elim
          · exact hfi
        · intro hfi
          exact Or.inr ⟨hySc, hfi⟩
    by_cases hxS : x ∈ S
    · exact Or.inl ⟨x, hxS, (hsens_eq x).1 hxS ▸ hx_le⟩
    · have hxSc : x ∈ Sᶜ := mem_compl.mpr hxS
      exact Or.inr ⟨x, hxSc, (hsens_eq x).2 hxSc ▸ hx_le⟩

/-! ### Section 5.2: Corollary 4 and Corollary 20 -/

private theorem liftInput_adj {n d : ℕ} (S : Finset (Fin n)) (c : BitString n)
    (e : Fin d ≃ S) {u v : BitString d} (hadj : (hypercubeGraph d).Adj u v) :
    (hypercubeGraph n).Adj (liftInput S c e u) (liftInput S c e v) := by
  obtain ⟨j, rfl⟩ := adj_iff_exists_flipBit.mp hadj
  rw [adj_iff_exists_flipBit]
  refine ⟨(e j).1, ?_⟩
  funext k
  rw [flipBit_eq_update]
  by_cases hk : k = (e j).1
  · subst hk
    simp only [Function.update_self, liftInput, (e j).2, ↓reduceDIte, Subtype.coe_eta,
      Equiv.symm_apply_apply, flipBit_apply_self]
  · rw [Function.update_of_ne hk]
    by_cases hkS : k ∈ S
    · have hkj : e.symm ⟨k, hkS⟩ ≠ j := fun h => hk (by
        have := congrArg (fun t => (e t).1) h
        simpa using this)
      simp [liftInput, hkS, flipBit_apply_of_ne _ hkj]
    · simp [liftInput, hkS]

/-- **Corollary 4 (adjacent-pair form)**: If `1 ≤ deg(f)`, then there exist adjacent inputs
`x, y ∈ {0, 1}ⁿ` (`hammingDist x y = 1`) with `f x = false`, `f y = true`, and
`deg(f) ≤ s(f, x) * s(f, y)`. -/
theorem corollary4_adjacent_pair {n : ℕ} {f : BooleanFunction n} (hpos : 1 ≤ degree f) :
    ∃ x y : BitString n, (hypercubeGraph n).Adj x y ∧ f x = false ∧ f y = true ∧
      degree f ≤ sensitivityAt f x * sensitivityAt f y := by
  set d := degree f
  have hpos_td : BitString.totalDegree (fun x => signVal (f x)) ≠ 0 := by
    rw [← degree_eq_totalDegree_signVal]; omega
  obtain ⟨T, hTcard, hTfourier⟩ := exists_card_eq_totalDegree_fourierCoeff_ne_zero hpos_td
  rw [← degree_eq_totalDegree_signVal] at hTcard
  have e : Fin d ≃ T := (finCongr hTcard.symm).trans T.equivFin.symm
  obtain ⟨c, hc⟩ := exists_restriction_full_degree_fourier e hTfourier
  let f' : BooleanFunction d := fun u => f (liftInput T c e u)
  let S : Finset (BitString d) := univ.filter fun u => f' u = parity d u
  have hcard_ne : 2 * #S ≠ 2 ^ d := by
    intro heq
    apply hc
    rw [fourierCoeff_eq_sum]
    have hsum : ∑ u : BitString d, signVal (f' u) * chi ℝ univ u = 0 := by
      have hterm : ∀ u : BitString d, signVal (f' u) * chi ℝ univ u =
          if u ∈ S then (1 : ℝ) else -1 := by
        intro u
        rw [chi_eq_signVal_parityOn, ← signVal_xor]
        change signVal (f' u ^^ parity d u) = _
        have hu : u ∈ S ↔ f' u = parity d u := by simp [S]
        by_cases hmem : u ∈ S
        · simp [hmem, hu.mp hmem]
        · have hne' : f' u ≠ parity d u := fun h => hmem (hu.mpr h)
          have hxor : (f' u ^^ parity d u) = true := by
            cases hf : f' u <;> cases hp : parity d u <;> simp_all
          simp [hmem, hxor]
      simp_rw [hterm, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg]
      have hc_add := Finset.card_filter_add_card_filter_not (s :=
        univ) (fun u : BitString d => u ∈ S)
      have hcard_univ : #(univ : Finset (BitString d)) = 2 ^ d := by simp
      rw [hcard_univ] at hc_add
      have hSfilt : #{u : BitString d | u ∈ S} = #S := by
        rw [filter_mem_eq_inter, univ_inter]
      have hSc : (#{u : BitString d | u ∉ S} : ℝ) = (2 ^ d : ℝ) - (#S : ℝ) := by
        have hle_S : #S ≤ 2 ^ d := by rw [← hcard_univ]; exact card_le_univ S
        have : #{u : BitString d | u ∉ S} = 2 ^ d - #S := by omega
        rw [this, Nat.cast_sub hle_S]
        push_cast; rfl
      rw [hSfilt, hSc]
      have heqR : 2 * (#S : ℝ) = (2 ^ d : ℝ) := by exact_mod_cast heq
      linarith
    rw [hsum, zero_div]
  have htwo_pow : 2 ^ (d - 1) + 2 ^ (d - 1) = 2 ^ d := by
    rw [← two_mul, mul_comm, Nat.two_pow_pred_mul_two hpos]
  have hSc_add : #S + #(Sᶜ) = 2 ^ d := by
    rw [card_add_card_compl]
    simp
  have hgt : 2 ^ (d - 1) + 1 ≤ #S ∨ 2 ^ (d - 1) + 1 ≤ #(Sᶜ) := by omega
  have handle_set : ∀ (K : Finset (BitString d)), 2 ^ (d - 1) + 1 ≤ #K →
      (∀ u ∈ K, ∀ v ∈ K, (hypercubeGraph d).Adj u v → f' u ≠ f' v) →
      ∃ x y : BitString n, (hypercubeGraph n).Adj x y ∧ f x = false ∧ f y = true ∧
        d ≤ sensitivityAt f x * sensitivityAt f y := by
    intro K hK_card hK_diff
    obtain ⟨u, huK, v, hvK, huv, hprod⟩ := corollary3_edge_degree_prod_of_card_gt hK_card
    have hdeg_le : ∀ w ∈ K, inducedDegree K w ≤ sensitivityAt f' w := by
      intro w hwK
      rw [inducedDegree_eq_card_flipBit]
      refine card_le_sensitivityAt fun j hj => ?_
      rw [mem_filter] at hj
      change f' (Function.update w j (!w j)) ≠ f' w
      rw [← flipBit_eq_update]
      exact (hK_diff w hwK (flipBit w j) hj.2 (adj_flipBit w j)).symm
    have hprod' : d ≤ sensitivityAt f' u * sensitivityAt f' v :=
      hprod.trans (Nat.mul_le_mul (hdeg_le u huK) (hdeg_le v hvK))
    have hsens_u := hprod'.trans
      (Nat.mul_le_mul (liftInput_sensitivityAt_le T c e f u) (liftInput_sensitivityAt_le T c e f v))
    have hne_fv := hK_diff u huK v hvK huv
    cases hfu : f' u <;> cases hfv : f' v
    · exact absurd (hfu.trans hfv.symm) hne_fv
    · exact ⟨liftInput T c e u, liftInput T c e v, liftInput_adj T c e huv, hfu, hfv, hsens_u⟩
    · exact ⟨liftInput T c e v, liftInput T c e u, (liftInput_adj T c e huv).symm, hfv, hfu,
        by rwa [mul_comm]⟩
    · exact absurd (hfu.trans hfv.symm) hne_fv
  rcases hgt with hS_ge | hSc_ge
  · refine handle_set S hS_ge fun u hu v hv hadj => ?_
    simp only [S, mem_filter, mem_univ, true_and] at hu hv
    rw [hu, hv]
    exact parity_ne_of_adj hadj
  · refine handle_set Sᶜ hSc_ge fun u hu v hv hadj => ?_
    simp only [S, mem_compl, mem_filter, mem_univ, true_and] at hu hv
    have hpar := parity_ne_of_adj hadj
    have h1 : f' u = !parity d u := Bool.eq_not_iff.mpr hu
    have h2 : f' v = !parity d v := Bool.eq_not_iff.mpr hv
    intro heq
    apply hpar
    rw [h1, h2] at heq
    cases pa : parity d u <;> cases pb : parity d v <;> simp_all

/-- **Corollary 4**: For every Boolean function `f`, `deg(f) ≤ s₀(f) * s₁(f)`. -/
theorem corollary4_degree_le_sensitivityFor_mul {n : ℕ} (f : BooleanFunction n) :
    degree f ≤ sensitivityFor f false * sensitivityFor f true := by
  rcases Nat.eq_zero_or_pos (degree f) with h0 | hpos
  · simp [h0]
  · obtain ⟨x, y, _, hx, hy, hprod⟩ := corollary4_adjacent_pair hpos
    exact hprod.trans (Nat.mul_le_mul
      (sensitivityAt_le_sensitivityFor hx) (sensitivityAt_le_sensitivityFor hy))

/-- **Corollary 20**: For every Boolean function `f`, `bs(f) ≤ s₀(f)² * s₁(f)²`. -/
theorem corollary20_blockSensitivity_le_sensitivityFor_sq {n : ℕ} (f : BooleanFunction n) :
    blockSensitivity f ≤ sensitivityFor f false ^ 2 * sensitivityFor f true ^ 2 := by
  have h1 := theorem7_blockSensitivity_le_degree_sq f
  have h2 := Nat.pow_le_pow_left (corollary4_degree_le_sensitivityFor_mul f) 2
  rw [mul_pow] at h2
  exact h1.trans h2

/-- **Problem 6 (Sensitivity Conjecture)**: For every Boolean function `f`, `bs(f) ≤ s(f)⁴`,
derived from Theorem 7 (Tal) and Corollary 4
(via `corollary20_blockSensitivity_le_sensitivityFor_sq`). -/
theorem problem6_blockSensitivity_le_sensitivity_pow_four {n : ℕ} (f : BooleanFunction n) :
    blockSensitivity f ≤ sensitivity f ^ 4 := by
  have h := corollary20_blockSensitivity_le_sensitivityFor_sq f
  have h0 := Nat.pow_le_pow_left (sensitivityFor_le_sensitivity f false) 2
  have h1 := Nat.pow_le_pow_left (sensitivityFor_le_sensitivity f true) 2
  calc blockSensitivity f
      ≤ sensitivityFor f false ^ 2 * sensitivityFor f true ^ 2 := h
    _ ≤ sensitivity f ^ 2 * sensitivity f ^ 2 := Nat.mul_le_mul h0 h1
    _ = sensitivity f ^ 4 := by ring

end Papers.lipics_mfcs_2020_62

end
