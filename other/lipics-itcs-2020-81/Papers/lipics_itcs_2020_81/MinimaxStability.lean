module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marshall Ball, Elette Boyle, Akshay Degwekar,
   Apoorvaa Deshpande, Alon Rosen, Vinod Vaikuntanathan, and Prashant Nalini Vasudevan,
   "Cryptography from information loss", lipics-itcs-2020-81, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2020.81. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Probability.IID
public import Papers.lipics_itcs_2020_81.Basic
public import Papers.lipics_itcs_2020_81.InfoTheory
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.Minimax
import CslibFrontier.Probability.Minimax.Value
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import CslibFrontier.Probability.StatisticalDistance
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.StatisticalDistance.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Empirical Stability and Small-Support Minimax

This module proves the empirical distribution stability and Lipton–Young small-support minimax
results from Appendix B of *Cryptography from Information Loss* (`lipics-itcs-2020-81`):

## Main definitions

* `empiricalPMF`: uniform distribution `U_T` over a tuple (multiset) `T : Fin ℓ → α`.

## Main results

* `dist_empiricalPMF_update_le`: changing a single entry of a tuple shifts its empirical
  distribution by at most `1 / ℓ` in total variation distance.
* `proposition40` and `proposition40_single`: empirical distribution stability (`≤ δ + 2m / ℓ`).
* `exists_small_support_minimax`: Lipton–Young small-support minimax theorem.
* `proposition38` and `proposition38_single`: existence of a uniform small-support multiset
  distribution `K` over `S_0^ℓ × S_1^ℓ` (resp. `S_0^ℓ`).
-/

public section

namespace Papers.lipics_itcs_2020_81

open Cslib Cslib.Probability Cslib.BitString
open scoped NNReal ENNReal Cslib.Probability.PMF

/-! ### Empirical distributions and Proposition 40 -/

/-- The uniform distribution `U_T` over the entries of a tuple (multiset) `T : Fin ℓ → α`. -/
@[expose] noncomputable def empiricalPMF {ℓ : ℕ} [NeZero ℓ] {α : Type*} (T : Fin ℓ → α) : PMF α :=
  (PMF.uniformOfFintype (Fin ℓ)).map T

/-- `empiricalPMF T` is the pushforward of `PMF.uniformOfFintype (Fin ℓ)` along `T`. -/
theorem empiricalPMF_eq_map {ℓ : ℕ} [NeZero ℓ] {α : Type*} (T : Fin ℓ → α) :
    empiricalPMF T = (PMF.uniformOfFintype (Fin ℓ)).map T := rfl

/-- Changing a single entry of a tuple `T : Fin ℓ → α` changes `empiricalPMF T` by at most `1 / ℓ`
in total variation distance. -/
theorem dist_empiricalPMF_update_le {ℓ : ℕ} [NeZero ℓ] {α : Type*} [Fintype α]
    (T : Fin ℓ → α) (j : Fin ℓ) (x : α) :
    dist (empiricalPMF T) (empiricalPMF (Function.update T j x)) ≤ 1 / (ℓ : ℝ) := by
  classical
  rw [← tvDist_eq_dist]
  have hclose : CloseTo (empiricalPMF T) (empiricalPMF (Function.update T j x))
      (ENNReal.ofReal (1 / (ℓ : ℝ))) := by
    rw [closeTo_iff_tsum_tsub_le]
    have happly : ∀ a : α, empiricalPMF T a - empiricalPMF (Function.update T j x) a ≤
        if T j = a then (ℓ : ℝ≥0∞)⁻¹ else 0 := by
      intro a
      simp only [empiricalPMF, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fin,
        tsum_fintype]
      have hsplit1 : (∑ i : Fin ℓ, if a = T i then (ℓ : ℝ≥0∞)⁻¹ else 0) =
          (if a = T j then (ℓ : ℝ≥0∞)⁻¹ else 0) +
          ∑ i ∈ Finset.univ.erase j, if a = T i then (ℓ : ℝ≥0∞)⁻¹ else 0 :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
      have hsplit2 : (∑ i : Fin ℓ, if a = Function.update T j x i then (ℓ : ℝ≥0∞)⁻¹ else 0) =
          (if a = x then (ℓ : ℝ≥0∞)⁻¹ else 0) +
          ∑ i ∈ Finset.univ.erase j, if a = T i then (ℓ : ℝ≥0∞)⁻¹ else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hsplit1, hsplit2]
      calc ((if a = T j then (ℓ : ℝ≥0∞)⁻¹ else 0) +
              ∑ i ∈ Finset.univ.erase j, if a = T i then (ℓ : ℝ≥0∞)⁻¹ else 0) -
            ((if a = x then (ℓ : ℝ≥0∞)⁻¹ else 0) +
              ∑ i ∈ Finset.univ.erase j, if a = T i then (ℓ : ℝ≥0∞)⁻¹ else 0)
          ≤ ((if a = T j then (ℓ : ℝ≥0∞)⁻¹ else 0) +
              ∑ i ∈ Finset.univ.erase j, if a = T i then (ℓ : ℝ≥0∞)⁻¹ else 0) -
            (0 + ∑ i ∈ Finset.univ.erase j, if a = T i then (ℓ : ℝ≥0∞)⁻¹ else 0) :=
            by gcongr; exact bot_le
        _ = if a = T j then (ℓ : ℝ≥0∞)⁻¹ else 0 := by
            rw [zero_add, ENNReal.add_sub_cancel_right]
            refine ne_of_lt (ENNReal.sum_lt_top.mpr fun _ _ => ?_)
            split_ifs
            · exact ENNReal.inv_lt_top.mpr (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ))
            · exact ENNReal.zero_lt_top
        _ = if T j = a then (ℓ : ℝ≥0∞)⁻¹ else 0 := by simp [eq_comm]
    calc ∑' a : α, (empiricalPMF T a - empiricalPMF (Function.update T j x) a)
        ≤ ∑' a : α, if T j = a then (ℓ : ℝ≥0∞)⁻¹ else 0 := tsum_le_tsum happly
      _ = (ℓ : ℝ≥0∞)⁻¹ := by rw [tsum_ite_eq']
      _ = ENNReal.ofReal (1 / (ℓ : ℝ)) := by
          rw [one_div,
            ENNReal.ofReal_inv_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)),
            ENNReal.ofReal_natCast]
  exact (tvDist_le_iff_closeTo (by positivity)).mpr hclose

/-- Replacing one coordinate of `T₀` shifts `evalPermPair F (U_{T₀}) (U_{T₁})` by at most
`(k + 1) / ℓ` in TV distance. -/
theorem dist_evalPermPair_update_le {k ℓ : ℕ} [NeZero ℓ] {α β : Type*} [Finite α] [Fintype β]
    (F : (Fin (2 * k + 1) → α) → PMF β) (T₀ T₁ : Fin ℓ → α) (j : Fin ℓ) (x : α) :
    dist (evalPermPair F (empiricalPMF T₀) (empiricalPMF T₁))
      (evalPermPair F (empiricalPMF (Function.update T₀ j x)) (empiricalPMF T₁)) ≤
      (k + 1 : ℝ) / (ℓ : ℝ) := by
  let _ : Fintype α := Fintype.ofFinite α
  have h1 := PMF.dist_bind_le (PMF.iid (empiricalPMF T₀) (k + 1))
    (PMF.iid (empiricalPMF (Function.update T₀ j x)) (k + 1))
    (fun xs => (PMF.iid (empiricalPMF T₁) k).bind fun ys => evalPerm F (joinTuple xs ys))
  have h2 := PMF.dist_iid_le (empiricalPMF T₀) (empiricalPMF (Function.update T₀ j x)) (k + 1)
  have h3 := dist_empiricalPMF_update_le T₀ j x
  calc dist (evalPermPair F (empiricalPMF T₀) (empiricalPMF T₁))
          (evalPermPair F (empiricalPMF (Function.update T₀ j x)) (empiricalPMF T₁))
      ≤ dist (PMF.iid (empiricalPMF T₀) (k + 1))
          (PMF.iid (empiricalPMF (Function.update T₀ j x)) (k + 1)) := h1
    _ ≤ ((k + 1 : ℕ) : ℝ) * dist (empiricalPMF T₀) (empiricalPMF (Function.update T₀ j x)) := h2
    _ ≤ ((k + 1 : ℕ) : ℝ) * (1 / (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = (k + 1 : ℝ) / (ℓ : ℝ) := by push_cast; ring

/-- Replacing one coordinate of `T₀` shifts `evalPermPairInsert F (U_{T₀}) (U_{T₁}) x` by at most
`k / ℓ` in TV distance. -/
theorem dist_evalPermPairInsert_update_le {k ℓ : ℕ} [NeZero ℓ] {α β : Type*} [Finite α] [Fintype β]
    (F : (Fin (2 * k + 1) → α) → PMF β) (T₀ T₁ : Fin ℓ → α) (j : Fin ℓ) (x : α) :
    dist (evalPermPairInsert F (empiricalPMF T₀) (empiricalPMF T₁) x)
      (evalPermPairInsert F (empiricalPMF (Function.update T₀ j x)) (empiricalPMF T₁) x) ≤
      (k : ℝ) / (ℓ : ℝ) := by
  let _ : Fintype α := Fintype.ofFinite α
  have h1 := PMF.dist_bind_le (PMF.iid (empiricalPMF T₀) k)
    (PMF.iid (empiricalPMF (Function.update T₀ j x)) k)
    (fun xs => (PMF.iid (empiricalPMF T₁) k).bind fun ys =>
      evalPerm F (joinTuple (Fin.cons x xs) ys))
  have h2 := PMF.dist_iid_le (empiricalPMF T₀) (empiricalPMF (Function.update T₀ j x)) k
  have h3 := dist_empiricalPMF_update_le T₀ j x
  calc dist (evalPermPairInsert F (empiricalPMF T₀) (empiricalPMF T₁) x)
          (evalPermPairInsert F (empiricalPMF (Function.update T₀ j x)) (empiricalPMF T₁) x)
      ≤ dist (PMF.iid (empiricalPMF T₀) k)
          (PMF.iid (empiricalPMF (Function.update T₀ j x)) k) := h1
    _ ≤ (k : ℝ) * dist (empiricalPMF T₀) (empiricalPMF (Function.update T₀ j x)) := h2
    _ ≤ (k : ℝ) * (1 / (ℓ : ℝ)) := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = (k : ℝ) / (ℓ : ℝ) := by ring

/-- Exchangeability identity for `PMF.iid`: replacing entry `j` of an i.i.d. tuple `T ← D^ℓ` with
an independent draw `x ← D` leaves the joint law of `(T', T' j)` unchanged. -/
private theorem sum_iid_update_eq {ℓ : ℕ} {α : Type*} [Fintype α] (D : PMF α) (j : Fin ℓ)
    (h : (Fin ℓ → α) → α → ℝ) :
    ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal *
        ∑ x : α, (D x).toReal * h (Function.update T j x) x =
      ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * h T (T j) := by
  classical
  have hlaw : ((PMF.iid D ℓ).bind fun T => D.map fun x => Function.update T j x) =
      PMF.iid D ℓ := PMF.iid_bind_update D j
  have h_toReal : ∀ T' : Fin ℓ → α,
      (PMF.iid D ℓ T').toReal =
        ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal *
          ∑ x : α, if T' = Function.update T j x then (D x).toReal else 0 := by
    intro T'
    conv_lhs => rw [← hlaw]
    simp only [PMF.bind_apply, PMF.map_apply, tsum_fintype]
    rw [ENNReal.toReal_sum (fun T _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (ne_of_lt (ENNReal.sum_lt_top.mpr fun x _ => by
        split_ifs
        · exact PMF.apply_lt_top _ _
        · exact ENNReal.zero_lt_top)))]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun x _ => by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    congr 1
    refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  calc ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal *
          ∑ x : α, (D x).toReal * h (Function.update T j x) x
      = ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal *
          ∑ x : α, ∑ T' : Fin ℓ → α,
            (if T' = Function.update T j x then (D x).toReal else 0) * h T' (T' j) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        symm
        rw [Finset.sum_eq_single (Function.update T j x)]
        · simp
        · intro T' _ hne; simp [hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
    _ = ∑ T : Fin ℓ → α, ∑ T' : Fin ℓ → α,
          ((PMF.iid D ℓ T).toReal *
            ∑ x : α, if T' = Function.update T j x then (D x).toReal else 0) * h T' (T' j) := by
        refine Finset.sum_congr rfl fun T _ => ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T' _ => ?_
        rw [← Finset.sum_mul, mul_assoc]
    _ = ∑ T' : Fin ℓ → α, (PMF.iid D ℓ T').toReal * h T' (T' j) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T' _ => ?_
        rw [h_toReal T', Finset.sum_mul]

/-- Expectation under `empiricalPMF T` equals the average over the `ℓ` coordinates of `T`. -/
private theorem sum_empiricalPMF_eq_avg {ℓ : ℕ} [NeZero ℓ] {α : Type*} [Fintype α]
    (T : Fin ℓ → α) (f : α → ℝ) :
    ∑ x : α, (empiricalPMF T x).toReal * f x = (∑ j : Fin ℓ, f (T j)) / (ℓ : ℝ) := by
  classical
  simp only [empiricalPMF, PMF.map_apply, PMF.uniformOfFintype_apply, Fintype.card_fin,
    tsum_fintype]
  have h_tr : ∀ x : α, (∑ j : Fin ℓ, if x = T j then (ℓ : ℝ≥0∞)⁻¹ else 0).toReal =
      ∑ j : Fin ℓ, if x = T j then (ℓ : ℝ)⁻¹ else 0 := by
    intro x
    rw [ENNReal.toReal_sum (fun j _ => by
      split_ifs
      · exact ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne ℓ)
      · exact ENNReal.zero_ne_top)]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  simp_rw [h_tr, Finset.sum_mul]
  rw [Finset.sum_comm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (T j)]
  · simp [mul_comm]
  · intro x _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Proposition 40** (Empirical distribution stability for pairs, analogous to [13, Lemma 6.3]):
if `F` is `δ`-DS over all pairs of distributions, then for any `(D₀, D₁)` and `ℓ > 0`,
`E_{T₀, T₁, x}[Δ(F(U_{T₀}^k, U_{T₁}^k, x); F(U_{T₀}^{k+1}, U_{T₁}^k))] ≤ δ + 2m / ℓ`
(where `m = 2k + 1`). -/
theorem proposition40 {k ℓ : ℕ} [NeZero ℓ] {α β : Type*} [Fintype α] [Fintype β]
    (F : (Fin (2 * k + 1) → α) → PMF β) {δ : ℝ}
    (hds : ∀ P Q : PMF α, IsDistStable F P Q δ) (D₀ D₁ : PMF α) :
    ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal *
      ∑ T₁ : Fin ℓ → α, (PMF.iid D₁ ℓ T₁).toReal *
        ∑ x : α, (D₀ x).toReal *
          dist (evalPermPairInsert F (empiricalPMF T₀) (empiricalPMF T₁) x)
            (evalPermPair F (empiricalPMF T₀) (empiricalPMF T₁)) ≤
      δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
  classical
  let g : (Fin ℓ → α) → (Fin ℓ → α) → α → ℝ := fun T₀ T₁ x =>
    dist (evalPermPairInsert F (empiricalPMF T₀) (empiricalPMF T₁) x)
      (evalPermPair F (empiricalPMF T₀) (empiricalPMF T₁))
  have hstep : ∀ (T₀ T₁ : Fin ℓ → α) (x : α) (j : Fin ℓ),
      g T₀ T₁ x ≤ g (Function.update T₀ j x) T₁ x + (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
    intro T₀ T₁ x j
    dsimp only [g]
    have ht1 := dist_triangle
      (evalPermPairInsert F (empiricalPMF T₀) (empiricalPMF T₁) x)
      (evalPermPairInsert F (empiricalPMF (Function.update T₀ j x)) (empiricalPMF T₁) x)
      (evalPermPair F (empiricalPMF T₀) (empiricalPMF T₁))
    have ht2 := dist_triangle
      (evalPermPairInsert F (empiricalPMF (Function.update T₀ j x)) (empiricalPMF T₁) x)
      (evalPermPair F (empiricalPMF (Function.update T₀ j x)) (empiricalPMF T₁))
      (evalPermPair F (empiricalPMF T₀) (empiricalPMF T₁))
    have hu1 := dist_evalPermPairInsert_update_le F T₀ T₁ j x
    have hu2 := dist_evalPermPair_update_le F T₀ T₁ j x
    rw [dist_comm (evalPermPair F (empiricalPMF (Function.update T₀ j x)) (empiricalPMF T₁))] at ht2
    have hsum_frac : (k : ℝ) / (ℓ : ℝ) + (k + 1 : ℝ) / (ℓ : ℝ) = (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
      ring
    linarith
  have havg_ds : ∀ (T₀ T₁ : Fin ℓ → α), (∑ j : Fin ℓ, g T₀ T₁ (T₀ j)) / (ℓ : ℝ) ≤ δ := by
    intro T₀ T₁
    rw [← sum_empiricalPMF_eq_avg T₀ (g T₀ T₁)]
    exact hds (empiricalPMF T₀) (empiricalPMF T₁)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hforT1 : ∀ T₁ : Fin ℓ → α,
      ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal * ∑ x : α, (D₀ x).toReal * g T₀ T₁ x ≤
        δ + (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
    intro T₁
    have hle_j : ∀ j : Fin ℓ,
        ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal * ∑ x : α, (D₀ x).toReal * g T₀ T₁ x ≤
        (∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal * g T₀ T₁ (T₀ j)) +
          (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
      intro j
      rw [← sum_iid_update_eq D₀ j (fun T₀ x => g T₀ T₁ x)]
      calc ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal * ∑ x : α, (D₀ x).toReal * g T₀ T₁ x
          ≤ ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal *
              ∑ x : α, (D₀ x).toReal *
                (g (Function.update T₀ j x) T₁ x + (2 * k + 1 : ℝ) / (ℓ : ℝ)) :=
            Finset.sum_le_sum fun T₀ _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep T₀ T₁ x j)
                ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
        _ = (∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal *
              ∑ x : α, (D₀ x).toReal * g (Function.update T₀ j x) T₁ x) +
            (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
    have havg : (ℓ : ℝ) *
        (∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal * ∑ x : α, (D₀ x).toReal * g T₀ T₁ x) ≤
        (∑ j : Fin ℓ, ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal * g T₀ T₁ (T₀ j)) +
          (ℓ : ℝ) * ((2 * k + 1 : ℝ) / (ℓ : ℝ)) := by
      calc (ℓ : ℝ) * _ = ∑ _j : Fin ℓ,
              (∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal *
                ∑ x : α, (D₀ x).toReal * g T₀ T₁ x) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ j : Fin ℓ,
              ((∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal * g T₀ T₁ (T₀ j)) +
                (2 * k + 1 : ℝ) / (ℓ : ℝ)) := Finset.sum_le_sum fun j _ => hle_j j
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have hswap_j : (∑ j : Fin ℓ, ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal * g T₀ T₁ (T₀ j)) /
        (ℓ : ℝ) ≤ δ := by
      rw [Finset.sum_comm, Finset.sum_div]
      calc ∑ T₀ : Fin ℓ → α, (∑ j : Fin ℓ, (PMF.iid D₀ ℓ T₀).toReal * g T₀ T₁ (T₀ j)) / (ℓ : ℝ)
          = ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal *
              ((∑ j : Fin ℓ, g T₀ T₁ (T₀ j)) / (ℓ : ℝ)) := by
            refine Finset.sum_congr rfl fun T₀ _ => by rw [← Finset.mul_sum, mul_div_assoc]
        _ ≤ ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal * δ :=
            Finset.sum_le_sum fun T₀ _ =>
              mul_le_mul_of_nonneg_left (havg_ds T₀ T₁) ENNReal.toReal_nonneg
        _ = δ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    have hdiv := (le_div_iff₀' hℓ_pos).mpr havg
    rw [add_div, mul_div_cancel_left₀ _ hℓ_pos.ne'] at hdiv
    linarith
  calc ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal *
        ∑ T₁ : Fin ℓ → α, (PMF.iid D₁ ℓ T₁).toReal *
          ∑ x : α, (D₀ x).toReal * g T₀ T₁ x
      = ∑ T₁ : Fin ℓ → α, (PMF.iid D₁ ℓ T₁).toReal *
          ∑ T₀ : Fin ℓ → α, (PMF.iid D₀ ℓ T₀).toReal *
            ∑ x : α, (D₀ x).toReal * g T₀ T₁ x := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun T₁ _ => Finset.sum_congr rfl fun T₀ _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
    _ ≤ ∑ T₁ : Fin ℓ → α, (PMF.iid D₁ ℓ T₁).toReal * (δ + (2 * k + 1 : ℝ) / (ℓ : ℝ)) :=
        Finset.sum_le_sum fun T₁ _ =>
          mul_le_mul_of_nonneg_left (hforT1 T₁) ENNReal.toReal_nonneg
    _ = δ + (2 * k + 1 : ℝ) / (ℓ : ℝ) := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
    _ ≤ δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
        have hnn : (0 : ℝ) ≤ (2 * k + 1 : ℝ) / (ℓ : ℝ) := by positivity
        rw [mul_div_assoc]
        linarith

/-- Single-distribution empirical stability (Drucker [13, Lemma 6.3], used for Lemma 34):
if `F : (Fin (k + 1) → α) → PMF β` satisfies single-distribution `δ`-stability over all `P`,
then `E_{T ← D^ℓ, x ← D}[Δ(F(U_T^k, x); F(U_T^{k+1}))] ≤ δ + 2 * (k + 1) / ℓ`. -/
theorem proposition40_single {k ℓ : ℕ} [NeZero ℓ] {α β : Type*} [Fintype α] [Fintype β]
    (F : (Fin (k + 1) → α) → PMF β) {δ : ℝ}
    (hds : ∀ P : PMF α,
      ∑ x : α, (P x).toReal * dist (evalPermSingleInsert F P x) (evalPermSingle F P) ≤ δ)
    (D : PMF α) :
    ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal *
      ∑ x : α, (D x).toReal *
        dist (evalPermSingleInsert F (empiricalPMF T) x) (evalPermSingle F (empiricalPMF T)) ≤
      δ + 2 * (k + 1 : ℝ) / (ℓ : ℝ) := by
  classical
  let g : (Fin ℓ → α) → α → ℝ := fun T x =>
    dist (evalPermSingleInsert F (empiricalPMF T) x) (evalPermSingle F (empiricalPMF T))
  have hstep : ∀ (T : Fin ℓ → α) (x : α) (j : Fin ℓ),
      g T x ≤ g (Function.update T j x) x + (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
    intro T x j
    dsimp only [g]
    have hu1 : dist (evalPermSingleInsert F (empiricalPMF T) x)
        (evalPermSingleInsert F (empiricalPMF (Function.update T j x)) x) ≤ (k : ℝ) / (ℓ : ℝ) := by
      have h1 := PMF.dist_bind_le (PMF.iid (empiricalPMF T) k)
        (PMF.iid (empiricalPMF (Function.update T j x)) k) (fun xs => evalPerm F (Fin.cons x xs))
      have h2 := PMF.dist_iid_le (empiricalPMF T) (empiricalPMF (Function.update T j x)) k
      have h3 := dist_empiricalPMF_update_le T j x
      calc dist _ _ ≤ (k : ℝ) * (1 / (ℓ : ℝ)) :=
            h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
        _ = (k : ℝ) / (ℓ : ℝ) := by ring
    have hu2 : dist (evalPermSingle F (empiricalPMF T))
        (evalPermSingle F (empiricalPMF (Function.update T j x))) ≤ (k + 1 : ℝ) / (ℓ : ℝ) := by
      have h1 := PMF.dist_bind_le (PMF.iid (empiricalPMF T) (k + 1))
        (PMF.iid (empiricalPMF (Function.update T j x)) (k + 1)) (evalPerm F)
      have h2 := PMF.dist_iid_le (empiricalPMF T) (empiricalPMF (Function.update T j x)) (k + 1)
      have h3 := dist_empiricalPMF_update_le T j x
      calc dist _ _ ≤ ((k + 1 : ℕ) : ℝ) * (1 / (ℓ : ℝ)) :=
            h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
        _ = (k + 1 : ℝ) / (ℓ : ℝ) := by push_cast; ring
    have ht1 := dist_triangle
      (evalPermSingleInsert F (empiricalPMF T) x)
      (evalPermSingleInsert F (empiricalPMF (Function.update T j x)) x)
      (evalPermSingle F (empiricalPMF T))
    have ht2 := dist_triangle
      (evalPermSingleInsert F (empiricalPMF (Function.update T j x)) x)
      (evalPermSingle F (empiricalPMF (Function.update T j x)))
      (evalPermSingle F (empiricalPMF T))
    rw [dist_comm (evalPermSingle F (empiricalPMF (Function.update T j x)))] at ht2
    have hsum_frac : (k : ℝ) / (ℓ : ℝ) + (k + 1 : ℝ) / (ℓ : ℝ) = (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
      ring
    linarith
  have havg_ds : ∀ T : Fin ℓ → α, (∑ j : Fin ℓ, g T (T j)) / (ℓ : ℝ) ≤ δ := by
    intro T
    rw [← sum_empiricalPMF_eq_avg T (g T)]
    exact hds (empiricalPMF T)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hle_j : ∀ j : Fin ℓ,
      ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * ∑ x : α, (D x).toReal * g T x ≤
      (∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * g T (T j)) + (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
    intro j
    rw [← sum_iid_update_eq D j g]
    calc ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * ∑ x : α, (D x).toReal * g T x
        ≤ ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal *
            ∑ x : α, (D x).toReal * (g (Function.update T j x) x + (2 * k + 1 : ℝ) / (ℓ : ℝ)) :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hstep T x j)
              ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
      _ = (∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal *
            ∑ x : α, (D x).toReal * g (Function.update T j x) x) +
          (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have havg : (ℓ : ℝ) *
      (∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * ∑ x : α, (D x).toReal * g T x) ≤
      (∑ j : Fin ℓ, ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * g T (T j)) +
        (ℓ : ℝ) * ((2 * k + 1 : ℝ) / (ℓ : ℝ)) := by
    calc (ℓ : ℝ) * _ = ∑ _j : Fin ℓ,
            (∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * ∑ x : α, (D x).toReal * g T x) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin ℓ,
            ((∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * g T (T j)) + (2 * k + 1 : ℝ) / (ℓ : ℝ)) :=
          Finset.sum_le_sum fun j _ => hle_j j
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have hswap_j : (∑ j : Fin ℓ, ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * g T (T j)) / (ℓ : ℝ) ≤
      δ := by
    rw [Finset.sum_comm, Finset.sum_div]
    calc ∑ T : Fin ℓ → α, (∑ j : Fin ℓ, (PMF.iid D ℓ T).toReal * g T (T j)) / (ℓ : ℝ)
        = ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * ((∑ j : Fin ℓ, g T (T j)) / (ℓ : ℝ)) := by
          refine Finset.sum_congr rfl fun T _ => by rw [← Finset.mul_sum, mul_div_assoc]
      _ ≤ ∑ T : Fin ℓ → α, (PMF.iid D ℓ T).toReal * δ :=
          Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (havg_ds T) ENNReal.toReal_nonneg
      _ = δ := by rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
  have hdiv := (le_div_iff₀' hℓ_pos).mpr havg
  rw [add_div, mul_div_cancel_left₀ _ hℓ_pos.ne'] at hdiv
  have h2k : (2 * k + 1 : ℝ) / (ℓ : ℝ) ≤ 2 * (k + 1 : ℝ) / (ℓ : ℝ) := by
    gcongr; linarith
  linarith

/-! ### Lipton–Young small-support minimax theorem and Proposition 38 -/

/-- **Lipton–Young Small-Support Minimax Theorem** ([22, Theorem 2]): given a finite zero-sum
game with payoffs `M : I → J → [0, 1]` where for every mixed strategy of Player 2 there exists
a mixed strategy of Player 1 achieving expected payoff `≤ v`, for any `ν > 0` and integer `N > 0`
satisfying `|J| * exp(-2 * N * ν^2) < 1`, there exists an `N`-element multiset `T : Fin N → I`
whose uniform strategy achieves payoff `≤ v + ν` against every pure move `j : J`. -/
theorem exists_small_support_minimax {I J : Type*} [Fintype I] [Nonempty I]
    [Fintype J] [Nonempty J] (M : I → J → ℝ)
    (hM : ∀ i j, M i j ∈ Set.Icc (0 : ℝ) 1) {v ν : ℝ} (hν : 0 < ν)
    (hgame : ∀ q : J → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j = 1) →
      ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        ∑ i, ∑ j, p i * q j * M i j ≤ v)
    {N : ℕ} (hN_pos : 0 < N)
    (hN : (Fintype.card J : ℝ) * Real.exp (-2 * (N : ℝ) * ν ^ 2) < 1) :
    ∃ T : Fin N → I, ∀ j : J, (∑ r : Fin N, M (T r) j) / (N : ℝ) ≤ v + ν := by
  classical
  obtain ⟨val, ⟨pStar, hpStar_ub⟩, ⟨qStar, hq_lb⟩⟩ := Cslib.Probability.exists_isMinimaxValue M
  have hq0 : ∀ j : J, 0 ≤ qStar.weights j := qStar.weights_nonneg
  have hq1 : ∑ j : J, qStar.weights j = 1 := by
    rw [← qStar.total, Finsupp.sum_fintype _ _ (by simp)]
  obtain ⟨pResp, hp0, hp1, hresp⟩ := hgame (fun j => qStar.weights j) hq0 hq1
  have hval_le : val ≤ v := by
    calc val = ∑ i : I, pResp i * val := by rw [← Finset.sum_mul, hp1, one_mul]
      _ ≤ ∑ i : I, pResp i * ∑ j : J, qStar.weights j * M i j :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq_lb i) (hp0 i)
      _ = ∑ i : I, ∑ j : J, pResp i * qStar.weights j * M i j := by
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; congr 1; funext j; ring
      _ ≤ v := hresp
  let pPMF : PMF I := PMF.ofStdSimplex pStar
  have hpPMF_toReal : ∀ i, (pPMF i).toReal = pStar.weights i := PMF.toReal_ofStdSimplex pStar
  let μ : PMF (Fin N → I) := PMF.pi (fun _ : Fin N => pPMF)
  let bad (j : J) : Set (Fin N → I) := {T | v + ν < (∑ r : Fin N, M (T r) j) / (N : ℝ)}
  have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hbad_le : ∀ j : J,
      (μ.toOuterMeasure (bad j)).toReal ≤ Real.exp (-2 * N * ν ^ 2) := by
    intro j
    have hmean : ∑ i : I, (pPMF i).toReal * M i j ≤ v := by
      simp_rw [hpPMF_toReal]
      exact (hpStar_ub j).trans hval_le
    have hhoeff := PMF.pi_sum_ge_mean_add_card_mul (p := fun _ : Fin N => pPMF)
      (score := fun _ i => M i j) (fun _ i _ => hM i j) hν.le
    have hsub : bad j ⊆ {T | (∑ _r : Fin N, ∑ i : I, (pPMF i).toReal * M i j) +
        (Fintype.card (Fin N) : ℝ) * ν ≤ ∑ r : Fin N, M (T r) j} := by
      intro T hT
      simp only [bad, Set.mem_ofPred_eq] at hT
      simp only [Set.mem_ofPred_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have h1 := (lt_div_iff₀ hN_real).mp hT
      have h2 : (N : ℝ) * (∑ i : I, (pPMF i).toReal * M i j) ≤ (N : ℝ) * v :=
        mul_le_mul_of_nonneg_left hmean hN_real.le
      linarith
    have hcard_eq : Real.exp (-2 * (Fintype.card (Fin N) : ℝ) * ν ^ 2) =
        Real.exp (-2 * (N : ℝ) * ν ^ 2) := by
      congr 1; simp [Fintype.card_fin]
    calc (μ.toOuterMeasure (bad j)).toReal
        ≤ (μ.toOuterMeasure {T | (∑ _r : Fin N, ∑ i : I, (pPMF i).toReal * M i j) +
            (Fintype.card (Fin N) : ℝ) * ν ≤ ∑ r : Fin N, M (T r) j}).toReal :=
          ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (μ.toOuterMeasure.mono hsub)
      _ ≤ Real.exp (-2 * (Fintype.card (Fin N) : ℝ) * ν ^ 2) := hhoeff
      _ = Real.exp (-2 * (N : ℝ) * ν ^ 2) := hcard_eq
  have hunion : (μ.toOuterMeasure (⋃ j : J, bad j)).toReal < 1 := by
    have hsub_union : μ.toOuterMeasure (⋃ j : J, bad j) ≤ ∑ j : J, μ.toOuterMeasure (bad j) := by
      simp only [PMF.toOuterMeasure_apply, tsum_fintype, Set.indicator_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun T _ => ?_
      by_cases hT : T ∈ ⋃ j : J, bad j
      · simp only [hT, ↓reduceIte]
        obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hT
        calc μ T = (if T ∈ bad j₀ then μ T else 0) := by simp [hj₀]
          _ ≤ ∑ j : J, if T ∈ bad j then μ T else 0 :=
              Finset.single_le_sum (f := fun j => if T ∈ bad j then μ T else 0)
                (fun _ _ => bot_le) (Finset.mem_univ j₀)
      · simp [hT]
    calc (μ.toOuterMeasure (⋃ j : J, bad j)).toReal
        ≤ (∑ j : J, μ.toOuterMeasure (bad j)).toReal :=
          ENNReal.toReal_mono (ne_of_lt (ENNReal.sum_lt_top.mpr fun j _ =>
            lt_top_iff_ne_top.mpr (PMF.toOuterMeasure_ne_top _ _))) hsub_union
      _ = ∑ j : J, (μ.toOuterMeasure (bad j)).toReal :=
          ENNReal.toReal_sum fun j _ => PMF.toOuterMeasure_ne_top _ _
      _ ≤ ∑ _j : J, Real.exp (-2 * (N : ℝ) * ν ^ 2) :=
          Finset.sum_le_sum fun j _ => hbad_le j
      _ = (Fintype.card J : ℝ) * Real.exp (-2 * (N : ℝ) * ν ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < 1 := hN
  have hex : ∃ T : Fin N → I, T ∉ ⋃ j : J, bad j := by
    by_contra! hall
    have huniv : (⋃ j : J, bad j) = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, PMF.toOuterMeasure_apply] at hunion
    simp only [Set.indicator_univ, μ.tsum_coe, ENNReal.toReal_one] at hunion
    exact lt_irrefl _ hunion
  obtain ⟨T, hT⟩ := hex
  refine ⟨T, fun j => ?_⟩
  have hnot : T ∉ bad j := fun h => hT (Set.mem_iUnion.mpr ⟨j, h⟩)
  exact le_of_not_gt hnot

/-- Helper pushing an expectation along an injective map between finite types. -/
private theorem sum_map_toReal_mul {α β : Type*} [Fintype α] [Fintype β]
    (D : PMF α) {emb : α → β} (hemb : Function.Injective emb) (f : β → ℝ) :
    ∑ x : β, (D.map emb x).toReal * f x = ∑ a : α, (D a).toReal * f (emb a) := by
  classical
  calc ∑ x : β, (D.map emb x).toReal * f x
      = ∑ x ∈ Finset.univ.image emb, (D.map emb x).toReal * f x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        have h0 : D.map emb x = 0 := by
          rw [PMF.map_apply, tsum_fintype]
          refine Finset.sum_eq_zero fun a _ => ?_
          have hne : x ≠ emb a := fun hEq =>
            hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, hEq.symm⟩)
          simp [hne]
        simp [h0]
    _ = ∑ a : α, (D.map emb (emb a)).toReal * f (emb a) :=
        Finset.sum_image fun _ _ _ _ h => hemb h
    _ = ∑ a : α, (D a).toReal * f (emb a) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [PMF.map_apply, tsum_eq_single a (fun b hb => by
          have hne : emb a ≠ emb b := fun hEq => hb (hemb hEq.symm)
          simp [hne])]
        simp

/-- **Proposition 38 (combinatorial small-support multiset core)**: if `F` is `δ`-DS over all
pairs of distributions on `BitString n`, `S₀ S₁ : Set (BitString n)` are disjoint and nonempty,
`ℓ > 0`, `ν > 0`, and `N > 0` satisfies `2^n * exp(-2 * N * ν^2) < 1`, then there exists
an `N`-element list `K : Fin N → (Fin ℓ → BitString n) × (Fin ℓ → BitString n)` supported in
`S₀^ℓ × S₁^ℓ` such that for all `x ∈ S₀` and all `x ∈ S₁`, the uniform average TV distance over
`K` is at most `δ + 2m / ℓ + ν`. -/
theorem proposition38 {k n ℓ N : ℕ} [NeZero ℓ] {β : Type*} [Fintype β]
    (F : (Fin (2 * k + 1) → BitString n) → PMF β) {δ ν : ℝ} (hν : 0 < ν)
    (hds : ∀ P Q : PMF (BitString n), IsDistStable F P Q δ)
    {S₀ S₁ : Set (BitString n)} (hdisj : Disjoint S₀ S₁)
    (hS₀ : S₀.Nonempty) (hS₁ : S₁.Nonempty)
    (hN_pos : 0 < N)
    (hN : ((2 : ℝ) ^ n) * Real.exp (-2 * (N : ℝ) * ν ^ 2) < 1) :
    ∃ K : Fin N → (Fin ℓ → BitString n) × (Fin ℓ → BitString n),
      (∀ r i, (K r).1 i ∈ S₀) ∧
      (∀ r i, (K r).2 i ∈ S₁) ∧
      (∀ x ∈ S₀,
        (∑ r : Fin N, dist (evalPermPairInsert F (empiricalPMF (K r).1) (empiricalPMF (K r).2) x)
          (evalPermPair F (empiricalPMF (K r).1) (empiricalPMF (K r).2))) / (N : ℝ) ≤
          δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ) + ν) ∧
      (∀ x ∈ S₁,
        (∑ r : Fin N, dist (evalPermPairInsert F (empiricalPMF (K r).2) (empiricalPMF (K r).1) x)
          (evalPermPair F (empiricalPMF (K r).2) (empiricalPMF (K r).1))) / (N : ℝ) ≤
          δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ) + ν) := by
  classical
  let I : Type := (Fin ℓ → {x // x ∈ S₀}) × (Fin ℓ → {x // x ∈ S₁})
  let J : Type := {x : BitString n // x ∈ S₀ ∪ S₁}
  have : Nonempty {x // x ∈ S₀} := ⟨⟨hS₀.choose, hS₀.choose_spec⟩⟩
  have : Nonempty {x // x ∈ S₁} := ⟨⟨hS₁.choose, hS₁.choose_spec⟩⟩
  have : Nonempty I := inferInstance
  have : Nonempty J := ⟨⟨hS₀.choose, Or.inl hS₀.choose_spec⟩⟩
  let toPair : I → (Fin ℓ → BitString n) × (Fin ℓ → BitString n) :=
    fun p => (fun i => (p.1 i).1, fun i => (p.2 i).1)
  let M : I → J → ℝ := fun p j =>
    if j.1 ∈ S₀ then
      dist (evalPermPairInsert F (empiricalPMF (toPair p).1) (empiricalPMF (toPair p).2) j.1)
        (evalPermPair F (empiricalPMF (toPair p).1) (empiricalPMF (toPair p).2))
    else
      dist (evalPermPairInsert F (empiricalPMF (toPair p).2) (empiricalPMF (toPair p).1) j.1)
        (evalPermPair F (empiricalPMF (toPair p).2) (empiricalPMF (toPair p).1))
  have hM : ∀ p j, M p j ∈ Set.Icc (0 : ℝ) 1 := fun p j => by
    dsimp only [M]
    split_ifs <;> exact ⟨dist_nonneg, PMF.dist_le_one _ _⟩
  have hcardJ : (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : Fintype.card J ≤ Fintype.card (BitString n) := Fintype.card_subtype_le _
    have h2 : Fintype.card (BitString n) = 2 ^ n := by simp [BitString, Fintype.card_bool]
    rw [h2] at h1
    exact_mod_cast h1
  have hN' : (Fintype.card J : ℝ) * Real.exp (-2 * (N : ℝ) * ν ^ 2) < 1 :=
    (mul_le_mul_of_nonneg_right hcardJ (Real.exp_pos _).le).trans_lt hN
  have hgame : ∀ q : J → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j = 1) →
      ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        ∑ i, ∑ j, p i * q j * M i j ≤ δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ) := by
    intro q hq0 hq1
    let w₀ : ℝ := ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∈ S₀), q j
    let w₁ : ℝ := ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∉ S₀), q j
    have hw0_nn : 0 ≤ w₀ := Finset.sum_nonneg fun j _ => hq0 j
    have hw1_nn : 0 ≤ w₁ := Finset.sum_nonneg fun j _ => hq0 j
    have hw_sum : w₀ + w₁ = 1 := by
      dsimp only [w₀, w₁]
      rw [Finset.sum_filter_add_sum_filter_not, hq1]
    let D₀Sub : PMF {x // x ∈ S₀} :=
      if hw0 : w₀ = 0 then PMF.pure ⟨hS₀.choose, hS₀.choose_spec⟩
      else PMF.ofFintype (fun a : {x // x ∈ S₀} =>
          ENNReal.ofReal (q ⟨a.1, Or.inl a.2⟩ / w₀)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => div_nonneg (hq0 _) hw0_nn)]
        have hsum : ∑ a : {x // x ∈ S₀}, q ⟨a.1, Or.inl a.2⟩ / w₀ = 1 := by
          rw [← Finset.sum_div]
          have hbij : ∑ a : {x // x ∈ S₀}, q ⟨a.1, Or.inl a.2⟩ = w₀ := by
            dsimp only [w₀]
            refine Finset.sum_bij (fun a _ => ⟨a.1, Or.inl a.2⟩) ?_ ?_ ?_ ?_
            · intro a _; simp [a.2]
            · intro a₁ _ a₂ _ h; exact Subtype.ext (congrArg (fun j : J => j.1) h)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Subtype.ext rfl⟩
            · intro _ _; rfl
          rw [hbij, div_self hw0]
        rw [hsum, ENNReal.ofReal_one])
    let D₁Sub : PMF {x // x ∈ S₁} :=
      if hw1 : w₁ = 0 then PMF.pure ⟨hS₁.choose, hS₁.choose_spec⟩
      else PMF.ofFintype (fun b : {x // x ∈ S₁} =>
          ENNReal.ofReal (q ⟨b.1, Or.inr b.2⟩ / w₁)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => div_nonneg (hq0 _) hw1_nn)]
        have hsum : ∑ b : {x // x ∈ S₁}, q ⟨b.1, Or.inr b.2⟩ / w₁ = 1 := by
          rw [← Finset.sum_div]
          have hbij : ∑ b : {x // x ∈ S₁}, q ⟨b.1, Or.inr b.2⟩ = w₁ := by
            dsimp only [w₁]
            refine Finset.sum_bij (fun b _ => ⟨b.1, Or.inr b.2⟩) ?_ ?_ ?_ ?_
            · intro b _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Set.disjoint_right.mp hdisj b.2
            · intro b₁ _ b₂ _ h; exact Subtype.ext (congrArg (fun j : J => j.1) h)
            · intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              have hS1j : j.1 ∈ S₁ := j.2.resolve_left hj
              exact ⟨⟨j.1, hS1j⟩, Finset.mem_univ _, Subtype.ext rfl⟩
            · intro _ _; rfl
          rw [hbij, div_self hw1]
        rw [hsum, ENNReal.ofReal_one])
    let pPMF : PMF I := (PMF.iid D₀Sub ℓ).bind fun T₀ => (PMF.iid D₁Sub ℓ).map (T₀, ·)
    refine ⟨fun i => (pPMF i).toReal, fun _ => ENNReal.toReal_nonneg, PMF.sum_toReal pPMF, ?_⟩
    let D₀ : PMF (BitString n) := D₀Sub.map Subtype.val
    let D₁ : PMF (BitString n) := D₁Sub.map Subtype.val
    have hp_apply : ∀ a b, (pPMF (a, b)).toReal =
        (PMF.iid D₀Sub ℓ a).toReal * (PMF.iid D₁Sub ℓ b).toReal := by
      intro a b
      have h : pPMF (a, b) = PMF.iid D₀Sub ℓ a * PMF.iid D₁Sub ℓ b := by
        dsimp only [pPMF]
        rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single a]
        · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
          · simp
          · intro y _ hy
            have hne : (a, b) ≠ (a, y) := fun hEq => hy (congrArg Prod.snd hEq).symm
            simp [hne]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro x _ hxa
          have h0 : (PMF.iid D₁Sub ℓ).map (x, ·) (a, b) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun y _ => ?_
            have hne : (a, b) ≠ (x, y) := fun hEq => hxa (congrArg Prod.fst hEq).symm
            simp [hne]
          simp [h0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [h, ENNReal.toReal_mul]
    have hiid_push : ∀ {S : Set (BitString n)} (DSub : PMF {x // x ∈ S})
        (f : (Fin ℓ → BitString n) → ℝ),
        ∑ T : Fin ℓ → {x // x ∈ S}, (PMF.iid DSub ℓ T).toReal * f (fun r => (T r).1) =
        ∑ T : Fin ℓ → BitString n, (PMF.iid (DSub.map Subtype.val) ℓ T).toReal * f T := by
      intro S DSub f
      rw [PMF.iid_map]
      exact (sum_map_toReal_mul (PMF.iid DSub ℓ)
        (fun _ _ h => funext fun r => Subtype.ext (congrFun h r)) f).symm
    have hpart0 : ∑ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∈ S₀),
        (pPMF i).toReal * q j * M i j ≤ w₀ * (δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ)) := by
      by_cases hw0 : w₀ = 0
      · have hqz : ∀ j ∈ Finset.univ.filter (fun j : J => j.1 ∈ S₀), q j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hq0 j).mp hw0
        have hzero : ∑ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∈ S₀),
            (pPMF i).toReal * q j * M i j = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun j hj => by simp [hqz j hj]
        rw [hzero, hw0, zero_mul]
      · have hrew : ∑ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∈ S₀),
            (pPMF i).toReal * q j * M i j =
            w₀ * ∑ T₀ : Fin ℓ → BitString n, (PMF.iid D₀ ℓ T₀).toReal *
              ∑ T₁ : Fin ℓ → BitString n, (PMF.iid D₁ ℓ T₁).toReal *
                ∑ x : BitString n, (D₀ x).toReal *
                  dist (evalPermPairInsert F (empiricalPMF T₀) (empiricalPMF T₁) x)
                    (evalPermPair F (empiricalPMF T₀) (empiricalPMF T₁)) := by
          rw [Fintype.sum_prod_type]
          simp_rw [hp_apply]
          have hinner_j : ∀ (T₀ : Fin ℓ → {x // x ∈ S₀}) (T₁ : Fin ℓ → {x // x ∈ S₁}),
              ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∈ S₀),
                (PMF.iid D₀Sub ℓ T₀).toReal * (PMF.iid D₁Sub ℓ T₁).toReal * q j * M (T₀, T₁) j =
              w₀ * ((PMF.iid D₀Sub ℓ T₀).toReal * ((PMF.iid D₁Sub ℓ T₁).toReal *
                ∑ x : BitString n, (D₀ x).toReal *
                  dist (evalPermPairInsert F (empiricalPMF (fun r => (T₀ r).1))
                    (empiricalPMF (fun r => (T₁ r).1)) x)
                    (evalPermPair F (empiricalPMF (fun r => (T₀ r).1))
                      (empiricalPMF (fun r => (T₁ r).1))))) := by
            intro T₀ T₁
            have hDx : ∑ x : BitString n, (D₀ x).toReal *
                dist (evalPermPairInsert F (empiricalPMF (fun r => (T₀ r).1))
                  (empiricalPMF (fun r => (T₁ r).1)) x)
                  (evalPermPair F (empiricalPMF (fun r => (T₀ r).1))
                    (empiricalPMF (fun r => (T₁ r).1))) =
                (∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∈ S₀),
                  q j * M (T₀, T₁) j) / w₀ := by
              rw [sum_map_toReal_mul D₀Sub Subtype.val_injective, Finset.sum_div]
              refine Finset.sum_bij (fun a _ => ⟨a.1, Or.inl a.2⟩) ?_ ?_ ?_ ?_
              · intro a _; simp [a.2]
              · intro a₁ _ a₂ _ h; exact Subtype.ext (congrArg (fun j : J => j.1) h)
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Subtype.ext rfl⟩
              · intro a _
                have hDval : (D₀Sub a).toReal = q ⟨a.1, Or.inl a.2⟩ / w₀ := by
                  simp only [D₀Sub, hw0, ↓reduceDIte, PMF.ofFintype_apply]
                  exact ENNReal.toReal_ofReal (div_nonneg (hq0 _) hw0_nn)
                rw [hDval]
                simp only [M, toPair, a.2, ↓reduceIte]
                ring
            rw [hDx]
            field_simp [hw0]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hinner_j, ← Finset.mul_sum]
          congr 1
          rw [← hiid_push D₀Sub]
          refine Finset.sum_congr rfl fun T₀ _ => ?_
          congr 1
          exact hiid_push D₁Sub (fun T₁ => ∑ x : BitString n, (D₀ x).toReal *
            dist (evalPermPairInsert F (empiricalPMF (fun r => (T₀ r).1)) (empiricalPMF T₁) x)
              (evalPermPair F (empiricalPMF (fun r => (T₀ r).1)) (empiricalPMF T₁)))
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (proposition40 F hds D₀ D₁) hw0_nn
    have hpart1 : ∑ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∉ S₀),
        (pPMF i).toReal * q j * M i j ≤ w₁ * (δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ)) := by
      by_cases hw1 : w₁ = 0
      · have hqz : ∀ j ∈ Finset.univ.filter (fun j : J => j.1 ∉ S₀), q j = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hq0 j).mp hw1
        have hzero : ∑ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∉ S₀),
            (pPMF i).toReal * q j * M i j = 0 :=
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun j hj => by simp [hqz j hj]
        rw [hzero, hw1, zero_mul]
      · have hrew : ∑ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∉ S₀),
            (pPMF i).toReal * q j * M i j =
            w₁ * ∑ T₁ : Fin ℓ → BitString n, (PMF.iid D₁ ℓ T₁).toReal *
              ∑ T₀ : Fin ℓ → BitString n, (PMF.iid D₀ ℓ T₀).toReal *
                ∑ x : BitString n, (D₁ x).toReal *
                  dist (evalPermPairInsert F (empiricalPMF T₁) (empiricalPMF T₀) x)
                    (evalPermPair F (empiricalPMF T₁) (empiricalPMF T₀)) := by
          rw [Fintype.sum_prod_type_right]
          simp_rw [hp_apply]
          have hinner_j : ∀ (T₁ : Fin ℓ → {x // x ∈ S₁}) (T₀ : Fin ℓ → {x // x ∈ S₀}),
              ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∉ S₀),
                (PMF.iid D₀Sub ℓ T₀).toReal * (PMF.iid D₁Sub ℓ T₁).toReal * q j * M (T₀, T₁) j =
              w₁ * ((PMF.iid D₁Sub ℓ T₁).toReal * ((PMF.iid D₀Sub ℓ T₀).toReal *
                ∑ x : BitString n, (D₁ x).toReal *
                  dist (evalPermPairInsert F (empiricalPMF (fun r => (T₁ r).1))
                    (empiricalPMF (fun r => (T₀ r).1)) x)
                    (evalPermPair F (empiricalPMF (fun r => (T₁ r).1))
                      (empiricalPMF (fun r => (T₀ r).1))))) := by
            intro T₁ T₀
            have hDx : ∑ x : BitString n, (D₁ x).toReal *
                dist (evalPermPairInsert F (empiricalPMF (fun r => (T₁ r).1))
                  (empiricalPMF (fun r => (T₀ r).1)) x)
                  (evalPermPair F (empiricalPMF (fun r => (T₁ r).1))
                    (empiricalPMF (fun r => (T₀ r).1))) =
                (∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∉ S₀),
                  q j * M (T₀, T₁) j) / w₁ := by
              rw [sum_map_toReal_mul D₁Sub Subtype.val_injective, Finset.sum_div]
              refine Finset.sum_bij (fun b _ => ⟨b.1, Or.inr b.2⟩) ?_ ?_ ?_ ?_
              · intro b _
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact Set.disjoint_right.mp hdisj b.2
              · intro b₁ _ b₂ _ h; exact Subtype.ext (congrArg (fun j : J => j.1) h)
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact ⟨⟨j.1, j.2.resolve_left hj⟩, Finset.mem_univ _, Subtype.ext rfl⟩
              · intro b _
                have hDval : (D₁Sub b).toReal = q ⟨b.1, Or.inr b.2⟩ / w₁ := by
                  simp only [D₁Sub, hw1, ↓reduceDIte, PMF.ofFintype_apply]
                  exact ENNReal.toReal_ofReal (div_nonneg (hq0 _) hw1_nn)
                have hnot0 : b.1 ∉ S₀ := Set.disjoint_right.mp hdisj b.2
                rw [hDval]
                simp only [M, toPair, hnot0, ↓reduceIte]
                ring
            rw [hDx]
            field_simp [hw1]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
          simp_rw [hinner_j, ← Finset.mul_sum]
          congr 1
          rw [← hiid_push D₁Sub]
          refine Finset.sum_congr rfl fun T₁ _ => ?_
          congr 1
          exact hiid_push D₀Sub (fun T₀ => ∑ x : BitString n, (D₁ x).toReal *
            dist (evalPermPairInsert F (empiricalPMF (fun r => (T₁ r).1)) (empiricalPMF T₀) x)
              (evalPermPair F (empiricalPMF (fun r => (T₁ r).1)) (empiricalPMF T₀)))
        rw [hrew]
        exact mul_le_mul_of_nonneg_left (proposition40 F hds D₁ D₀) hw1_nn
    have hsplit : ∑ i : I, ∑ j : J, (pPMF i).toReal * q j * M i j =
        (∑ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∈ S₀),
          (pPMF i).toReal * q j * M i j) +
        (∑ i : I, ∑ j ∈ Finset.univ.filter (fun j : J => j.1 ∉ S₀),
          (pPMF i).toReal * q j * M i j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ =>
        (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    calc _ ≤ w₀ * (δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ)) +
            w₁ * (δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ)) := add_le_add hpart0 hpart1
      _ = (w₀ + w₁) * (δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ)) := by ring
      _ = δ + 2 * (2 * k + 1 : ℝ) / (ℓ : ℝ) := by rw [hw_sum, one_mul]
  obtain ⟨T, hT⟩ := exists_small_support_minimax M hM hν hgame hN_pos hN'
  refine ⟨fun r => toPair (T r), fun r i => ((T r).1 i).2, fun r i => ((T r).2 i).2, ?_, ?_⟩
  · intro x hx
    have h := hT ⟨x, Or.inl hx⟩
    simpa only [M, hx, ↓reduceIte] using h
  · intro x hx
    have h := hT ⟨x, Or.inr hx⟩
    have hnot : x ∉ S₀ := Set.disjoint_right.mp hdisj hx
    simpa only [M, hnot, ↓reduceIte] using h

/-- Single-distribution small-support minimax (Drucker [13, Lemmas 6.4–6.5], used for Lemma 34):
given a single-distribution `δ`-stable channel `F : (Fin (k + 1) → BitString n) → PMF β`,
nonempty `S₀ : Set (BitString n)`, `ℓ > 0`, `ν > 0`, and `N > 0` with
`2^n * exp(-2 * N * ν^2) < 1`, there exists `K : Fin N → (Fin ℓ → BitString n)` supported in `S₀^ℓ`
with uniform average distance `≤ δ + 2 * (k + 1) / ℓ + ν` for every `x ∈ S₀`. -/
theorem proposition38_single {k n ℓ N : ℕ} [NeZero ℓ] {β : Type*} [Fintype β]
    (F : (Fin (k + 1) → BitString n) → PMF β) {δ ν : ℝ} (hν : 0 < ν)
    (hds : ∀ P : PMF (BitString n),
      ∑ x : BitString n, (P x).toReal *
        dist (evalPermSingleInsert F P x) (evalPermSingle F P) ≤ δ)
    {S₀ : Set (BitString n)} (hS₀ : S₀.Nonempty)
    (hN_pos : 0 < N)
    (hN : ((2 : ℝ) ^ n) * Real.exp (-2 * (N : ℝ) * ν ^ 2) < 1) :
    ∃ K : Fin N → (Fin ℓ → BitString n),
      (∀ r i, K r i ∈ S₀) ∧
      ∀ x ∈ S₀,
        (∑ r : Fin N, dist (evalPermSingleInsert F (empiricalPMF (K r)) x)
          (evalPermSingle F (empiricalPMF (K r)))) / (N : ℝ) ≤
          δ + 2 * (k + 1 : ℝ) / (ℓ : ℝ) + ν := by
  classical
  let I : Type := Fin ℓ → {x // x ∈ S₀}
  let J : Type := {x : BitString n // x ∈ S₀}
  have : Nonempty J := ⟨⟨hS₀.choose, hS₀.choose_spec⟩⟩
  have : Nonempty I := inferInstance
  let toTuple : I → (Fin ℓ → BitString n) := fun T r => (T r).1
  let M : I → J → ℝ := fun T j =>
    dist (evalPermSingleInsert F (empiricalPMF (toTuple T)) j.1)
      (evalPermSingle F (empiricalPMF (toTuple T)))
  have hM : ∀ T j, M T j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ => ⟨dist_nonneg, PMF.dist_le_one _ _⟩
  have hcardJ : (Fintype.card J : ℝ) ≤ (2 : ℝ) ^ n := by
    have h1 : Fintype.card J ≤ Fintype.card (BitString n) := Fintype.card_subtype_le _
    have h2 : Fintype.card (BitString n) = 2 ^ n := by simp [BitString, Fintype.card_bool]
    rw [h2] at h1
    exact_mod_cast h1
  have hN' : (Fintype.card J : ℝ) * Real.exp (-2 * (N : ℝ) * ν ^ 2) < 1 :=
    (mul_le_mul_of_nonneg_right hcardJ (Real.exp_pos _).le).trans_lt hN
  have hgame : ∀ q : J → ℝ, (∀ j, 0 ≤ q j) → (∑ j, q j = 1) →
      ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
        ∑ i, ∑ j, p i * q j * M i j ≤ δ + 2 * (k + 1 : ℝ) / (ℓ : ℝ) := by
    intro q hq0 hq1
    let DSub : PMF J := PMF.ofFintype (fun j => ENNReal.ofReal (q j)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hq0 j), hq1, ENNReal.ofReal_one])
    let D : PMF (BitString n) := DSub.map Subtype.val
    let pPMF : PMF I := PMF.iid DSub ℓ
    refine ⟨fun T => (pPMF T).toReal, fun _ => ENNReal.toReal_nonneg, PMF.sum_toReal pPMF, ?_⟩
    have hD_push : ∀ g : BitString n → ℝ,
        ∑ x : BitString n, (D x).toReal * g x = ∑ j : J, q j * g j.1 := fun g => by
      rw [sum_map_toReal_mul DSub Subtype.val_injective]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [DSub, ENNReal.toReal_ofReal (hq0 j)]
    have hiid_push : ∀ f : (Fin ℓ → BitString n) → ℝ,
        ∑ T : I, (pPMF T).toReal * f (toTuple T) =
        ∑ T : Fin ℓ → BitString n, (PMF.iid D ℓ T).toReal * f T := fun f => by
      dsimp only [pPMF, D]
      rw [PMF.iid_map]
      exact (sum_map_toReal_mul (PMF.iid DSub ℓ)
        (fun _ _ h => funext fun r => Subtype.ext (congrFun h r)) f).symm
    calc ∑ T : I, ∑ j : J, (pPMF T).toReal * q j * M T j
        = ∑ T : I, (pPMF T).toReal * ∑ j : J, q j * M T j := by
          refine Finset.sum_congr rfl fun T _ => by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ T : I, (pPMF T).toReal * ∑ x : BitString n, (D x).toReal *
            dist (evalPermSingleInsert F (empiricalPMF (toTuple T)) x)
              (evalPermSingle F (empiricalPMF (toTuple T))) := by
          refine Finset.sum_congr rfl fun T _ => by rw [hD_push]
      _ = ∑ T : Fin ℓ → BitString n, (PMF.iid D ℓ T).toReal *
            ∑ x : BitString n, (D x).toReal *
              dist (evalPermSingleInsert F (empiricalPMF T) x)
                (evalPermSingle F (empiricalPMF T)) :=
          hiid_push (fun T => ∑ x : BitString n, (D x).toReal *
            dist (evalPermSingleInsert F (empiricalPMF T) x)
              (evalPermSingle F (empiricalPMF T)))
      _ ≤ δ + 2 * (k + 1 : ℝ) / (ℓ : ℝ) := proposition40_single F hds D
  obtain ⟨K, hK⟩ := exists_small_support_minimax M hM hν hgame hN_pos hN'
  exact ⟨fun r => toTuple (K r), fun r i => (K r i).2, fun x hx => hK ⟨x, hx⟩⟩

end Papers.lipics_itcs_2020_81
