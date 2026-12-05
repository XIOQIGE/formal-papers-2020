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

public import Papers.lipics_itcs_2020_81.Basic
public import Papers.lipics_itcs_2020_81.InfoTheory
public import Papers.lipics_itcs_2020_81.MinimaxStability
public import Papers.lipics_itcs_2020_81.PermSampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Reductions from Lossy `OR` Reductions (Appendix B)

This module establishes the finite-channel restriction and strict PPT i.i.d. multiset sampling
machinery used across Appendix B, and proves **Lemma 34** (and its sharp variant `lemma34_sharp`)
for `t`-lossy `OR_m`-reductions from `proposition39_sharp`, `proposition38_single`, and
`samplePermList`. The companion `MAJ_m` result (**Lemma 35**) lives in `LossyReductionsMaj`.

## Main definitions

* `sampleOneFromList`: Strict PPT approximate uniform draw from an explicit list of bit-strings.
* `sampleIIDFromList`: Strict PPT `count`-fold i.i.d. sampling from an explicit list of bit-strings.

## Main results

* `pmfMutualInfo_map_inj`: Invariance of `pmfMutualInfo` under injective relabeling.
* `exists_finite_lossy_channel`: Restriction of a `t`-lossy `NonuniformAlgorithm` to a finite output
  carrier preserving its exact output distribution and mutual information bound.
* `lemma34_sharp`: Sharp Drucker-style reduction from a `t`-lossy `OR_m`-reduction with error `ε`.
* `lemma34`: **Lemma 34** (exact paper stability bound `min(√((ln 2 / 2)(t+1)/m), 1 - 2^(-t/m-3))`).
-/

open Filter
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF
open Cslib Cslib.Complexity Cslib.Probability Cslib.ProbComp Cslib.BitString
open Turing.MultiTapeTM

public section

namespace Papers.lipics_itcs_2020_81

/-! ### Finite-support restriction and mutual information invariance -/

private noncomputable def restrictPMF {α : Type*} (μ : PMF α) {S : Set α}
    (hS : μ.support ⊆ S) : PMF {a // a ∈ S} :=
  ⟨fun a => μ a.1, (hasSum_subtype_iff_of_support_subset (f := fun x => μ x) (s := S)
    fun x hx => hS ((PMF.mem_support_iff μ x).mpr hx)).mpr μ.2⟩

private theorem restrictPMF_map_val {α : Type*} (μ : PMF α) {S : Set α} (hS : μ.support ⊆ S) :
    (restrictPMF μ hS).map Subtype.val = μ := by
  ext x
  rw [PMF.map_apply]
  by_cases hx : x ∈ S
  · rw [tsum_eq_single (⟨x, hx⟩ : {a // a ∈ S})]
    · simp only [↓reduceIte]
      rfl
    · intro a ha
      have hne : x ≠ a.1 := fun h => ha (Subtype.ext h.symm)
      simp [hne]
  · have h0 : μ x = 0 := by
      by_contra hne
      exact hx (hS ((PMF.mem_support_iff μ x).mpr hne))
    rw [h0, tsum_eq_zero_iff]
    intro a
    have hne : x ≠ a.1 := fun h => hx (h ▸ a.2)
    simp [hne]

/-- Evaluating a pushed-forward `PMF` at `f a` recovers `μ a` when `f` is injective. -/
theorem pmf_map_apply_inj {α β : Type*} (μ : PMF α) {f : α → β}
    (hf : Function.Injective f) (a : α) :
    μ.map f (f a) = μ a := by
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'
    have hne : f a ≠ f a' := fun h => ha' (hf h.symm)
    simp [hne]

private theorem pmf_map_apply_not_mem_range {α β : Type*} (μ : PMF α) {f : α → β} {b : β}
    (hb : b ∉ Set.range f) :
    μ.map f b = 0 := by
  rw [PMF.map_apply, tsum_eq_zero_iff]
  intro a
  have hne : b ≠ f a := fun h => hb ⟨a, h.symm⟩
  simp [hne]

/-- Mutual information `pmfMutualInfo` is invariant under injective relabeling of both coordinates.
-/
theorem pmfMutualInfo_map_inj {α₁ α₂ β₁ β₂ : Type*} (joint : PMF (α₁ × β₁))
    {f : α₁ → α₂} {g : β₁ → β₂} (hf : Function.Injective f) (hg : Function.Injective g) :
    pmfMutualInfo (joint.map (Prod.map f g)) = pmfMutualInfo joint := by
  rw [pmfMutualInfo_eq_tsum]
  have hfg : Function.Injective (Prod.map f g) := hf.prodMap hg
  rw [← hfg.tsum_eq]
  · refine tsum_congr fun p => ?_
    have h1 : (joint.map (Prod.map f g)) (f p.1, g p.2) = joint p :=
      pmf_map_apply_inj joint hfg p
    have hfst : ((joint.map (Prod.map f g)).map Prod.fst) (f p.1) = (joint.map Prod.fst) p.1 := by
      rw [PMF.map_comp]
      have heq : Prod.fst ∘ Prod.map f g = f ∘ Prod.fst := rfl
      rw [heq, ← PMF.map_comp, pmf_map_apply_inj _ hf]
    have hsnd : ((joint.map (Prod.map f g)).map Prod.snd) (g p.2) = (joint.map Prod.snd) p.2 := by
      rw [PMF.map_comp]
      have heq : Prod.snd ∘ Prod.map f g = g ∘ Prod.snd := rfl
      rw [heq, ← PMF.map_comp, pmf_map_apply_inj _ hg]
    dsimp only [Prod.map]
    rw [h1, hfst, hsnd]
  · intro q hq
    by_contra hnot
    have h0 : joint.map (Prod.map f g) q = 0 := pmf_map_apply_not_mem_range joint hnot
    exact hq (by simp [h0])

private def tupleEquiv (m n : ℕ) : (Fin m → BitString n) ≃ BitString (m * n) where
  toFun xs p := xs p.divNat p.modNat
  invFun w := unflattenTuple m n (List.ofFn w)
  left_inv xs := by
    change unflattenTuple m n (List.ofFn fun p : Fin (m * n) => xs p.divNat p.modNat) = xs
    rw [← flattenTuple_eq_ofFn, unflattenTuple_flattenTuple]
  right_inv w := by
    funext p
    have hflat : flattenTuple (unflattenTuple m n (List.ofFn w)) = List.ofFn w := by
      rw [flattenTuple_eq_ofFn]
      refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]
      have hk : k < m * n := by simpa using hk1
      simp only [unflattenTuple_coord, List.getD_eq_getElem?_getD, List.getElem?_drop,
        List.getElem?_ofFn]
      have hidx : (⟨k, hk⟩ : Fin (m * n)).divNat.val * n +
          (⟨k, hk⟩ : Fin (m * n)).modNat.val = k := by
        simp only [Fin.divNat, Fin.modNat]
        have := Nat.div_add_mod k n
        linarith
      simp only [hidx, hk, ↓reduceDIte, Option.getD_some]
    rw [flattenTuple_eq_ofFn] at hflat
    have hfn := List.ofFn_injective hflat
    exact congrFun hfn p

private theorem ofFn_tupleEquiv {m n : ℕ} (xs : Fin m → BitString n) :
    List.ofFn (tupleEquiv m n xs) = flattenTuple xs :=
  (flattenTuple_eq_ofFn xs).symm

/-- Restrict a `t`-lossy `NonuniformAlgorithm` on `(m * n)`-bit inputs to a finite output subtype
while preserving its exact distribution on every `m`-tuple and its mutual information bound `t`. -/
theorem exists_finite_lossy_channel (R : NonuniformAlgorithm) (n m : ℕ) {t : ℝ}
    (hloss : IsLossyAlg R n (m * n) t) :
    ∃ (β : Type) (_ : Fintype β) (emb : β → List Bool) (F : (Fin m → BitString n) → PMF β),
      (∀ xs, (F xs).map emb = R.dist n (flattenTuple xs)) ∧
      (∀ X : PMF (Fin m → BitString n),
        PMF.mutualInfo (X.bind fun xs => (F xs).map (xs, ·)) ≤ t) := by
  let outSet : Set (List Bool) :=
    ⋃ xs : Fin m → BitString n, (R.dist n (flattenTuple xs)).support
  have hout_fin : outSet.Finite :=
    Set.finite_iUnion fun xs => R.support_dist_finite n (flattenTuple xs)
  let β : Type := {y : List Bool // y ∈ outSet}
  let instβ : Fintype β := hout_fin.fintype
  let F : (Fin m → BitString n) → PMF β := fun xs =>
    restrictPMF (R.dist n (flattenTuple xs)) (Set.subset_iUnion
      (fun xs' : Fin m → BitString n => (R.dist n (flattenTuple xs')).support) xs)
  refine ⟨β, instβ, Subtype.val, F, fun xs => restrictPMF_map_val _ _, fun X => ?_⟩
  rw [← pmfMutualInfo_eq_mutualInfo]
  have hmap :
      ((X.bind fun xs => (F xs).map (xs, ·)).map (Prod.map (tupleEquiv m n) Subtype.val)) =
      ((X.map (tupleEquiv m n)).bind fun x => (R.dist n (List.ofFn x)).map (x, ·)) := by
    rw [PMF.map_bind, PMF.bind_map]
    refine congrArg (PMF.bind X) (funext fun xs => ?_)
    rw [PMF.map_comp]
    simp only [Function.comp_def, ofFn_tupleEquiv]
    rw [← restrictPMF_map_val (R.dist n (flattenTuple xs))
      (Set.subset_iUnion (fun xs' : Fin m → BitString n =>
        (R.dist n (flattenTuple xs')).support) xs)]
    simp only [F, PMF.map_comp, Function.comp_def, Prod.map_apply]
    rfl
  rw [← pmfMutualInfo_map_inj _ (tupleEquiv m n).injective Subtype.val_injective, hmap]
  exact hloss (X.map (tupleEquiv m n))

/-! ### General `PMF.iid`, uniform-average, and advice-length helpers -/

private theorem tvDist_iid_le {α : Type*} (μ ν : PMF α) (k : ℕ) :
    tvDist (PMF.iid μ k) (PMF.iid ν k) ≤ (k : ℝ) * tvDist μ ν := by
  induction k with
  | zero =>
    rw [show PMF.iid μ 0 = PMF.pure Fin.elim0 from rfl,
      show PMF.iid ν 0 = PMF.pure Fin.elim0 from rfl, tvDist_self]
    norm_num
  | succ k' ih =>
    let K : α → PMF (Fin (k' + 1) → α) :=
      fun a => (PMF.iid μ k').map (Fin.cons (α := fun _ => α) a)
    let K' : α → PMF (Fin (k' + 1) → α) :=
      fun a => (PMF.iid ν k').map (Fin.cons (α := fun _ => α) a)
    rw [show PMF.iid μ (k' + 1) = μ.bind K from rfl,
      show PMF.iid ν (k' + 1) = ν.bind K' from rfl]
    have h1 : tvDist (μ.bind K) (ν.bind K) ≤ tvDist μ ν := tvDist_bind_left_le μ ν K
    have h2 : tvDist (ν.bind K) (ν.bind K') ≤ (k' : ℝ) * tvDist μ ν :=
      tvDist_bind_right_le ν K K' (mul_nonneg (Nat.cast_nonneg k') (tvDist_nonneg μ ν)) fun a _ =>
        (tvDist_map_le _ _ (Fin.cons (α := fun _ => α) a)).trans ih
    calc tvDist (μ.bind K) (ν.bind K')
        ≤ tvDist (μ.bind K) (ν.bind K) + tvDist (ν.bind K) (ν.bind K') := tvDist_triangle _ _ _
      _ ≤ tvDist μ ν + (k' : ℝ) * tvDist μ ν := add_le_add h1 h2
      _ = ((k' + 1 : ℕ) : ℝ) * tvDist μ ν := by push_cast; ring

/-- Total variation distance between uniform mixtures is bounded by the average pairwise distance.
-/
theorem tvDist_uniform_bind_le {N : ℕ} [NeZero N] {β : Type*} [Fintype β]
    (f g : Fin N → PMF β) :
    tvDist ((PMF.uniformOfFintype (Fin N)).bind f) ((PMF.uniformOfFintype (Fin N)).bind g) ≤
      (∑ r : Fin N, dist (f r) (g r)) / (N : ℝ) := by
  rw [tvDist_eq_dist]
  have h1 := PMF.dist_map_le
    ((PMF.uniformOfFintype (Fin N)).bind fun r => (f r).map (r, ·))
    ((PMF.uniformOfFintype (Fin N)).bind fun r => (g r).map (r, ·))
    Prod.snd
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def,
    show (fun y : β => y) = id from rfl, PMF.map_id] at h1
  rw [PMF.dist_bind_pair] at h1
  refine h1.trans_eq ?_
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ← Finset.mul_sum, div_eq_inv_mul]

/-- If every kernel branch in the support of `μ` lands in `E` with probability at most `ε`, then so
does the mixture `μ.bind k`. -/
theorem toOuterMeasure_bind_le_of_support {α β : Type*} (μ : PMF α) (k : α → PMF β)
    (E : Set β) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ a ∈ μ.support, ((k a).toOuterMeasure E).toReal ≤ ε) :
    ((μ.bind k).toOuterMeasure E).toReal ≤ ε := by
  have hle : (μ.bind k).toOuterMeasure E ≤ ENNReal.ofReal ε := by
    rw [PMF.toOuterMeasure_bind_apply]
    calc ∑' a : α, μ a * (k a).toOuterMeasure E
        ≤ ∑' a : α, μ a * ENNReal.ofReal ε := by
          refine tsum_le_tsum fun a => ?_
          by_cases ha : μ a = 0
          · simp [ha]
          · refine mul_le_mul_of_nonneg_left ?_ zero_le
            have hne_top : (k a).toOuterMeasure E ≠ ⊤ := by
              refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
              calc (k a).toOuterMeasure E ≤ (k a).toOuterMeasure Set.univ :=
                    MeasureTheory.OuterMeasure.mono _ (Set.subset_univ _)
                _ = 1 := by simp [PMF.toOuterMeasure_apply]
            rw [← ENNReal.ofReal_toReal hne_top]
            exact ENNReal.ofReal_le_ofReal (h a ha)
      _ = ENNReal.ofReal ε := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
  exact ENNReal.toReal_le_of_le_ofReal hε hle

/-- Length bound for `encList` when every encoded list element has length at most `B`. -/
theorem length_encList_le_of_forall {α : Type} (enc : α ↪ List Bool) (l : List α)
    (B : ℕ) (hB : ∀ a ∈ l, (enc a).length ≤ B) :
    (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil =>
    change ([] : List Bool).length ≤ 0 * (2 * B + 1)
    simp
  | cons a tl ih =>
    simp only [encList_cons, List.length_append, List.length_cons]
    have hfr : (frame (enc a)).length = 2 * (enc a).length + 1 := by simp
    have ha := hB a (by simp)
    have htl := ih (fun x hx => hB x (by simp [hx]))
    nlinarith

/-- Elementary exponential-vs-linear tail bound `a / 2 ^ (a + b + 4) ≤ 1 / (16 * b)`. -/
theorem nat_div_two_pow_sum_le (a b : ℕ) :
    (a : ℝ) / (2 : ℝ) ^ (a + b + 4) ≤ 1 / (16 * (b : ℝ)) ∨ b = 0 := by
  by_cases hb : b = 0
  · exact Or.inr hb
  · left
    have ha_lt : a < 2 ^ a := Nat.lt_two_pow_self
    have hb_lt : b < 2 ^ b := Nat.lt_two_pow_self
    have hpow : (2 : ℝ) ^ (a + b + 4) = 16 * (2 : ℝ) ^ a * (2 : ℝ) ^ b := by
      rw [pow_add, pow_add]; norm_num; ring
    have ha_r : (a : ℝ) ≤ (2 : ℝ) ^ a := by exact_mod_cast ha_lt.le
    have hb_r : (b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hb_lt.le
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) a, pow_pos (by norm_num : (0 : ℝ) < 2) b]

/-- Hoeffding union-bound threshold verifying `2 ^ n * exp(-2 * N * ν ^ 2) < 1` for
`N = 16 * (n + 2) * (n + 1) ^ (2 * c)` and `ν = 1 / (4 * (n + 1) ^ c)`. -/
theorem two_pow_mul_exp_lt_one (n c : ℕ) :
    ((2 : ℝ) ^ n) *
      Real.exp (-2 * ((16 * (n + 2) * (n + 1) ^ (2 * c) : ℕ) : ℝ) *
        (1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c)) ^ 2) < 1 := by
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ c := by positivity
  have hexp_eq : -2 * ((16 * (n + 2) * (n + 1) ^ (2 * c) : ℕ) : ℝ) *
      (1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c)) ^ 2 = -(2 * ((n : ℝ) + 2)) := by
    push_cast
    rw [mul_comm 2 c, pow_mul]
    have hpos' : (0 : ℝ) < ((n : ℝ) + 1) ^ c := by positivity
    field_simp
    ring
  rw [hexp_eq, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
  have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) h2_le_e n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    _ < Real.exp (2 * ((n : ℝ) + 2)) := Real.exp_lt_exp.mpr (by linarith)

/-! ### Strict PPT i.i.d. sampling from an explicit multiset list -/

/-- Strict PPT approximate uniform sampler drawing a single element from a list of bit-strings. -/
noncomputable def sampleOneFromList (width : ℕ) (T : List (List Bool)) :
    ProbComp (List Bool) := do
  let j ← sampleModNat width T.length
  pure (T.getD (min T.length j) [])

/-- Strict PPT `count`-fold i.i.d. sampler drawing a list of `count` elements from `T`. -/
noncomputable def sampleIIDFromList (width count : ℕ) (T : List (List Bool)) :
    ProbComp (List (List Bool)) :=
  OracleComp.replicate count (sampleOneFromList width T)

private theorem isPPTOn_sampleOneFromList :
    IsPPTOn (encPair encUnary (encList encBits)) encBits
      (fun p => sampleOneFromList p.1 p.2) := by
  let eL := encList encBits
  let e0 := encPair encUnary eL
  have hw : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.1) e0 encUnary :=
    ComputableInPolyTime.fst _ _
  have hT : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.2) e0 eL :=
    ComputableInPolyTime.snd _ _
  have hlen : ComputableInPolyTime (fun p : ℕ × List (List Bool) => p.2.length) e0 encUnary :=
    (ComputableInPolyTime.length_list encBits).comp hT
  have hmod : IsPPTOn e0 encNat (fun p => sampleModNat p.1 p.2.length) :=
    isPPTOn_sampleModNat hw (ComputableInPolyTime.unary_to_binary.comp hlen)
  refine IsPPTOn.bind_with hmod ?_
  let e1 := encPair e0 encNat
  have hT1 : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × ℕ => q.1.2) e1 eL :=
    hT.comp (ComputableInPolyTime.fst _ _)
  have hlen1 : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × ℕ => q.1.2.length)
      e1 encUnary := hlen.comp (ComputableInPolyTime.fst _ _)
  have hj1 : ComputableInPolyTime (fun q : (ℕ × List (List Bool)) × ℕ => q.2) e1 encNat :=
    ComputableInPolyTime.snd _ _
  have hmin1 := ComputableInPolyTime.binary_min_unary' hlen1 hj1
  exact ((ComputableInPolyTime.listGetD []).comp (hT1.prod hmin1)).isPPTOn

/-- `sampleIIDFromList` is strict PPT in unary precision `width`, unary count, and list `T`. -/
theorem isPPTOn_sampleIIDFromList :
    IsPPTOn (encPair (encPair encUnary encUnary) (encList encBits)) (encList encBits)
      (fun p => sampleIIDFromList p.1.1 p.1.2 p.2) := by
  let eL := encList encBits
  let e0 := encPair (encPair encUnary encUnary) eL
  have hw : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => p.1.1) e0 encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcnt : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => p.1.2) e0 encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hT : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List Bool) => p.2) e0 eL :=
    ComputableInPolyTime.snd _ _
  exact (isPPTOn_sampleOneFromList.preprocess (hw.prod hT)).replicate hcnt

private theorem eval_sampleOneFromList_ofFn {width ℓ n : ℕ} [NeZero ℓ]
    (T : Fin ℓ → BitString n) :
    ProbComp.eval (sampleOneFromList width (List.ofFn fun i => List.ofFn (T i))) =
      ((ProbComp.eval (sampleModNat width ℓ)).map
        fun j => (⟨j % ℓ, Nat.mod_lt j (NeZero.pos ℓ)⟩ : Fin ℓ)).map
        fun i => List.ofFn (T i) := by
  simp only [sampleOneFromList, List.length_ofFn, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.map_comp]
  change (ProbComp.eval (sampleModNat width ℓ)).map _ = _
  ext z
  simp only [PMF.map_apply]
  refine tsum_congr fun j => ?_
  by_cases hj : (ProbComp.eval (sampleModNat width ℓ)) j = 0
  · simp [hj]
  · have hj' : j ∈ (ProbComp.eval (sampleModNat width ℓ)).support := hj
    rw [eval_sampleModNat, PMF.mem_support_map_iff] at hj'
    rcases hj' with ⟨rVal, _, rfl⟩
    have hlt : rVal.val % ℓ < ℓ := Nat.mod_lt _ (NeZero.pos ℓ)
    have hmin : min ℓ (rVal.val % ℓ) = rVal.val % ℓ := min_eq_right hlt.le
    have hmod : (rVal.val % ℓ) % ℓ = rVal.val % ℓ := Nat.mod_mod _ _
    have hget : (List.ofFn fun i : Fin ℓ => List.ofFn (T i)).getD (rVal.val % ℓ) [] =
        List.ofFn (T ⟨rVal.val % ℓ, hlt⟩) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
      simp [hlt]
    simp only [hmin, hget, Function.comp_def, hmod]

private theorem tvDist_sampleOneFromList_le {width ℓ n : ℕ} [NeZero ℓ]
    (T : Fin ℓ → BitString n) :
    tvDist (ProbComp.eval (sampleOneFromList width (List.ofFn fun i => List.ofFn (T i))))
      ((empiricalPMF T).map List.ofFn) ≤ (ℓ : ℝ) / (2 : ℝ) ^ width := by
  rw [eval_sampleOneFromList_ofFn]
  have hemp : (empiricalPMF T).map List.ofFn =
      (PMF.uniformOfFintype (Fin ℓ)).map fun i => List.ofFn (T i) := by
    rw [empiricalPMF_eq_map]
    rw [PMF.map_comp]
    rfl
  rw [hemp]
  exact (tvDist_map_le _ _ _).trans (tvDist_sampleModNat_fin_le width ℓ)

private theorem mem_support_sampleOneFromList {width ℓ n : ℕ} [NeZero ℓ]
    (T : Fin ℓ → BitString n) {z : List Bool}
    (hz : z ∈ (ProbComp.eval (sampleOneFromList width
      (List.ofFn fun i => List.ofFn (T i)))).support) :
    ∃ i : Fin ℓ, z = List.ofFn (T i) := by
  rw [eval_sampleOneFromList_ofFn, PMF.mem_support_map_iff] at hz
  rcases hz with ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

private theorem eval_sampleIIDFromList_eq {width count ℓ n : ℕ}
    (T : Fin ℓ → BitString n) :
    ProbComp.eval (sampleIIDFromList width count (List.ofFn fun i => List.ofFn (T i))) =
      (PMF.iid (ProbComp.eval (sampleOneFromList width
        (List.ofFn fun i => List.ofFn (T i)))) count).map List.ofFn := by
  simpa only [sampleIIDFromList] using
    ProbComp.eval_replicate_iid count (sampleOneFromList width (List.ofFn fun i => List.ofFn (T i)))

/-- Total variation error of `sampleIIDFromList` vs. exact `PMF.iid (empiricalPMF T) count`. -/
theorem tvDist_sampleIIDFromList_le {width count ℓ n : ℕ} [NeZero ℓ]
    (T : Fin ℓ → BitString n) :
    tvDist (ProbComp.eval (sampleIIDFromList width count (List.ofFn fun i => List.ofFn (T i))))
      ((PMF.iid (empiricalPMF T) count).map fun xs => List.ofFn fun i => List.ofFn (xs i)) ≤
      ((count * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ width := by
  rw [eval_sampleIIDFromList_eq]
  have hrhs : ((PMF.iid (empiricalPMF T) count).map fun xs => List.ofFn fun i => List.ofFn (xs i)) =
      (PMF.iid ((empiricalPMF T).map List.ofFn) count).map List.ofFn := by
    rw [PMF.iid_map, PMF.map_comp]
    rfl
  rw [hrhs]
  refine (tvDist_map_le _ _ List.ofFn).trans ?_
  refine (tvDist_iid_le _ _ count).trans ?_
  have h1 := tvDist_sampleOneFromList_le (width := width) T
  calc (count : ℝ) * tvDist _ _
      ≤ (count : ℝ) * ((ℓ : ℝ) / (2 : ℝ) ^ width) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg count)
    _ = ((count * ℓ : ℕ) : ℝ) / (2 : ℝ) ^ width := by push_cast; ring

/-- Every output in the support of `sampleIIDFromList` is a `count`-tuple of elements from `T`. -/
theorem mem_support_sampleIIDFromList {width count ℓ n : ℕ} [NeZero ℓ]
    (T : Fin ℓ → BitString n) {zs : List (List Bool)}
    (hzs : zs ∈ (ProbComp.eval (sampleIIDFromList width count
      (List.ofFn fun i => List.ofFn (T i)))).support) :
    ∃ xs : Fin count → BitString n,
      (∀ j, ∃ i : Fin ℓ, xs j = T i) ∧ zs = List.ofFn (fun j => List.ofFn (xs j)) := by
  rw [eval_sampleIIDFromList_eq, PMF.mem_support_map_iff] at hzs
  rcases hzs with ⟨v, hv, rfl⟩
  rw [PMF.mem_support_iid_iff] at hv
  have hchoose : ∀ j : Fin count, ∃ i : Fin ℓ, v j = List.ofFn (T i) := fun j =>
    mem_support_sampleOneFromList T (hv j)
  choose idx hidx using hchoose
  refine ⟨fun j => T (idx j), fun j => ⟨idx j, rfl⟩, ?_⟩
  exact congrArg List.ofFn (funext hidx)

/-- Flattening `List.ofFn (fun i => List.ofFn (xs i))` equals `flattenTuple xs`. -/
theorem flatten_ofFn_ofFn {m n : ℕ} (xs : Fin m → BitString n) :
    (List.ofFn fun i => List.ofFn (xs i)).flatten = flattenTuple xs := by
  rw [flattenTuple_eq_flatMap]
  have hfm : ∀ {α : Type} (l : List α) (f : α → List Bool), l.flatMap f = (l.map f).flatten :=
    fun l f => by induction l <;> simp [*]
  rw [hfm, List.map_ofFn]
  rfl

/-- Total variation distance between running `R` on a `samplePermList`-permuted tuple and running
its finite restriction `evalPerm F xs` pushed forward by `emb`. -/
theorem eval_samplePermList_flatten_tvDist_le {width m n : ℕ} {β : Type}
    (emb : β → List Bool) (F : (Fin m → BitString n) → PMF β) (R : NonuniformAlgorithm)
    (hF : ∀ xs, (F xs).map emb = R.dist n (flattenTuple xs))
    (xs : Fin m → BitString n) :
    tvDist
      (((ProbComp.eval (samplePermList width (List.ofFn fun i => List.ofFn (xs i)))).map
        List.flatten).bind (R.dist n))
      ((evalPerm F xs).map emb) ≤
      ((m * (m + 1) : ℕ) : ℝ) / (2 : ℝ) ^ width := by
  have hrhs : (evalPerm F xs).map emb =
      (((PMF.uniformOfFintype (Equiv.Perm (Fin m))).map fun π : Equiv.Perm (Fin m) =>
        List.ofFn ((fun i => List.ofFn (xs i)) ∘ π)).map List.flatten).bind (R.dist n) := by
    rw [evalPerm_eq_bind]
    rw [PMF.map_bind, PMF.map_comp, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun π => ?_)
    change (F (xs ∘ π)).map emb = R.dist n (List.ofFn fun i => List.ofFn ((xs ∘ π) i)).flatten
    rw [hF (xs ∘ π), flatten_ofFn_ofFn]
  rw [hrhs]
  refine (tvDist_bind_left_le _ _ _).trans ?_
  refine (tvDist_map_le _ _ List.flatten).trans ?_
  exact tvDist_samplePermList_le width m (fun i => List.ofFn (xs i))

/-- Concatenating `List.ofFn` representations of `xs` and `ys` matches `joinTuple xs ys`. -/
theorem list_ofFn_joinTuple {k n : ℕ} (xs : Fin (k + 1) → BitString n)
    (ys : Fin k → BitString n) :
    (List.ofFn fun i => List.ofFn (xs i)) ++ (List.ofFn fun j => List.ofFn (ys j)) =
      List.ofFn fun i : Fin (2 * k + 1) => List.ofFn (joinTuple xs ys i) := by
  refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
  have hi : i < 2 * k + 1 := by simpa using hi2
  rw [List.getElem_ofFn]
  by_cases hlt : i < k + 1
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn,
      joinTuple_apply_lt xs ys (i := ⟨i, hi⟩) hlt]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_ofFn, List.getElem_ofFn, joinTuple_apply_ge xs ys (i := ⟨i, hi⟩) hlt]

/-! ### Lemma 34: Sharp and paper bounds for lossy `OR_m`-reductions -/

private noncomputable def decOrAdv :=
  Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
    (Decoder.pair (Decoder.list (Decoder.list Decoder.bits)) Decoder.bits)

private theorem decOrAdv_decode_enc
    (x : (ℕ × ℕ) × (List (List (List Bool)) × List Bool)) :
    decOrAdv.decode
      (encPair (encPair encUnary encUnary) (encPair (encList (encList encBits)) encBits) x) = x :=
  decOrAdv.decode_enc x

private noncomputable def orSamplerAProg (R : NonuniformAlgorithm) :
    ℕ × List Bool → ProbComp (List Bool) := fun p => do
  let dec := decOrAdv.decode p.2
  let rIdx ← sampleModNat dec.1.2 dec.2.1.length
  let T := dec.2.1.getD (min dec.2.1.length rIdx) []
  let xs ← sampleIIDFromList dec.1.2 dec.1.1 T
  let ys ← samplePermList dec.1.2 xs
  R.prog ((p.1, dec.2.2), ys.flatten)

private theorem isPPTOn_orSamplerAProg (R : NonuniformAlgorithm) :
    IsPPTOn (encPair encUnary encBits) encBits (orSamplerAProg R) := by
  let eK := encList (encList encBits)
  let eAdv := encPair (encPair encUnary encUnary) (encPair eK encBits)
  let e0 := encPair encUnary encBits
  have hn0 : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) e0 encUnary :=
    ComputableInPolyTime.fst _ _
  have hdec0 : ComputableInPolyTime (fun p : ℕ × List Bool => decOrAdv.decode p.2) e0 eAdv :=
    decOrAdv.computableInPolyTime.comp (ComputableInPolyTime.snd _ _)
  have hm0 : ComputableInPolyTime (fun p : ℕ × List Bool => (decOrAdv.decode p.2).1.1)
      e0 encUnary := (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hdec0)
  have hw0 : ComputableInPolyTime (fun p : ℕ × List Bool => (decOrAdv.decode p.2).1.2)
      e0 encUnary := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hdec0)
  have hk0 : ComputableInPolyTime (fun p : ℕ × List Bool => (decOrAdv.decode p.2).2.1) e0 eK :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec0)
  have hadv0 : ComputableInPolyTime (fun p : ℕ × List Bool => (decOrAdv.decode p.2).2.2)
      e0 encBits := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hdec0)
  have hklen0 : ComputableInPolyTime (fun p : ℕ × List Bool => (decOrAdv.decode p.2).2.1.length)
      e0 encUnary := (ComputableInPolyTime.length_list (encList encBits)).comp hk0
  have hstep1 : IsPPTOn e0 encNat
      (fun p => sampleModNat (decOrAdv.decode p.2).1.2 (decOrAdv.decode p.2).2.1.length) :=
    isPPTOn_sampleModNat hw0 (ComputableInPolyTime.unary_to_binary.comp hklen0)
  refine IsPPTOn.bind_with hstep1 ?_
  let e1 := encPair e0 encNat
  have h10 : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ => q.1) e1 e0 :=
    ComputableInPolyTime.fst _ _
  have hT1 : ComputableInPolyTime (fun q : (ℕ × List Bool) × ℕ =>
      (decOrAdv.decode q.1.2).2.1.getD (min (decOrAdv.decode q.1.2).2.1.length q.2) [])
      e1 (encList encBits) :=
    (ComputableInPolyTime.listGetD []).comp
      ((hk0.comp h10).prod
        (ComputableInPolyTime.binary_min_unary' (hklen0.comp h10) (ComputableInPolyTime.snd _ _)))
  have hstep2 : IsPPTOn e1 (encList encBits) (fun q =>
      sampleIIDFromList (decOrAdv.decode q.1.2).1.2 (decOrAdv.decode q.1.2).1.1
        ((decOrAdv.decode q.1.2).2.1.getD (min (decOrAdv.decode q.1.2).2.1.length q.2) [])) :=
    isPPTOn_sampleIIDFromList.preprocess (((hw0.comp h10).prod (hm0.comp h10)).prod hT1)
  refine IsPPTOn.bind_with hstep2 ?_
  let e2 := encPair e1 (encList encBits)
  have h21 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × List (List Bool) => q.1)
      e2 e1 := ComputableInPolyTime.fst e1 (encList encBits)
  have h20 : ComputableInPolyTime (fun q : ((ℕ × List Bool) × ℕ) × List (List Bool) => q.1.1)
      e2 e0 := h10.comp h21
  have hstep3 : IsPPTOn e2 (encList encBits)
      (fun q => samplePermList (decOrAdv.decode q.1.1.2).1.2 q.2) :=
    isPPTOn_samplePermList.preprocess ((hw0.comp h20).prod (ComputableInPolyTime.snd e1 _))
  refine IsPPTOn.bind_with hstep3 ?_
  let e3 := encPair e2 (encList encBits)
  have h32 : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × List (List Bool)) × List (List Bool) => q.1) e3 e2 :=
    ComputableInPolyTime.fst e2 (encList encBits)
  have h30 : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × List (List Bool)) × List (List Bool) => q.1.1.1) e3 e0 :=
    h20.comp h32
  have hflat3 : ComputableInPolyTime
      (fun q : (((ℕ × List Bool) × ℕ) × List (List Bool)) × List (List Bool) => q.2.flatten)
      e3 encBits :=
    ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.snd e2 (encList encBits))
  exact R.ppt.preprocess (((hn0.comp h30).prod (hadv0.comp h30)).prod hflat3)

private noncomputable def orAlgBInner (R : NonuniformAlgorithm) :
    (ℕ × List Bool) × ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) → ProbComp (List Bool) :=
  fun q => do
    let rIdx ← sampleModNat q.2.1.2 q.2.2.1.length
    let T := q.2.2.1.getD (min q.2.2.1.length rIdx) []
    let xs ← sampleIIDFromList q.2.1.2 (q.2.1.1 - 1) T
    let ys ← samplePermList q.2.1.2 (q.1.2 :: xs)
    R.prog ((q.1.1, q.2.2.2), ys.flatten)

private theorem isPPTOn_orAlgBInner (R : NonuniformAlgorithm) :
    IsPPTOn (encPair (encPair encUnary encBits)
        (encPair (encPair encUnary encUnary) (encPair (encList (encList encBits)) encBits)))
      encBits (orAlgBInner R) := by
  let eK := encList (encList encBits)
  let eAdv := encPair (encPair encUnary encUnary) (encPair eK encBits)
  let e0 := encPair (encPair encUnary encBits) eAdv
  have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) => p.1.1) e0 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) eAdv)
  have hx0 : ComputableInPolyTime (fun p : (ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) => p.1.2) e0 encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) eAdv)
  have hadvAll : ComputableInPolyTime (fun p : (ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) => p.2) e0 eAdv :=
    ComputableInPolyTime.snd (encPair encUnary encBits) eAdv
  have hm0 : ComputableInPolyTime (fun p : (ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) => p.2.1.1) e0 encUnary :=
    (ComputableInPolyTime.fst encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hm1_0 : ComputableInPolyTime (fun p : (ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) => p.2.1.1 - 1) e0 encUnary :=
    ComputableInPolyTime.unary_sub.comp (hm0.prod (.const 1))
  have hw0 : ComputableInPolyTime (fun p : (ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) => p.2.1.2) e0 encUnary :=
    (ComputableInPolyTime.snd encUnary encUnary).comp
      ((ComputableInPolyTime.fst (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hk0 : ComputableInPolyTime (fun p : (ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) => p.2.2.1) e0 eK :=
    (ComputableInPolyTime.fst eK encBits).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hadv0 : ComputableInPolyTime (fun p : (ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) => p.2.2.2) e0 encBits :=
    (ComputableInPolyTime.snd eK encBits).comp
      ((ComputableInPolyTime.snd (encPair encUnary encUnary) (encPair eK encBits)).comp hadvAll)
  have hklen0 : ComputableInPolyTime (fun p : (ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool)) => p.2.2.1.length) e0 encUnary :=
    (ComputableInPolyTime.length_list (encList encBits)).comp hk0
  have hstep1 : IsPPTOn e0 encNat (fun p => sampleModNat p.2.1.2 p.2.2.1.length) :=
    isPPTOn_sampleModNat hw0 (ComputableInPolyTime.unary_to_binary.comp hklen0)
  refine IsPPTOn.bind_with hstep1 ?_
  let e1 := encPair e0 encNat
  have h10 := ComputableInPolyTime.fst e0 encNat
  have hT1 : ComputableInPolyTime (fun q : ((ℕ × List Bool) ×
      ((ℕ × ℕ) × (List (List (List Bool)) × List Bool))) × ℕ =>
      q.1.2.2.1.getD (min q.1.2.2.1.length q.2) []) e1 (encList encBits) :=
    (ComputableInPolyTime.listGetD ([] : List (List Bool))).comp
      ((hk0.comp h10).prod
        (ComputableInPolyTime.binary_min_unary' (hklen0.comp h10)
          (ComputableInPolyTime.snd e0 encNat)))
  have hstep2 : IsPPTOn e1 (encList encBits) (fun q =>
      sampleIIDFromList q.1.2.1.2 (q.1.2.1.1 - 1)
        (q.1.2.2.1.getD (min q.1.2.2.1.length q.2) [])) :=
    isPPTOn_sampleIIDFromList.preprocess (((hw0.comp h10).prod (hm1_0.comp h10)).prod hT1)
  refine IsPPTOn.bind_with hstep2 ?_
  let e2 := encPair e1 (encList encBits)
  have h21 := ComputableInPolyTime.fst e1 (encList encBits)
  have h20 := h10.comp h21
  have hcons2 := ComputableInPolyTime.cons' (hx0.comp h20)
    (ComputableInPolyTime.snd e1 (encList encBits))
  have hstep3 : IsPPTOn e2 (encList encBits)
      (fun q => samplePermList q.1.1.2.1.2 (q.1.1.1.2 :: q.2)) :=
    isPPTOn_samplePermList.preprocess ((hw0.comp h20).prod hcons2)
  refine IsPPTOn.bind_with hstep3 ?_
  let e3 := encPair e2 (encList encBits)
  have h32 := ComputableInPolyTime.fst e2 (encList encBits)
  have h30 := h20.comp h32
  have hflat3 := ComputableInPolyTime.bitsFlatten (ComputableInPolyTime.snd e2 (encList encBits))
  exact R.ppt.preprocess (((hn0.comp h30).prod (hadv0.comp h30)).prod hflat3)

private noncomputable def orAlgBProg (R : NonuniformAlgorithm) :
    (ℕ × List Bool) × List Bool → ProbComp (List Bool) := fun p =>
  orAlgBInner R ((p.1.1, p.2), decOrAdv.decode p.1.2)

private theorem isPPTOn_orAlgBProg (R : NonuniformAlgorithm) :
    IsPPTOn (encPair (encPair encUnary encBits) encBits) encBits (orAlgBProg R) := by
  let e0 := encPair (encPair encUnary encBits) encBits
  have hn0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) e0 encUnary :=
    (ComputableInPolyTime.fst encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encBits)
  have hx0 : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) e0 encBits :=
    ComputableInPolyTime.snd (encPair encUnary encBits) encBits
  have hdec0 := decOrAdv.computableInPolyTime.comp
    ((ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.fst (encPair encUnary encBits) encBits))
  exact (isPPTOn_orAlgBInner R).preprocess ((hn0.prod hx0).prod hdec0)

/-- **Lemma 34 (sharp bound)**: Given a polynomially bounded `m` (`1 ≤ m n` eventually), `t ≥ 0`,
a `t`-lossy `OR_m`-reduction `R` from `L` to `L'` with error `ε`, nonempty `noSlice L n`
eventually, and any constant `c : ℕ`, there exist non-uniform PPT algorithms `A` and `B` such that
eventually:
- `Pr[A(1ⁿ) ∉ L'_N] ≤ ε n`,
- for all `x ∈ noSlice L n`, `Δ(A(1ⁿ); B(x)) ≤ min(√((ln 2 / 2)(t/m)), 1 - 2^(-t/m - 1)) + n^(-c)`,
- for all `x ∈ yesSlice L n`, `Pr[B(x) ∉ L'_Y] ≤ ε n`. -/
theorem lemma34_sharp {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n)
    {t ε : ℕ → ℝ} (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_red : IsFReductionWithError R m (orFamily m) L L' ε)
    (hR_loss : IsLossyFReduction R m t)
    (hno_ne : ∀ᶠ n in atTop, (noSlice L n).Nonempty)
    (c : ℕ) :
    ∃ (A : NonuniformSampler) (B : NonuniformAlgorithm),
      ∀ᶠ n in atTop,
        ((A.dist n).toOuterMeasure L'.noᶜ).toReal ≤ ε n ∧
        (∀ x ∈ noSlice L n, tvDist (A.dist n) (B.dist n x) ≤
          min (Real.sqrt (Real.log 2 / 2 * (t n / (m n : ℝ))))
            (1 - (2 : ℝ) ^ (-(t n / (m n : ℝ)) - 1)) + 1 / (n : ℝ) ^ c) ∧
        (∀ x ∈ yesSlice L n, ((B.dist n x).toOuterMeasure L'.yesᶜ).toReal ≤ ε n) := by
  classical
  -- Polynomial parameters `(ℓ, N, width)` at security parameter `n`.
  let ℓ (n : ℕ) : ℕ := 8 * (m n + 1) * (n + 1) ^ c
  let N (n : ℕ) : ℕ := 16 * (n + 2) * (n + 1) ^ (2 * c)
  let serr (n : ℕ) : ℕ := N n + m n * ℓ n + m n * (m n + 1)
  let width (n : ℕ) : ℕ := serr n + (n + 1) ^ c + 4
  have hℓ_pos : ∀ n, 0 < ℓ n := fun n => by dsimp only [ℓ]; positivity
  have hN_pos : ∀ n, 0 < N n := fun n => by dsimp only [N]; positivity
  have hℓ_poly : PolynomiallyBounded ℓ := by
    dsimp only [ℓ]
    exact ((PolynomiallyBounded.const 8).mul (hm_poly.add (.const 1))).mul
      ((PolynomiallyBounded.id.add (.const 1)).pow c)
  have hN_poly : PolynomiallyBounded N := by
    dsimp only [N]
    exact ((PolynomiallyBounded.const 16).mul (PolynomiallyBounded.id.add (.const 2))).mul
      ((PolynomiallyBounded.id.add (.const 1)).pow (2 * c))
  have hw_poly : PolynomiallyBounded width := by
    dsimp only [width, serr]
    exact ((hN_poly.add (hm_poly.mul hℓ_poly)).add (hm_poly.mul (hm_poly.add (.const 1)))).add
      (((PolynomiallyBounded.id.add (.const 1)).pow c).add (.const 4))
  -- For each `n` with `1 ≤ m n` and `(noSlice L n).Nonempty`, extract the small-support family `K`.
  let GoodParam (n : ℕ) : Prop := 1 ≤ m n ∧ (noSlice L n).Nonempty
  let S₀ (n : ℕ) : Set (BitString n) := {v | List.ofFn v ∈ L.no}
  -- Extract the concrete minimax family `K_fam n` and its finite channel at every `GoodParam n`.
  have hminimax : ∀ n, GoodParam n →
      ∃ (β : Type) (_ : Fintype β) (emb : β → List Bool)
        (F : (Fin ((m n - 1) + 1) → BitString n) → PMF β)
        (K : Fin (N n) → (Fin (ℓ n) → BitString n)),
        (∀ xs, (F xs).map emb = R.dist n (flattenTuple xs)) ∧
        (∀ r i, K r i ∈ S₀ n) ∧
        (∀ v ∈ S₀ n,
          (∑ r : Fin (N n), dist (evalPermSingleInsert F (empiricalPMF (K r)) v)
            (evalPermSingle F (empiricalPMF (K r)))) / (N n : ℝ) ≤
            min (Real.sqrt (Real.log 2 / 2 * (t n / (m n : ℝ))))
              (1 - (2 : ℝ) ^ (-(t n / (m n : ℝ)) - 1)) +
              2 * (m n : ℝ) / (ℓ n : ℝ) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c)) := by
    intro n ⟨hm1, hno_n⟩
    have hm_eq : (m n - 1) + 1 = m n := by omega
    have hloss' : IsLossyAlg R n (((m n - 1) + 1) * n) (t n) := by
      rw [hm_eq]; exact hR_loss n
    obtain ⟨β, instβ, emb, F, hF_eq, hF_mi⟩ :=
      exists_finite_lossy_channel R n ((m n - 1) + 1) hloss'
    have hS₀_ne : (S₀ n).Nonempty := by
      rcases hno_n with ⟨x, hxL, hxlen⟩
      exact ⟨BitString.ofList n x, by simpa [S₀, BitString.ofFn_ofList hxlen] using hxL⟩
    have : NeZero (ℓ n) := ⟨(hℓ_pos n).ne'⟩
    have hν_pos : (0 : ℝ) < 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) := by positivity
    have hds : ∀ P : PMF (BitString n),
        ∑ x : BitString n, (P x).toReal *
          dist (evalPermSingleInsert F P x) (evalPermSingle F P) ≤
          min (Real.sqrt (Real.log 2 / 2 * (t n / (m n : ℝ))))
            (1 - (2 : ℝ) ^ (-(t n / (m n : ℝ)) - 1)) := fun P => by
      have h39 := proposition39_sharp F hF_mi P
      have hcast : ((m n - 1 : ℕ) : ℝ) + 1 = (m n : ℝ) := by exact_mod_cast hm_eq
      rwa [hcast] at h39
    obtain ⟨K, hK_supp, hK_bound⟩ := proposition38_single (ℓ := ℓ n) (N := N n) F hν_pos hds
      hS₀_ne (hN_pos n) (two_pow_mul_exp_lt_one n c)
    refine ⟨β, instβ, emb, F, K, hF_eq, hK_supp, fun v hv => ?_⟩
    have hcast : ((m n - 1 : ℕ) : ℝ) + 1 = (m n : ℝ) := by exact_mod_cast hm_eq
    simpa only [hcast] using hK_bound v hv
  let K_of (n : ℕ) : List (List (List Bool)) :=
    if h : GoodParam n then
      let K := (hminimax n h).choose_spec.choose_spec.choose_spec.choose_spec.choose
      List.ofFn fun r : Fin (N n) => List.ofFn fun i : Fin (ℓ n) => List.ofFn (K r i)
    else
      []
  have hK_poly : PolynomiallyBounded (fun n => (encList (encList encBits) (K_of n)).length) := by
    have hle : ∀ n, (encList (encList encBits) (K_of n)).length ≤
        N n * (2 * (ℓ n * (2 * n + 1)) + 1) := fun n => by
      dsimp only [K_of]
      split_ifs with h
      · refine (length_encList_le_of_forall (encList encBits) _ (ℓ n * (2 * n + 1)) ?_).trans
          (by simp)
        intro T hT
        rw [List.mem_ofFn] at hT
        rcases hT with ⟨r, rfl⟩
        refine (length_encList_le_of_forall encBits _ n ?_).trans (by simp)
        intro w hw
        rw [List.mem_ofFn] at hw
        rcases hw with ⟨i, rfl⟩
        simp
      · change ([] : List Bool).length ≤ _
        simp
    have hbound : PolynomiallyBounded (fun n => N n * (2 * (ℓ n * (2 * n + 1)) + 1)) :=
      hN_poly.mul (((PolynomiallyBounded.const 2).mul
        (hℓ_poly.mul (((PolynomiallyBounded.const 2).mul
          PolynomiallyBounded.id).add (.const 1)))).add (.const 1))
    exact hbound.mono_of_le hle
  -- Advice encoding: `((m n, width n), (K_of n, R.advice n))`.
  let sharedAdv (n : ℕ) : List Bool :=
    encPair (encPair encUnary encUnary) (encPair (encList (encList encBits)) encBits)
      ((m n, width n), (K_of n, R.advice n))
  have hsharedAdv_poly : PolynomiallyBounded (fun n => (sharedAdv n).length) := by
    have hlen : (fun n => (sharedAdv n).length) =
        fun n => 2 * (2 * m n + 1 + width n) + 1 +
          (2 * (encList (encList encBits) (K_of n)).length + 1 + (R.advice n).length) := by
      funext n; simp [sharedAdv, encUnary_apply, encBits_apply]
    rw [hlen]
    exact (((PolynomiallyBounded.const 2).mul
        ((((PolynomiallyBounded.const 2).mul hm_poly).add (.const 1)).add hw_poly)).add
      (.const 1)).add
      ((((PolynomiallyBounded.const 2).mul hK_poly).add (.const 1)).add R.advicePoly)
  let A : NonuniformSampler := ⟨orSamplerAProg R, sharedAdv, isPPTOn_orSamplerAProg R,
    hsharedAdv_poly⟩
  let B : NonuniformAlgorithm := ⟨orAlgBProg R, sharedAdv, isPPTOn_orAlgBProg R, hsharedAdv_poly⟩
  refine ⟨A, B, ?_⟩
  filter_upwards [hm_pos, hε_nn, hR_red, hno_ne, eventually_ge_atTop 1] with
    n hm1 hε0 ⟨hRy, hRn⟩ hno_n hn1
  have hgp : GoodParam n := ⟨hm1, hno_n⟩
  have hm_eq : (m n - 1) + 1 = m n := by omega
  have : NeZero (ℓ n) := ⟨(hℓ_pos n).ne'⟩
  have : NeZero (N n) := ⟨(hN_pos n).ne'⟩
  -- Unpack the chosen finite channel `F` and minimax multiset family `K` at `n`.
  let β := (hminimax n hgp).choose
  let instβ : Fintype β := (hminimax n hgp).choose_spec.choose
  let emb := (hminimax n hgp).choose_spec.choose_spec.choose
  let F := (hminimax n hgp).choose_spec.choose_spec.choose_spec.choose
  let K := (hminimax n hgp).choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hspec := (hminimax n hgp).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  rcases hspec with ⟨hF_eq, hK_supp, hK_bound⟩
  have hK_no : ∀ r i, List.ofFn (K r i) ∈ L.no := fun r i => hK_supp r i
  have hK_of_eq : K_of n =
      List.ofFn fun r : Fin (N n) => List.ofFn fun i : Fin (ℓ n) => List.ofFn (K r i) := by
    simp only [K_of, hgp, ↓reduceDIte]
    rfl
  let rDist : PMF (Fin (N n)) :=
    (ProbComp.eval (sampleModNat (width n) (N n))).map
      fun j => ⟨j % N n, Nat.mod_lt j (hN_pos n)⟩
  let Tbits (r : Fin (N n)) : List (List Bool) := List.ofFn fun i : Fin (ℓ n) => List.ofFn (K r i)
  let aKernel (r : Fin (N n)) : PMF (List Bool) :=
    (ProbComp.eval (sampleIIDFromList (width n) (m n) (Tbits r))).bind fun xs =>
      ((ProbComp.eval (samplePermList (width n) xs)).map List.flatten).bind (R.dist n)
  let bKernel (x : List Bool) (r : Fin (N n)) : PMF (List Bool) :=
    (ProbComp.eval (sampleIIDFromList (width n) (m n - 1) (Tbits r))).bind fun xs =>
      ((ProbComp.eval (samplePermList (width n) (x :: xs))).map List.flatten).bind (R.dist n)
  have hA_eq : A.dist n = rDist.bind aKernel := by
    simp only [A, NonuniformSampler.dist_eq_eval, orSamplerAProg, sharedAdv,
      decOrAdv_decode_enc, hK_of_eq, List.length_ofFn, ProbComp.eval_bind, rDist, PMF.bind_map]
    ext z
    simp only [PMF.bind_apply]
    refine tsum_congr fun j => ?_
    by_cases hj : (ProbComp.eval (sampleModNat (width n) (N n))) j = 0
    · simp [hj]
    · have hj' : j ∈ (ProbComp.eval (sampleModNat (width n) (N n))).support := hj
      rw [eval_sampleModNat, PMF.mem_support_map_iff] at hj'
      rcases hj' with ⟨rVal, _, rfl⟩
      have hlt : rVal.val % N n < N n := Nat.mod_lt _ (hN_pos n)
      have hmin : min (N n) (rVal.val % N n) = rVal.val % N n := min_eq_right hlt.le
      have hmod : (rVal.val % N n) % N n = rVal.val % N n := Nat.mod_mod _ _
      have hget : (List.ofFn Tbits).getD (rVal.val % N n) [] = Tbits ⟨rVal.val % N n, hlt⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [hlt]
      congr 1
      change (((ProbComp.eval (sampleIIDFromList (width n) (m n)
        ((List.ofFn Tbits).getD (min (N n) (rVal.val % N n)) []))).bind fun xs =>
        (ProbComp.eval (samplePermList (width n) xs)).bind fun ys =>
          R.dist n ys.flatten) z) = aKernel ⟨(rVal.val % N n) % N n, _⟩ z
      simp only [aKernel, hmin, hget, hmod, PMF.bind_map]
      rfl
  have hB_eq : ∀ x, B.dist n x = rDist.bind (bKernel x) := fun x => by
    simp only [B, NonuniformPPT.dist_eq_eval, orAlgBProg, orAlgBInner, sharedAdv,
      decOrAdv_decode_enc, hK_of_eq, List.length_ofFn, ProbComp.eval_bind, rDist, PMF.bind_map]
    ext z
    simp only [PMF.bind_apply]
    refine tsum_congr fun j => ?_
    by_cases hj : (ProbComp.eval (sampleModNat (width n) (N n))) j = 0
    · simp [hj]
    · have hj' : j ∈ (ProbComp.eval (sampleModNat (width n) (N n))).support := hj
      rw [eval_sampleModNat, PMF.mem_support_map_iff] at hj'
      rcases hj' with ⟨rVal, _, rfl⟩
      have hlt : rVal.val % N n < N n := Nat.mod_lt _ (hN_pos n)
      have hmin : min (N n) (rVal.val % N n) = rVal.val % N n := min_eq_right hlt.le
      have hmod : (rVal.val % N n) % N n = rVal.val % N n := Nat.mod_mod _ _
      have hget : (List.ofFn Tbits).getD (rVal.val % N n) [] = Tbits ⟨rVal.val % N n, hlt⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
        simp [hlt]
      congr 1
      change (((ProbComp.eval (sampleIIDFromList (width n) (m n - 1)
        ((List.ofFn Tbits).getD (min (N n) (rVal.val % N n)) []))).bind fun xs =>
        (ProbComp.eval (samplePermList (width n) (x :: xs))).bind fun ys =>
          R.dist n ys.flatten) z) = bKernel x ⟨(rVal.val % N n) % N n, _⟩ z
      simp only [bKernel, hmin, hget, hmod, PMF.bind_map]
      rfl
  -- Part 1: `Pr[A(1ⁿ) ∉ L'_N] ≤ ε n` (exact on every support element, preserving `ε = 0`).
  refine ⟨?_, ?_, ?_⟩
  · rw [hA_eq]
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun r _ => ?_
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun xs hxs => ?_
    obtain ⟨v, hv_mem, rfl⟩ := mem_support_sampleIIDFromList (K r) hxs
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun flat hflat => ?_
    rw [PMF.mem_support_map_iff] at hflat
    rcases hflat with ⟨ys, hys, rfl⟩
    obtain ⟨π, rfl⟩ := mem_support_samplePermList (fun j => List.ofFn (v j)) hys
    have hflat_eq : (List.ofFn ((fun j => List.ofFn (v j)) ∘ π)).flatten =
        flattenTuple (v ∘ π) := flatten_ofFn_ofFn (v ∘ π)
    rw [hflat_eq]
    refine hRn (v ∘ π) ⟨fun _ => false, fun j => ?_, by simp [orFamily_eq_some_false]⟩
    obtain ⟨i, hi⟩ := hv_mem (π j)
    simpa [Function.comp_def, hi] using hK_no r i
  -- Part 2: For every `x ∈ noSlice L n`, bound `tvDist (A.dist n) (B.dist n x)`.
  · intro x hx
    let v : BitString n := BitString.ofList n x
    have hv_ofFn : List.ofFn v = x := BitString.ofFn_ofList hx.2
    have hv_S₀ : v ∈ S₀ n := by simpa [S₀, hv_ofFn] using hx.1
    have hF_eq_m : ∀ xs : Fin ((m n - 1) + 1) → BitString n,
        (F xs).map emb = R.dist n (flattenTuple xs) := hF_eq
    have haK_close : ∀ r : Fin (N n),
        tvDist (aKernel r) ((evalPermSingle F (empiricalPMF (K r))).map emb) ≤
          ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := fun r => by
      -- Directly bridge `aKernel r` to `(evalPermSingle F (empiricalPMF (K r))).map emb` via
      -- `hm_eq : (m n - 1) + 1 = m n`.
      let mid : PMF (List Bool) :=
        (PMF.iid (empiricalPMF (K r)) ((m n - 1) + 1)).bind fun xs =>
          ((ProbComp.eval (samplePermList (width n)
            (List.ofFn fun i => List.ofFn (xs i)))).map List.flatten).bind (R.dist n)
      have ha_mid : tvDist (aKernel r) mid ≤ ((m n * ℓ n : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := by
        have hcast : ∀ {c₁ c₂ : ℕ} (hc : c₁ = c₂),
            tvDist
              ((ProbComp.eval (sampleIIDFromList (width n) c₂ (Tbits r))).bind fun zs =>
                ((ProbComp.eval (samplePermList (width n) zs)).map List.flatten).bind (R.dist n))
              ((PMF.iid (empiricalPMF (K r)) c₁).bind fun xs =>
                ((ProbComp.eval (samplePermList (width n)
                  (List.ofFn fun i => List.ofFn (xs i)))).map List.flatten).bind (R.dist n)) ≤
              ((c₂ * ℓ n : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := fun {c₁ c₂} hc => by
          subst hc
          have hmid_eq :
              ((PMF.iid (empiricalPMF (K r)) c₁).bind fun xs =>
                ((ProbComp.eval (samplePermList (width n)
                  (List.ofFn fun i => List.ofFn (xs i)))).map List.flatten).bind (R.dist n)) =
              ((PMF.iid (empiricalPMF (K r)) c₁).map
                fun xs => List.ofFn fun i => List.ofFn (xs i)).bind fun zs =>
                  ((ProbComp.eval (samplePermList (width n) zs)).map List.flatten).bind
                    (R.dist n) := by
            rw [PMF.bind_map]
            rfl
          rw [hmid_eq]
          exact (tvDist_bind_left_le _ _ _).trans (tvDist_sampleIIDFromList_le (K r))
        exact hcast hm_eq
      have hmid_id : tvDist mid ((evalPermSingle F (empiricalPMF (K r))).map emb) ≤
          ((m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := by
        rw [show evalPermSingle F (empiricalPMF (K r)) =
            (PMF.iid (empiricalPMF (K r)) ((m n - 1) + 1)).bind (evalPerm F) from rfl,
          PMF.map_bind]
        refine tvDist_bind_right_le _ _ _ (by positivity) fun xs _ => ?_
        have h1 := eval_samplePermList_flatten_tvDist_le (width := width n) emb F R hF_eq_m xs
        have hnum : ((((m n - 1) + 1) * (((m n - 1) + 1) + 1) : ℕ) : ℝ) =
            ((m n * (m n + 1) : ℕ) : ℝ) := by rw [hm_eq]
        exact h1.trans_eq (by rw [hnum])
      calc tvDist (aKernel r) ((evalPermSingle F (empiricalPMF (K r))).map emb)
          ≤ tvDist (aKernel r) mid +
            tvDist mid ((evalPermSingle F (empiricalPMF (K r))).map emb) := tvDist_triangle _ _ _
        _ ≤ ((m n * ℓ n : ℕ) : ℝ) / (2 : ℝ) ^ (width n) +
            ((m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := add_le_add ha_mid hmid_id
        _ = ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := by
            rw [← add_div]; push_cast; rfl
    have hbK_close : ∀ r : Fin (N n),
        tvDist (bKernel x r) ((evalPermSingleInsert F (empiricalPMF (K r)) v).map emb) ≤
          ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := fun r => by
      let mid : PMF (List Bool) :=
        (PMF.iid (empiricalPMF (K r)) (m n - 1)).bind fun xs =>
          ((ProbComp.eval (samplePermList (width n)
            (List.ofFn fun i : Fin ((m n - 1) + 1) =>
              List.ofFn (Fin.cons (α := fun _ => BitString n) v xs i)))).map List.flatten).bind
            (R.dist n)
      have hb_mid : tvDist (bKernel x r) mid ≤ ((m n * ℓ n : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := by
        have hmid_eq : mid =
            ((PMF.iid (empiricalPMF (K r)) (m n - 1)).map
              fun xs => List.ofFn fun i => List.ofFn (xs i)).bind fun zs =>
                ((ProbComp.eval (samplePermList (width n) (x :: zs))).map List.flatten).bind
                  (R.dist n) := by
          dsimp only [mid]
          rw [PMF.bind_map]
          refine congrArg (PMF.bind _) (funext fun xs => ?_)
          have hcons :
              (List.ofFn fun i : Fin ((m n - 1) + 1) =>
                List.ofFn (Fin.cons (α := fun _ => BitString n) v xs i)) =
              x :: List.ofFn fun i : Fin (m n - 1) => List.ofFn (xs i) := by
            rw [List.ofFn_succ, Fin.cons_zero, hv_ofFn]
            simp
          rw [hcons]
          rfl
        rw [hmid_eq]
        refine (tvDist_bind_left_le _ _ _).trans ?_
        refine (tvDist_sampleIIDFromList_le (K r)).trans ?_
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.mul_le_mul_right (ℓ n) (Nat.sub_le (m n) 1)
      have hmid_id : tvDist mid ((evalPermSingleInsert F (empiricalPMF (K r)) v).map emb) ≤
          ((m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := by
        rw [show evalPermSingleInsert F (empiricalPMF (K r)) v =
            (PMF.iid (empiricalPMF (K r)) (m n - 1)).bind
              (fun xs => evalPerm F (Fin.cons v xs)) from rfl, PMF.map_bind]
        refine tvDist_bind_right_le _ _ _ (by positivity) fun xs _ => ?_
        have h1 := eval_samplePermList_flatten_tvDist_le (width := width n) emb F R hF_eq_m
          (Fin.cons v xs)
        have hnum : ((((m n - 1) + 1) * (((m n - 1) + 1) + 1) : ℕ) : ℝ) =
            ((m n * (m n + 1) : ℕ) : ℝ) := by rw [hm_eq]
        exact h1.trans_eq (by rw [hnum])
      calc tvDist (bKernel x r) ((evalPermSingleInsert F (empiricalPMF (K r)) v).map emb)
          ≤ tvDist (bKernel x r) mid +
            tvDist mid ((evalPermSingleInsert F (empiricalPMF (K r)) v).map emb) :=
              tvDist_triangle _ _ _
        _ ≤ ((m n * ℓ n : ℕ) : ℝ) / (2 : ℝ) ^ (width n) +
            ((m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := add_le_add hb_mid hmid_id
        _ = ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := by
            rw [← add_div]; push_cast; rfl
    -- Combine all TV bounds via triangle inequality.
    let idealA : PMF (List Bool) :=
      ((PMF.uniformOfFintype (Fin (N n))).bind fun r =>
        evalPermSingle F (empiricalPMF (K r))).map emb
    let idealB : PMF (List Bool) :=
      ((PMF.uniformOfFintype (Fin (N n))).bind fun r =>
        evalPermSingleInsert F (empiricalPMF (K r)) v).map emb
    have hA_ideal : tvDist (A.dist n) idealA ≤ (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
      rw [hA_eq]
      have hid : idealA = (PMF.uniformOfFintype (Fin (N n))).bind
          fun r => (evalPermSingle F (empiricalPMF (K r))).map emb := PMF.map_bind _ _ _
      rw [hid]
      have h1 : tvDist (rDist.bind aKernel) ((PMF.uniformOfFintype (Fin (N n))).bind aKernel) ≤
          (N n : ℝ) / (2 : ℝ) ^ (width n) :=
        (tvDist_bind_left_le _ _ _).trans (tvDist_sampleModNat_fin_le (width n) (N n))
      have h2 : tvDist ((PMF.uniformOfFintype (Fin (N n))).bind aKernel)
          ((PMF.uniformOfFintype (Fin (N n))).bind
            fun r => (evalPermSingle F (empiricalPMF (K r))).map emb) ≤
          ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) :=
        tvDist_bind_right_le _ _ _ (by positivity) fun r _ => haK_close r
      calc tvDist _ _ ≤ tvDist _ _ + tvDist _ _ := tvDist_triangle _ _ _
        _ ≤ (N n : ℝ) / (2 : ℝ) ^ (width n) +
            ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := add_le_add h1 h2
        _ = (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
            dsimp only [serr]; rw [← add_div]; push_cast; ring
    have hB_ideal : tvDist (B.dist n x) idealB ≤ (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
      rw [hB_eq x]
      have hid : idealB = (PMF.uniformOfFintype (Fin (N n))).bind
          fun r => (evalPermSingleInsert F (empiricalPMF (K r)) v).map emb := PMF.map_bind _ _ _
      rw [hid]
      have h1 : tvDist (rDist.bind (bKernel x))
          ((PMF.uniformOfFintype (Fin (N n))).bind (bKernel x)) ≤
          (N n : ℝ) / (2 : ℝ) ^ (width n) :=
        (tvDist_bind_left_le _ _ _).trans (tvDist_sampleModNat_fin_le (width n) (N n))
      have h2 : tvDist ((PMF.uniformOfFintype (Fin (N n))).bind (bKernel x))
          ((PMF.uniformOfFintype (Fin (N n))).bind
            fun r => (evalPermSingleInsert F (empiricalPMF (K r)) v).map emb) ≤
          ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) :=
        tvDist_bind_right_le _ _ _ (by positivity) fun r _ => hbK_close r
      calc tvDist _ _ ≤ tvDist _ _ + tvDist _ _ := tvDist_triangle _ _ _
        _ ≤ (N n : ℝ) / (2 : ℝ) ^ (width n) +
            ((m n * ℓ n + m n * (m n + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (width n) := add_le_add h1 h2
        _ = (serr n : ℝ) / (2 : ℝ) ^ (width n) := by
            dsimp only [serr]; rw [← add_div]; push_cast; ring
    have hideal_dist : tvDist idealA idealB ≤
        min (Real.sqrt (Real.log 2 / 2 * (t n / (m n : ℝ))))
          (1 - (2 : ℝ) ^ (-(t n / (m n : ℝ)) - 1)) +
          2 * (m n : ℝ) / (ℓ n : ℝ) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) := by
      rw [tvDist_comm]
      refine (tvDist_map_le _ _ emb).trans ?_
      exact (tvDist_uniform_bind_le _ _).trans (hK_bound v hv_S₀)
    have hserr_le : (serr n : ℝ) / (2 : ℝ) ^ (width n) ≤ 1 / (16 * ((n + 1 : ℕ) : ℝ) ^ c) := by
      have hne : (n + 1) ^ c ≠ 0 := pow_ne_zero c (Nat.succ_ne_zero n)
      rcases nat_div_two_pow_sum_le (serr n) ((n + 1) ^ c) with hle | h0
      · simpa only [width, Nat.cast_pow] using hle
      · exact absurd h0 hne
    have h2m_le : 2 * (m n : ℝ) / (ℓ n : ℝ) ≤ 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) := by
      dsimp only [ℓ]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1) c]
    have hnc_le : 1 / ((n + 1 : ℕ) : ℝ) ^ c ≤ 1 / (n : ℝ) ^ c := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) c
    have hsum_err : 2 * (1 / (16 * ((n + 1 : ℕ) : ℝ) ^ c)) +
        1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) ≤
        1 / ((n + 1 : ℕ) : ℝ) ^ c := by
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ c := by positivity
      have hrew : 2 * (1 / (16 * ((n + 1 : ℕ) : ℝ) ^ c)) +
          1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) + 1 / (4 * ((n + 1 : ℕ) : ℝ) ^ c) =
          (5 / 8 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) ^ c) := by field_simp; ring
      rw [hrew]
      nlinarith [one_div_pos.mpr hpos]
    calc tvDist (A.dist n) (B.dist n x)
        ≤ tvDist (A.dist n) idealA + tvDist idealA (B.dist n x) := tvDist_triangle _ _ _
      _ ≤ tvDist (A.dist n) idealA + (tvDist idealA idealB + tvDist idealB (B.dist n x)) :=
          add_le_add le_rfl (tvDist_triangle _ _ _)
      _ = tvDist (A.dist n) idealA + tvDist idealA idealB + tvDist (B.dist n x) idealB := by
          rw [tvDist_comm idealB]; ring
      _ ≤ _ := by linarith
  -- Part 3: For every `x ∈ yesSlice L n`, `Pr[B(x) ∉ L'_Y] ≤ ε n` (exact on every support element).
  · intro x hx
    rw [hB_eq x]
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun r _ => ?_
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun xs hxs => ?_
    obtain ⟨v, hv_mem, rfl⟩ := mem_support_sampleIIDFromList (K r) hxs
    refine toOuterMeasure_bind_le_of_support _ _ _ hε0 fun flat hflat => ?_
    rw [PMF.mem_support_map_iff] at hflat
    rcases hflat with ⟨ys, hys, rfl⟩
    let v0 : BitString n := BitString.ofList n x
    have hv0_ofFn : List.ofFn v0 = x := BitString.ofFn_ofList hx.2
    let full : Fin (m n) → BitString n := fun i =>
      if h : i.val = 0 then v0 else v ⟨i.val - 1, by omega⟩
    have hlist_eq : x :: List.ofFn (fun j => List.ofFn (v j)) =
        List.ofFn (fun i : Fin (m n) => List.ofFn (full i)) := by
      refine List.ext_getElem (by simp; omega) fun j hj1 hj2 => ?_
      rw [List.getElem_ofFn]
      cases j with
      | zero => simp [full, hv0_ofFn]
      | succ j' => simp [full]
    rw [hlist_eq] at hys
    obtain ⟨π, rfl⟩ := mem_support_samplePermList (fun i => List.ofFn (full i)) hys
    have hflat_eq : (List.ofFn ((fun i => List.ofFn (full i)) ∘ π)).flatten =
        flattenTuple (full ∘ π) := flatten_ofFn_ofFn (full ∘ π)
    rw [hflat_eq]
    refine hRy (full ∘ π) ⟨fun j => decide ((π j).val = 0), fun j => ?_, ?_⟩
    · by_cases h0 : (π j).val = 0
      · simp only [h0, decide_true, ↓reduceIte, Function.comp_def, full, ↓reduceDIte, hv0_ofFn]
        exact hx.1
      · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte, Function.comp_def, full,
          ↓reduceDIte]
        obtain ⟨i, hi⟩ := hv_mem ⟨(π j).val - 1, by omega⟩
        simpa [hi] using hK_no r i
    · rw [orFamily_eq_some_true]
      exact ⟨π.symm ⟨0, by omega⟩, by simp⟩

/-- **Lemma 34**: Suppose, for polynomially bounded `m` (`1 ≤ m n` eventually) and `t`, a problem
`L` (with nonempty `noSlice L n` eventually) has a `t`-lossy `OR_m`-reduction to `L'` with error
`ε`. Then for any constant `c`, there are non-uniform PPT algorithms `A` and `B` with
`Pr[A(1ⁿ) ∉ L'_N] ≤ ε n`, `Δ(A(1ⁿ); B(x)) ≤ δ(n) + n^(-c)` for `x ∈ noSlice L n`, and
`Pr[B(x) ∉ L'_Y] ≤ ε n` for `x ∈ yesSlice L n`, where
`δ(n) = min(√((ln 2 / 2) * (t(n) + 1) / m(n)), 1 - 2^(-(t(n) / m(n)) - 3))`. -/
theorem lemma34 {m : ℕ → ℕ} (hm_poly : PolynomiallyBounded m)
    (hm_pos : ∀ᶠ n in atTop, 1 ≤ m n)
    {t ε : ℕ → ℝ} (hε_nn : ∀ᶠ n in atTop, 0 ≤ ε n)
    {L L' : BitPromiseProblem} {R : NonuniformAlgorithm}
    (hR_red : IsFReductionWithError R m (orFamily m) L L' ε)
    (hR_loss : IsLossyFReduction R m t)
    (hno_ne : ∀ᶠ n in atTop, (noSlice L n).Nonempty)
    (c : ℕ) :
    ∃ (A : NonuniformSampler) (B : NonuniformAlgorithm),
      ∀ᶠ n in atTop,
        ((A.dist n).toOuterMeasure L'.noᶜ).toReal ≤ ε n ∧
        (∀ x ∈ noSlice L n, tvDist (A.dist n) (B.dist n x) ≤
          min (Real.sqrt (Real.log 2 / 2 * ((t n + 1) / (m n : ℝ))))
            (1 - (2 : ℝ) ^ (-(t n / (m n : ℝ)) - 3)) + 1 / (n : ℝ) ^ c) ∧
        (∀ x ∈ yesSlice L n, ((B.dist n x).toOuterMeasure L'.yesᶜ).toReal ≤ ε n) := by
  obtain ⟨A, B, hAB⟩ := lemma34_sharp hm_poly hm_pos hε_nn hR_red hR_loss hno_ne c
  refine ⟨A, B, ?_⟩
  filter_upwards [hAB, hm_pos] with n ⟨hA, htv, hB⟩ hm1
  refine ⟨hA, fun x hx => (htv x hx).trans ?_, hB⟩
  refine add_le_add (min_le_min ?_ ?_) le_rfl
  · refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
      (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)))
  · apply sub_le_sub_left
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

end Papers.lipics_itcs_2020_81
