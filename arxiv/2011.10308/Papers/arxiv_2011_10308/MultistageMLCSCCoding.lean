module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jincheng Dai, Jinnan Piao, Kai Niu,
   "Progressive Rate-Filling: A Framework for Agile Construction of Multilevel Polar-Coded
   Modulation", arXiv:2011.10308 (v1), https://arxiv.org/abs/2011.10308. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2011_10308.ModulationPartition
public import PaperLib.InformationTheory.Coding.PolarCode.SuccessiveCancellation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multistage MLC-PCM Successive Cancellation Coding and Block Error Bound

This module formalizes the multistage MLC-PCM polar encoder (`mlcPolarEncode`), recursive
multistage successive-cancellation decoder (`mlcSCDecodePrefix`, `mlcSCDecode`), genie-aided
first-error reduction (`mlcSCDecode_ne_imp_exists_genie_error`), single-bit Bhattacharyya bound
(`mlcGenieError_prob_le_bhattacharyya`), and deterministic multistage SC block codes
`mlcSCBlockCode` achieving `avgBlockError W C ≤ (1 / 2) * ∑ k, ∑ i ∈ A k, Z(W_k^{(i)})`
(`exists_mlcSCBlockCode_avgBlockError_le`), supporting Theorem 1 of Dai, Piao, and Niu
(`arXiv:2011.10308v1`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter InformationTheory Topology

namespace Papers.arxiv_2011_10308

/-! ### 3. Multistage MLC-PCM successive cancellation coding and block error bound -/

section MultistageMLCSCCoding

/-- Multistage MLC-PCM polar encoder: encodes each level `k : Fin m` via `polarEncodeEquiv n` and
maps the resulting `m`-bit label at each channel use `i' : Fin (2 ^ n)` through `φ`. -/
@[expose] def mlcPolarEncode {X : Type*} {m : ℕ} (φ : (Fin m → ZMod 2) → X) (n : ℕ)
    (u : Fin m → Fin (2 ^ n) → ZMod 2) : Fin (2 ^ n) → X :=
  fun i' ↦ φ (fun k ↦ polarEncodeEquiv n (u k) i')

/-- Definitional unfolding of `mlcPolarEncode`. -/
lemma mlcPolarEncode_def {X : Type*} {m : ℕ} (φ : (Fin m → ZMod 2) → X) (n : ℕ)
    (u : Fin m → Fin (2 ^ n) → ZMod 2) (i' : Fin (2 ^ n)) :
    mlcPolarEncode φ n u i' = φ (fun k ↦ polarEncodeEquiv n (u k) i') :=
  rfl

/-- Prefix recursion for multistage MLC-PCM successive-cancellation decoding: sequentially decodes
the first `r` component polar blocks `Fin r → (Fin (2 ^ n) → ZMod 2)` using `polarChannelSCDecode`
on `bitSubchannel W φ ⟨r, hrm⟩` fed with `(y i', fun k' ↦ polarEncodeEquiv n (uPrev k') i')`. -/
@[expose] def mlcSCDecodePrefix {X Y : Type*} {m : ℕ} (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n)))
    (frozen : Fin m → Fin (2 ^ n) → ZMod 2) (y : Fin (2 ^ n) → Y) :
    (r : ℕ) → (Fin r → (Fin (2 ^ n) → ZMod 2))
  | 0 => fun k ↦ Fin.elim0 k
  | r + 1 => fun k ↦
      if hk : k.val < r then
        mlcSCDecodePrefix W φ n A frozen y r ⟨k.val, hk⟩
      else if hrm : r < m then
        let uPrev := mlcSCDecodePrefix W φ n A frozen y r
        let z_r : Fin (2 ^ n) → Y × (Fin r → ZMod 2) :=
          fun i' ↦ (y i', fun k' : Fin r ↦ polarEncodeEquiv n (uPrev k') i')
        polarChannelSCDecode (bitSubchannel W φ ⟨r, hrm⟩) n (A ⟨r, hrm⟩) (frozen ⟨r, hrm⟩) z_r
      else
        0

/-- Prefix consistency of `mlcSCDecodePrefix`. -/
theorem mlcSCDecodePrefix_lt {X Y : Type*} {m : ℕ} (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n)))
    (frozen : Fin m → Fin (2 ^ n) → ZMod 2) (y : Fin (2 ^ n) → Y)
    {r s : ℕ} (hrs : r ≤ s) (k : Fin s) (hk : k.val < r) :
    mlcSCDecodePrefix W φ n A frozen y s k =
      mlcSCDecodePrefix W φ n A frozen y r ⟨k.val, hk⟩ := by
  induction s with
  | zero => omega
  | succ s ih =>
      rcases eq_or_lt_of_le hrs with rfl | hlt
      · rfl
      · have hks : k.val < s := by omega
        simp only [mlcSCDecodePrefix, dite_eq_left hks]
        exact ih (Nat.le_of_lt_succ hlt) ⟨k.val, hks⟩ hk

/-- Full multistage MLC-PCM successive-cancellation decoder producing `m` decoded bit blocks
`Fin m → Fin (2 ^ n) → ZMod 2`. -/
@[expose] def mlcSCDecode {X Y : Type*} {m : ℕ} (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n)))
    (frozen : Fin m → Fin (2 ^ n) → ZMod 2) (y : Fin (2 ^ n) → Y) :
    Fin m → Fin (2 ^ n) → ZMod 2 :=
  fun k ↦ mlcSCDecodePrefix W φ n A frozen y m k

/-- Definitional unfolding of `mlcSCDecode`. -/
lemma mlcSCDecode_def {X Y : Type*} {m : ℕ} (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n)))
    (frozen : Fin m → Fin (2 ^ n) → ZMod 2) (y : Fin (2 ^ n) → Y) (k : Fin m) :
    mlcSCDecode W φ n A frozen y k = mlcSCDecodePrefix W φ n A frozen y m k :=
  rfl

private theorem mlcSCDecode_eq_step {X Y : Type*} {m : ℕ} (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n)))
    (frozen : Fin m → Fin (2 ^ n) → ZMod 2) (y : Fin (2 ^ n) → Y) (k : Fin m) :
    mlcSCDecode W φ n A frozen y k =
      polarChannelSCDecode (bitSubchannel W φ k) n (A k) (frozen k)
        (fun i' ↦ (y i', fun k' : Fin k.val ↦
          polarEncodeEquiv n
            (mlcSCDecode W φ n A frozen y ⟨k'.val, lt_trans k'.isLt k.isLt⟩) i')) := by
  rw [mlcSCDecode_def,
    mlcSCDecodePrefix_lt W φ n A frozen y (Nat.succ_le_of_lt k.isLt) k (Nat.lt_succ_self k.val)]
  simp only [mlcSCDecodePrefix, dite_eq_right (Nat.lt_irrefl k.val), dite_eq_left k.isLt, Fin.eta]
  congr 1; funext i'; congr 1; funext k'
  refine congrFun (congrArg (polarEncodeEquiv n) ?_) i'
  exact (mlcSCDecodePrefix_lt W φ n A frozen y (le_of_lt k.isLt)
    ⟨k'.val, lt_trans k'.isLt k.isLt⟩ k'.isLt).symm

/-- Genie-aided reduction for multistage MLC-PCM successive-cancellation decoding: if `u` matches
`frozen` outside `A k` for every `k : Fin m` and `mlcSCDecode` errs, then at the first failing
level `k` and bit `i ∈ A k`, the genie-aided single-bit ML decision on `bitSubchannel W φ k`
errs. -/
theorem mlcSCDecode_ne_imp_exists_genie_error {X Y : Type*} {m : ℕ} (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n)))
    (frozen : Fin m → Fin (2 ^ n) → ZMod 2) (y : Fin (2 ^ n) → Y)
    (u : Fin m → Fin (2 ^ n) → ZMod 2)
    (hfrozen : ∀ (k : Fin m) (i : Fin (2 ^ n)), i ∉ A k → u k i = frozen k i)
    (hne : mlcSCDecode W φ n A frozen y ≠ u) :
    ∃ k : Fin m, ∃ i ∈ A k,
      polarSCBitDecision (bitSubchannel W φ k) n i
        (fun i' ↦ (y i', fun k' : Fin k.val ↦
          polarEncodeEquiv n (u ⟨k'.val, lt_trans k'.isLt k.isLt⟩) i'))
        (fun j : Fin i.val ↦ u k ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u k i := by
  classical
  let S : Finset (Fin m) :=
    Finset.univ.filter fun k : Fin m ↦ mlcSCDecode W φ n A frozen y k ≠ u k
  have hS : S.Nonempty := by
    rw [Function.ne_iff] at hne
    rcases hne with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ : Fin m := S.min' hS
  have hk₀Ne : mlcSCDecode W φ n A frozen y k₀ ≠ u k₀ :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hpre :
      (fun i' ↦ (y i', fun k' : Fin k₀.val ↦
        polarEncodeEquiv n
          (mlcSCDecode W φ n A frozen y ⟨k'.val, lt_trans k'.isLt k₀.isLt⟩) i')) =
      (fun i' ↦ (y i', fun k' : Fin k₀.val ↦
        polarEncodeEquiv n (u ⟨k'.val, lt_trans k'.isLt k₀.isLt⟩) i')) := by
    funext i'; congr 1; funext k'
    refine congrFun (congrArg (polarEncodeEquiv n) ?_) i'
    let k'₁ : Fin m := ⟨k'.val, lt_trans k'.isLt k₀.isLt⟩
    by_contra hkeq
    have hle : k₀ ≤ k'₁ :=
      Finset.min'_le S k'₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ k'₁, hkeq⟩)
    exact Nat.not_lt_of_ge hle k'.isLt
  have hk₀DecNe :
      polarChannelSCDecode (bitSubchannel W φ k₀) n (A k₀) (frozen k₀)
        (fun i' ↦ (y i', fun k' : Fin k₀.val ↦
          polarEncodeEquiv n (u ⟨k'.val, lt_trans k'.isLt k₀.isLt⟩) i')) ≠ u k₀ := by
    rw [← hpre, ← mlcSCDecode_eq_step]
    exact hk₀Ne
  rcases polarChannelSCDecode_ne_imp_exists_genie_error (bitSubchannel W φ k₀) n (A k₀) (frozen k₀)
    _ (u k₀) (hfrozen k₀) hk₀DecNe with ⟨i, hiA, hiErr⟩
  exact ⟨k₀, i, hiA, hiErr⟩

private def assembleMLCInput {m N : ℕ} (k : Fin m)
    (uPrev : Fin k.val → (Fin N → ZMod 2)) (uk : Fin N → ZMod 2)
    (uSuf : Fin (m - (k.val + 1)) → (Fin N → ZMod 2)) : Fin m → (Fin N → ZMod 2) :=
  fun r ↦
    if h1 : r.val < k.val then uPrev ⟨r.val, h1⟩
    else if h2 : r.val = k.val then uk
    else uSuf ⟨r.val - (k.val + 1),
      Nat.sub_lt_sub_right
        (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp h1) (Ne.symm h2))) r.isLt⟩

private def assembleMLCInputEquiv (m N : ℕ) (k : Fin m) :
    ((Fin k.val → (Fin N → ZMod 2)) × (Fin N → ZMod 2) ×
      (Fin (m - (k.val + 1)) → (Fin N → ZMod 2))) ≃
      (Fin m → (Fin N → ZMod 2)) where
  toFun p := assembleMLCInput k p.1 p.2.1 p.2.2
  invFun u :=
    (fun r ↦ u ⟨r.val, lt_trans r.isLt k.isLt⟩, u k,
     fun s : Fin (m - (k.val + 1)) ↦
       u ⟨k.val + 1 + s.val, Nat.add_lt_of_lt_sub' s.isLt⟩)
  left_inv := fun ⟨uPrev, uk, uSuf⟩ ↦ by
    refine Prod.ext (funext fun r ↦ ?_) (Prod.ext ?_ (funext fun s ↦ ?_))
    · dsimp [assembleMLCInput]; rw [dite_eq_left r.isLt]
    · dsimp [assembleMLCInput]; rw [dite_eq_right (lt_irrefl k.val), dite_eq_left rfl]
    · dsimp [assembleMLCInput]
      have h1 : ¬ (k.val + 1 + s.val < k.val) := by omega
      have h2 : k.val + 1 + s.val ≠ k.val := by omega
      rw [dite_eq_right h1, dite_eq_right h2]; congr 1; ext; dsimp; omega
  right_inv u := by
    funext r
    dsimp [assembleMLCInput]
    split_ifs with h1 h2
    · rfl
    · exact congrArg u (Fin.ext h2.symm)
    · congr 1; ext; dsimp; omega

private lemma assembleMLCInputEquiv_apply (m N : ℕ) (k : Fin m)
    (p : (Fin k.val → (Fin N → ZMod 2)) × (Fin N → ZMod 2) ×
      (Fin (m - (k.val + 1)) → (Fin N → ZMod 2))) :
    assembleMLCInputEquiv m N k p = assembleMLCInput k p.1 p.2.1 p.2.2 :=
  rfl

private theorem polarEncode_assembleMLCInput_eq {m n : ℕ} (k : Fin m)
    (uPrev : Fin k.val → (Fin (2 ^ n) → ZMod 2)) (uk : Fin (2 ^ n) → ZMod 2)
    (uSuf : Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2)) (i' : Fin (2 ^ n)) :
    (fun r : Fin m ↦ polarEncodeEquiv n (assembleMLCInput k uPrev uk uSuf r) i') =
      bitPrefixSuffixEquiv k.is_lt
        (snocBit (fun k' : Fin k.val ↦ polarEncodeEquiv n (uPrev k') i')
          (polarEncodeEquiv n uk i'),
         fun s : Fin (m - (k.val + 1)) ↦ polarEncodeEquiv n (uSuf s) i') := by
  funext r
  dsimp [assembleMLCInput]
  by_cases h1 : r.val < k.val
  · have hlt : r.val < k.val + 1 := by omega
    rw [dite_eq_left h1, bitPrefixSuffixEquiv_apply_lt k.is_lt _ _ r hlt,
      snocBit_apply_lt _ _ ⟨r.val, hlt⟩ h1]
  · by_cases h2 : r.val = k.val
    · have hlt : r.val < k.val + 1 := by omega
      rw [dite_eq_right h1, dite_eq_left h2, bitPrefixSuffixEquiv_apply_lt k.is_lt _ _ r hlt,
        snocBit_apply_eq _ _ ⟨r.val, hlt⟩ h1]
    · have hge : ¬ (r.val < k.val + 1) := by omega
      rw [dite_eq_right h1, dite_eq_right h2, bitPrefixSuffixEquiv_apply_ge k.is_lt _ _ r hge]

private theorem sum_uSuf_mlcPolarEncode_eq {X Y : Type*} {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (n : ℕ) (k : Fin m)
    (uPrev : Fin k.val → (Fin (2 ^ n) → ZMod 2)) (uk : Fin (2 ^ n) → ZMod 2)
    (y : Fin (2 ^ n) → Y) :
    ∑ uSuf : Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2),
        (dmcExtend (2 ^ n) W
          (mlcPolarEncode φ n (assembleMLCInput k uPrev uk uSuf)) y).toReal =
      ((2 : ℝ) ^ (m - 1)) ^ (2 ^ n) *
        (dmcExtend (2 ^ n) (bitSubchannel W φ k) (polarEncodeEquiv n uk)
          (fun i' ↦ (y i', fun k' : Fin k.val ↦ polarEncodeEquiv n (uPrev k') i'))).toReal := by
  let eSuf : (Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2)) ≃
      (Fin (2 ^ n) → (Fin (m - (k.val + 1)) → ZMod 2)) :=
    (Equiv.piCongrRight fun _ ↦ polarEncodeEquiv n).trans
      (Equiv.piComm fun _ _ ↦ ZMod 2)
  let g (i' : Fin (2 ^ n)) (bSuf : Fin (m - (k.val + 1)) → ZMod 2) : ℝ :=
    (W (φ (bitPrefixSuffixEquiv k.is_lt
      (snocBit (fun k' : Fin k.val ↦ polarEncodeEquiv n (uPrev k') i')
        (polarEncodeEquiv n uk i'), bSuf))) (y i')).toReal
  have hrew :
      (∑ uSuf : Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2),
        (dmcExtend (2 ^ n) W
          (mlcPolarEncode φ n (assembleMLCInput k uPrev uk uSuf)) y).toReal) =
      ∑ B : Fin (2 ^ n) → (Fin (m - (k.val + 1)) → ZMod 2),
        ∏ i' : Fin (2 ^ n), g i' (B i') := by
    rw [← eSuf.sum_comp]
    refine Finset.sum_congr rfl fun uSuf _ ↦ ?_
    rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i' _ ↦ ?_
    rw [mlcPolarEncode_def, polarEncode_assembleMLCInput_eq]
    rfl
  rw [hrew, ← Fintype.prod_sum g]
  have hterm : ∀ i' : Fin (2 ^ n),
      (∑ bSuf : Fin (m - (k.val + 1)) → ZMod 2, g i' bSuf) =
      (2 : ℝ) ^ (m - 1) *
        (bitSubchannel W φ k (polarEncodeEquiv n uk i')
          (y i', fun k' : Fin k.val ↦ polarEncodeEquiv n (uPrev k') i')).toReal := fun i' ↦ by
    dsimp [g]
    rw [toReal_bitSubchannel_apply, ← mul_assoc,
      mul_one_div_cancel (pow_ne_zero _ (by norm_num)), one_mul]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod]

private def mlcPrevOutEquiv (Y : Type*) (n k : ℕ) :
    ((Fin (2 ^ n) → Y) × (Fin k → (Fin (2 ^ n) → ZMod 2))) ≃
      (Fin (2 ^ n) → Y × (Fin k → ZMod 2)) where
  toFun p i' := (p.1 i', fun k' ↦ polarEncodeEquiv n (p.2 k') i')
  invFun z := (fun i' ↦ (z i').1, fun k' ↦ polarEncodeEquiv n (fun i' ↦ (z i').2 k'))
  left_inv p := by
    refine Prod.ext rfl (funext fun k' ↦ ?_)
    simp only [polarEncodeEquiv_apply]
    exact vecMul_polarTransformMatrix_vecMul n (p.2 k')
  right_inv z := by
    funext i'
    refine Prod.ext rfl (funext fun k' ↦ ?_)
    simp only [polarEncodeEquiv_apply]
    exact congrFun (vecMul_polarTransformMatrix_vecMul n fun i'' ↦ (z i'').2 k') i'

/-- Single-bit genie-aided error bound for multistage MLC-PCM successive-cancellation decoding:
averaged over uniform `u : Fin m → Fin (2 ^ n) → ZMod 2`, the level-`k`, bit-`i` genie error
probability is at most
`(1 / 2) * bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1`. -/
theorem mlcGenieError_prob_le_bhattacharyya {X Y : Type*} [Fintype Y] {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (n : ℕ)
    (k : Fin m) (i : Fin (2 ^ n)) :
    (1 / (2 : ℝ) ^ (m * 2 ^ n)) *
        ∑ u : Fin m → Fin (2 ^ n) → ZMod 2, ∑ y : Fin (2 ^ n) → Y,
          (dmcExtend (2 ^ n) W (mlcPolarEncode φ n u) y).toReal *
            (if polarSCBitDecision (bitSubchannel W φ k) n i
                (fun i' ↦ (y i', fun k' : Fin k.val ↦
                  polarEncodeEquiv n (u ⟨k'.val, lt_trans k'.isLt k.isLt⟩) i'))
                (fun j : Fin i.val ↦ u k ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u k i
              then 1 else 0) ≤
      (1 / 2 : ℝ) * bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1 := by
  rw [← (assembleMLCInputEquiv m (2 ^ n) k).sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hprev_eq :
      ∀ (uPrev : Fin k.val → (Fin (2 ^ n) → ZMod 2)) (uk : Fin (2 ^ n) → ZMod 2)
        (uSuf : Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2)),
        (fun k' : Fin k.val ↦
            assembleMLCInput k uPrev uk uSuf ⟨k'.val, lt_trans k'.isLt k.isLt⟩) = uPrev := by
    intro uPrev uk uSuf; funext k'; dsimp [assembleMLCInput]; rw [dite_eq_left k'.isLt]
  have hk_eq :
      ∀ (uPrev : Fin k.val → (Fin (2 ^ n) → ZMod 2)) (uk : Fin (2 ^ n) → ZMod 2)
        (uSuf : Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2)),
        assembleMLCInput k uPrev uk uSuf k = uk := by
    intro uPrev uk uSuf; dsimp [assembleMLCInput]
    rw [dite_eq_right (lt_irrefl k.val), dite_eq_left rfl]
  have hprev_enc :
      ∀ (uPrev : Fin k.val → (Fin (2 ^ n) → ZMod 2)) (uk : Fin (2 ^ n) → ZMod 2)
        (uSuf : Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2)) (i' : Fin (2 ^ n)),
        (fun k' : Fin k.val ↦ polarEncodeEquiv n
          (assembleMLCInput k uPrev uk uSuf ⟨k'.val, lt_trans k'.isLt k.isLt⟩) i') =
        (fun k' : Fin k.val ↦ polarEncodeEquiv n (uPrev k') i') := by
    intro uPrev uk uSuf i'
    funext k'
    exact congrFun (congrArg (polarEncodeEquiv n) (congrFun (hprev_eq uPrev uk uSuf) k')) i'
  have hclean :
      (∑ uPrev : Fin k.val → (Fin (2 ^ n) → ZMod 2),
        ∑ uk : Fin (2 ^ n) → ZMod 2,
          ∑ uSuf : Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2),
            ∑ y : Fin (2 ^ n) → Y,
              (dmcExtend (2 ^ n) W
                (mlcPolarEncode φ n (assembleMLCInputEquiv m (2 ^ n) k (uPrev, uk, uSuf)))
                y).toReal *
                (if polarSCBitDecision (bitSubchannel W φ k) n i
                    (fun i' ↦ (y i', fun k' : Fin k.val ↦
                      polarEncodeEquiv n
                        (assembleMLCInputEquiv m (2 ^ n) k (uPrev, uk, uSuf)
                          ⟨k'.val, lt_trans k'.isLt k.isLt⟩) i'))
                    (fun j : Fin i.val ↦
                      assembleMLCInputEquiv m (2 ^ n) k (uPrev, uk, uSuf) k
                        ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠
                    assembleMLCInputEquiv m (2 ^ n) k (uPrev, uk, uSuf) k i
                  then 1 else 0)) =
      ∑ uPrev : Fin k.val → (Fin (2 ^ n) → ZMod 2),
        ∑ uk : Fin (2 ^ n) → ZMod 2,
          ∑ uSuf : Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2),
            ∑ y : Fin (2 ^ n) → Y,
              (dmcExtend (2 ^ n) W
                (mlcPolarEncode φ n (assembleMLCInput k uPrev uk uSuf)) y).toReal *
                (if polarSCBitDecision (bitSubchannel W φ k) n i
                    (fun i' ↦ (y i', fun k' : Fin k.val ↦ polarEncodeEquiv n (uPrev k') i'))
                    (fun j : Fin i.val ↦ uk ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ uk i
                  then 1 else 0) := by
    refine Finset.sum_congr rfl fun uPrev _ ↦ Finset.sum_congr rfl fun uk _ ↦
      Finset.sum_congr rfl fun uSuf _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [assembleMLCInputEquiv_apply, hprev_enc uPrev uk uSuf, hk_eq uPrev uk uSuf]
  rw [hclean]
  have hinner :
      ∀ (uPrev : Fin k.val → (Fin (2 ^ n) → ZMod 2)) (uk : Fin (2 ^ n) → ZMod 2),
        (∑ uSuf : Fin (m - (k.val + 1)) → (Fin (2 ^ n) → ZMod 2),
            ∑ y : Fin (2 ^ n) → Y,
              (dmcExtend (2 ^ n) W
                (mlcPolarEncode φ n (assembleMLCInput k uPrev uk uSuf)) y).toReal *
                (if polarSCBitDecision (bitSubchannel W φ k) n i
                    (fun i' ↦ (y i', fun k' : Fin k.val ↦ polarEncodeEquiv n (uPrev k') i'))
                    (fun j : Fin i.val ↦ uk ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ uk i
                  then 1 else 0)) =
          ((2 : ℝ) ^ (m - 1)) ^ (2 ^ n) *
            ∑ y : Fin (2 ^ n) → Y,
              (dmcExtend (2 ^ n) (bitSubchannel W φ k) (polarEncodeEquiv n uk)
                (mlcPrevOutEquiv Y n k.val (y, uPrev))).toReal *
                (if polarSCBitDecision (bitSubchannel W φ k) n i
                    (mlcPrevOutEquiv Y n k.val (y, uPrev))
                    (fun j : Fin i.val ↦ uk ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ uk i
                  then 1 else 0) := by
    intro uPrev uk
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_uSuf_mlcPolarEncode_eq, mul_assoc, ← Finset.mul_sum]
    rfl
  simp_rw [hinner, ← Finset.mul_sum]
  have hswap :
      (∑ uPrev : Fin k.val → (Fin (2 ^ n) → ZMod 2),
        ∑ uk : Fin (2 ^ n) → ZMod 2,
          ∑ y : Fin (2 ^ n) → Y,
            (dmcExtend (2 ^ n) (bitSubchannel W φ k) (polarEncodeEquiv n uk)
              (mlcPrevOutEquiv Y n k.val (y, uPrev))).toReal *
              (if polarSCBitDecision (bitSubchannel W φ k) n i
                  (mlcPrevOutEquiv Y n k.val (y, uPrev))
                  (fun j : Fin i.val ↦ uk ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ uk i
                then 1 else 0)) =
      ∑ uk : Fin (2 ^ n) → ZMod 2,
        ∑ z : Fin (2 ^ n) → Y × (Fin k.val → ZMod 2),
          (dmcExtend (2 ^ n) (bitSubchannel W φ k) (polarEncodeEquiv n uk) z).toReal *
            (if polarSCBitDecision (bitSubchannel W φ k) n i z
                (fun j : Fin i.val ↦ uk ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ uk i
              then 1 else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun uk _ ↦ ?_
    rw [← (mlcPrevOutEquiv Y n k.val).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rw [hswap, ← mul_assoc]
  have hm_pos : 1 ≤ m := lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hpow :
      (1 / (2 : ℝ) ^ (m * 2 ^ n)) * ((2 : ℝ) ^ (m - 1)) ^ (2 ^ n) =
        1 / (2 : ℝ) ^ (2 ^ n) := by
    rw [← pow_mul]
    have hexp : m * 2 ^ n = (m - 1) * 2 ^ n + 2 ^ n := by
      calc
        m * 2 ^ n = ((m - 1) + 1) * 2 ^ n := by rw [Nat.sub_add_cancel hm_pos]
        _ = (m - 1) * 2 ^ n + 2 ^ n := by ring
    rw [hexp, pow_add]
    field_simp
  rw [hpow]
  exact geniePolarSCError_prob_le_bhattacharyya (bitSubchannel W φ k) n i

/-- Equivalence indexing all `2 ^ totalInfoBits A` joint message assignments across the `m`
component polar codes. -/
@[expose] def mlcMsgEquiv {m N : ℕ} (A : Fin m → Finset (Fin N)) :
    (∀ k : Fin m, A k → ZMod 2) ≃ Fin (2 ^ totalInfoBits A) :=
  Fintype.equivFinOfCardEq (by
    simp [Fintype.card_pi, ZMod.card, Finset.prod_pow_eq_pow_sum, totalInfoBits_def])

/-- Zero-padded extension of component frozen-bit assignments to `Fin m → Fin N → ZMod 2`. -/
@[expose] def mlcExtendFrozen {m N : ℕ} (A : Fin m → Finset (Fin N))
    (frozen : ∀ k : Fin m, {j : Fin N // j ∉ A k} → ZMod 2) : Fin m → Fin N → ZMod 2 :=
  fun k j ↦ if h : j ∈ A k then 0 else frozen k ⟨j, h⟩

/-- Deterministic `(2^n, 2^K)` multistage MLC-PCM polar block code (`K = totalInfoBits A`) using
`mlcPolarEncode` and the multistage successive-cancellation decoder `mlcSCDecode`. -/
@[expose] def mlcSCBlockCode {X Y : Type*} {m : ℕ} (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n)))
    (frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2) :
    ChannelBlockCode X Y (2 ^ n) (2 ^ totalInfoBits A) where
  encoder idx :=
    mlcPolarEncode φ n fun k ↦ polarMergeBits (A k) ((mlcMsgEquiv A).symm idx k) (frozen k)
  decoder y :=
    mlcMsgEquiv A fun k (j : A k) ↦
      mlcSCDecode W φ n A (mlcExtendFrozen A frozen) y k j.1

private theorem mlcSCBlockCode_indicator_le {X Y : Type*} {m : ℕ} (W : DiscreteChannel X Y)
    (φ : (Fin m → ZMod 2) → X) (n : ℕ) (A : Fin m → Finset (Fin (2 ^ n)))
    (msg : ∀ k : Fin m, A k → ZMod 2)
    (frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2)
    (y : Fin (2 ^ n) → Y) :
    (if (mlcSCBlockCode W φ n A frozen).decoder y ≠ mlcMsgEquiv A msg then (1 : ℝ) else 0) ≤
      ∑ k : Fin m, ∑ i ∈ A k,
        if polarSCBitDecision (bitSubchannel W φ k) n i
            (fun i' ↦ (y i', fun k' : Fin k.val ↦
              polarEncodeEquiv n
                (polarMergeBits (A ⟨k'.val, lt_trans k'.isLt k.isLt⟩)
                  (msg ⟨k'.val, lt_trans k'.isLt k.isLt⟩)
                  (frozen ⟨k'.val, lt_trans k'.isLt k.isLt⟩)) i'))
            (fun j : Fin i.val ↦
              polarMergeBits (A k) (msg k) (frozen k) ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠
            polarMergeBits (A k) (msg k) (frozen k) i then 1 else 0 := by
  by_cases hdec : (mlcSCBlockCode W φ n A frozen).decoder y = mlcMsgEquiv A msg
  · simp only [hdec, ne_eq, not_true_eq_false, ↓reduceIte]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  · simp only [hdec, ne_eq, not_false_eq_true, ↓reduceIte]
    let u : Fin m → Fin (2 ^ n) → ZMod 2 := fun k ↦ polarMergeBits (A k) (msg k) (frozen k)
    have hne_u : mlcSCDecode W φ n A (mlcExtendFrozen A frozen) y ≠ u := by
      intro heq; apply hdec; dsimp [mlcSCBlockCode]; congr 1; funext k j
      rw [congrFun (congrFun heq k) j.1]
      exact polarMergeBits_mem (A k) (msg k) (frozen k) j.2
    have hfrozen_u : ∀ (k : Fin m) (i : Fin (2 ^ n)),
        i ∉ A k → u k i = mlcExtendFrozen A frozen k i := by
      intro k i hi; dsimp [u, mlcExtendFrozen]
      rw [polarMergeBits_notMem (A k) (msg k) (frozen k) hi, dite_eq_right hi]
    rcases mlcSCDecode_ne_imp_exists_genie_error W φ n A (mlcExtendFrozen A frozen) y u
      hfrozen_u hne_u with ⟨k₀, i₀, hi₀A, hi₀Err⟩
    let ind (k : Fin m) (i : Fin (2 ^ n)) : ℝ :=
      if polarSCBitDecision (bitSubchannel W φ k) n i
          (fun i' ↦ (y i', fun k' : Fin k.val ↦
            polarEncodeEquiv n (u ⟨k'.val, lt_trans k'.isLt k.isLt⟩) i'))
          (fun j : Fin i.val ↦ u k ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u k i
        then 1 else 0
    have hind0 : ∀ (k : Fin m) (i : Fin (2 ^ n)), 0 ≤ ind k i :=
      fun _ _ ↦ by dsimp [ind]; split_ifs <;> norm_num
    calc
      (1 : ℝ) = ind k₀ i₀ := by dsimp [ind]; rw [ite_eq_left hi₀Err]
      _ ≤ ∑ i ∈ A k₀, ind k₀ i :=
        Finset.single_le_sum (f := fun i ↦ ind k₀ i) (fun i _ ↦ hind0 k₀ i) hi₀A
      _ ≤ ∑ k : Fin m, ∑ i ∈ A k, ind k i :=
        Finset.single_le_sum (f := fun k ↦ ∑ i ∈ A k, ind k i)
          (fun k _ ↦ Finset.sum_nonneg fun i _ ↦ hind0 k i) (Finset.mem_univ k₀)

private def mlcMergeBitsEquiv {m N : ℕ} (A : Fin m → Finset (Fin N)) :
    ((∀ k : Fin m, A k → ZMod 2) ×
      (∀ k : Fin m, {j : Fin N // j ∉ A k} → ZMod 2)) ≃
      (Fin m → Fin N → ZMod 2) where
  toFun p k := polarMergeBits (A k) (p.1 k) (p.2 k)
  invFun u := (fun k j ↦ u k j.1, fun k j ↦ u k j.1)
  left_inv := fun ⟨msg, frozen⟩ ↦
    Prod.ext
      (funext fun k ↦ funext fun j ↦ polarMergeBits_mem (A k) (msg k) (frozen k) j.2)
      (funext fun k ↦ funext fun j ↦ polarMergeBits_notMem (A k) (msg k) (frozen k) j.2)
  right_inv u := funext fun k ↦ funext fun j ↦ by
    by_cases hj : j ∈ A k
    · exact polarMergeBits_mem (A k) _ _ hj
    · exact polarMergeBits_notMem (A k) _ _ hj

/-- Averaged over all frozen-bit vectors, the average block decoding error probability of
`mlcSCBlockCode W φ n A frozen` is bounded above by
`(1 / 2) * ∑ k : Fin m, ∑ i ∈ A k,
  bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1`. -/
theorem mean_avgBlockError_mlcSCBlockCode_le {X Y : Type*} [Fintype Y] {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (n : ℕ)
    (A : Fin m → Finset (Fin (2 ^ n))) :
    (1 / (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A)) *
        ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
          avgBlockError W (mlcSCBlockCode W φ n A frozen) ≤
      (1 / 2 : ℝ) * ∑ k : Fin m, ∑ i ∈ A k,
        bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1 := by
  have htot_le : totalInfoBits A ≤ m * 2 ^ n := totalInfoBits_le A
  have hpow_comb :
      (1 / (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A)) * ((1 : ℝ) / (2 : ℝ) ^ totalInfoBits A) =
        1 / (2 : ℝ) ^ (m * 2 ^ n) := by
    have hsplit :
        (2 : ℝ) ^ (m * 2 ^ n) =
          (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A) * (2 : ℝ) ^ totalInfoBits A := by
      conv_lhs =>
        rw [show m * 2 ^ n = (m * 2 ^ n - totalInfoBits A) + totalInfoBits A by omega, pow_add]
    rw [hsplit]; field_simp
  have hrew :
      (1 / (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A)) *
          ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
            avgBlockError W (mlcSCBlockCode W φ n A frozen) =
        (1 / (2 : ℝ) ^ (m * 2 ^ n)) *
          ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
            ∑ msg : ∀ k : Fin m, A k → ZMod 2, ∑ y : Fin (2 ^ n) → Y,
              (dmcExtend (2 ^ n) W
                (mlcPolarEncode φ n fun k ↦ polarMergeBits (A k) (msg k) (frozen k)) y).toReal *
                (if (mlcSCBlockCode W φ n A frozen).decoder y ≠
                  mlcMsgEquiv A msg then 1 else 0) := by
    simp_rw [avgBlockError_def, codeWordError_def, div_eq_inv_mul, ← Finset.mul_sum]
    have hconst :
        ((2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A))⁻¹ * 1 * ((2 : ℝ) ^ totalInfoBits A)⁻¹ =
          ((2 : ℝ) ^ (m * 2 ^ n))⁻¹ * 1 := by
      simpa [one_div] using hpow_comb
    rw [← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, hconst]
    congr 1
    refine Finset.sum_congr rfl fun frozen _ ↦ ?_
    rw [← (mlcMsgEquiv A).sum_comp]
    refine Finset.sum_congr rfl fun msg _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Equiv.symm_apply_apply, mlcSCBlockCode]
    by_cases h :
        (mlcMsgEquiv A fun k (j : A k) ↦
          mlcSCDecode W φ n A (mlcExtendFrozen A frozen) y k j.1) ≠
        mlcMsgEquiv A msg <;> simp [h]
  rw [hrew]
  let term (u : Fin m → Fin (2 ^ n) → ZMod 2) (y : Fin (2 ^ n) → Y)
      (k : Fin m) (i : Fin (2 ^ n)) : ℝ :=
    (dmcExtend (2 ^ n) W (mlcPolarEncode φ n u) y).toReal *
      (if polarSCBitDecision (bitSubchannel W φ k) n i
          (fun i' ↦ (y i', fun k' : Fin k.val ↦
            polarEncodeEquiv n (u ⟨k'.val, lt_trans k'.isLt k.isLt⟩) i'))
          (fun j : Fin i.val ↦ u k ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u k i
        then 1 else 0)
  have hunion :
      (∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
          ∑ msg : ∀ k : Fin m, A k → ZMod 2, ∑ y : Fin (2 ^ n) → Y,
            (dmcExtend (2 ^ n) W
              (mlcPolarEncode φ n fun k ↦ polarMergeBits (A k) (msg k) (frozen k)) y).toReal *
              (if (mlcSCBlockCode W φ n A frozen).decoder y ≠
                mlcMsgEquiv A msg then 1 else 0)) ≤
        ∑ k : Fin m, ∑ i ∈ A k,
          ∑ u : Fin m → Fin (2 ^ n) → ZMod 2, ∑ y : Fin (2 ^ n) → Y, term u y k i := by
    calc
      _ ≤ ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
            ∑ msg : ∀ k : Fin m, A k → ZMod 2, ∑ y : Fin (2 ^ n) → Y,
              ∑ k : Fin m, ∑ i ∈ A k,
                term (fun r ↦ polarMergeBits (A r) (msg r) (frozen r)) y k i := by
        refine Finset.sum_le_sum fun frozen _ ↦ Finset.sum_le_sum fun msg _ ↦
          Finset.sum_le_sum fun y _ ↦ ?_
        dsimp [term]
        simp_rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left
          (mlcSCBlockCode_indicator_le W φ n A msg frozen y) ENNReal.toReal_nonneg
      _ = ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
            ∑ msg : ∀ k : Fin m, A k → ZMod 2, ∑ k : Fin m, ∑ i ∈ A k, ∑ y : Fin (2 ^ n) → Y,
              term (fun r ↦ polarMergeBits (A r) (msg r) (frozen r)) y k i := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
            ∑ k : Fin m, ∑ i ∈ A k, ∑ msg : ∀ k : Fin m, A k → ZMod 2, ∑ y : Fin (2 ^ n) → Y,
              term (fun r ↦ polarMergeBits (A r) (msg r) (frozen r)) y k i := by
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin m, ∑ i ∈ A k,
            ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
              ∑ msg : ∀ k : Fin m, A k → ZMod 2, ∑ y : Fin (2 ^ n) → Y,
                term (fun r ↦ polarMergeBits (A r) (msg r) (frozen r)) y k i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin m, ∑ i ∈ A k,
            ∑ u : Fin m → Fin (2 ^ n) → ZMod 2, ∑ y : Fin (2 ^ n) → Y, term u y k i := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← (mlcMergeBitsEquiv A).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
        rfl
  calc
    _ ≤ (1 / (2 : ℝ) ^ (m * 2 ^ n)) *
          ∑ k : Fin m, ∑ i ∈ A k,
            ∑ u : Fin m → Fin (2 ^ n) → ZMod 2, ∑ y : Fin (2 ^ n) → Y, term u y k i :=
        mul_le_mul_of_nonneg_left hunion (by positivity)
    _ = ∑ k : Fin m, ∑ i ∈ A k,
          (1 / (2 : ℝ) ^ (m * 2 ^ n)) *
            ∑ u : Fin m → Fin (2 ^ n) → ZMod 2, ∑ y : Fin (2 ^ n) → Y, term u y k i := by
        simp_rw [Finset.mul_sum]
    _ ≤ ∑ k : Fin m, ∑ i ∈ A k,
          (1 / 2 : ℝ) * bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦
          mlcGenieError_prob_le_bhattacharyya W φ n k i
    _ = (1 / 2 : ℝ) * ∑ k : Fin m, ∑ i ∈ A k,
          bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1 := by
        simp_rw [← Finset.mul_sum]

/-- **Multistage MLC-PCM Successive Cancellation Error Bound**: for every modulation channel `W`,
symbol mapper `φ`, polarization depth `n`, and component information sets `A`, there exists a
deterministic `(2^n, 2^K)` multistage MLC-PCM block code achieving
`avgBlockError W C ≤ (1 / 2) * ∑ k : Fin m, ∑ i ∈ A k, Z(W_k^{(i)})`. -/
theorem exists_mlcSCBlockCode_avgBlockError_le {X Y : Type*} [Fintype Y] {m : ℕ}
    (W : DiscreteChannel X Y) (φ : (Fin m → ZMod 2) → X) (n : ℕ)
    (A : Fin m → Finset (Fin (2 ^ n))) :
    ∃ C : ChannelBlockCode X Y (2 ^ n) (2 ^ totalInfoBits A),
      avgBlockError W C ≤
        (1 / 2 : ℝ) * ∑ k : Fin m, ∑ i ∈ A k,
          bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1 := by
  by_contra! hall
  have hcard_frozen :
      Fintype.card (∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2) =
        2 ^ (m * 2 ^ n - totalInfoBits A) := by
    have hcard_k : ∀ k : Fin m,
        Fintype.card ({j : Fin (2 ^ n) // j ∉ A k} → ZMod 2) = 2 ^ (2 ^ n - (A k).card) := by
      intro k
      rw [Fintype.card_fun, ZMod.card 2, Fintype.card_subtype_compl]
      simp
    rw [Fintype.card_pi]
    simp_rw [hcard_k, Finset.prod_pow_eq_pow_sum]
    congr 1
    have hle : ∀ k ∈ (Finset.univ : Finset (Fin m)), (A k).card ≤ 2 ^ n := fun k _ ↦
      (Finset.card_le_univ (A k)).trans_eq (Fintype.card_fin (2 ^ n))
    have hsum_add :
        (∑ k : Fin m, (2 ^ n - (A k).card)) + totalInfoBits A = m * 2 ^ n := by
      rw [totalInfoBits_def, ← Finset.sum_add_distrib]
      calc
        ∑ k : Fin m, (2 ^ n - (A k).card + (A k).card) = ∑ _k : Fin m, 2 ^ n :=
          Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hle k (Finset.mem_univ k))
        _ = m * 2 ^ n := by simp
    omega
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A) := by positivity
  have hsum_gt :
      (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A) *
          ((1 / 2 : ℝ) * ∑ k : Fin m, ∑ i ∈ A k,
            bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1) <
        ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
          avgBlockError W (mlcSCBlockCode W φ n A frozen) := by
    calc
      (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A) *
          ((1 / 2 : ℝ) * ∑ k : Fin m, ∑ i ∈ A k,
            bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1) =
        ∑ _frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
          ((1 / 2 : ℝ) * ∑ k : Fin m, ∑ i ∈ A k,
            bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_frozen, nsmul_eq_mul, Nat.cast_pow,
          Nat.cast_ofNat]
      _ < _ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun frozen _ ↦
          hall (mlcSCBlockCode W φ n A frozen)
  have hmean_gt :
      (1 / 2 : ℝ) * ∑ k : Fin m, ∑ i ∈ A k,
          bhattacharyyaCoeff (polarizedSubchannel (bitSubchannel W φ k) n i) 0 1 <
        (1 / (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A)) *
          ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
            avgBlockError W (mlcSCBlockCode W φ n A frozen) := by
    rw [show (1 / (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A)) *
          ∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
            avgBlockError W (mlcSCBlockCode W φ n A frozen) =
        (∑ frozen : ∀ k : Fin m, {j : Fin (2 ^ n) // j ∉ A k} → ZMod 2,
          avgBlockError W (mlcSCBlockCode W φ n A frozen)) /
          (2 : ℝ) ^ (m * 2 ^ n - totalInfoBits A) by ring,
      lt_div_iff₀ hpos, mul_comm]
    exact hsum_gt
  exact not_lt_of_ge (mean_avgBlockError_mlcSCBlockCode_le W φ n A) hmean_gt

end MultistageMLCSCCoding


end Papers.arxiv_2011_10308

end
