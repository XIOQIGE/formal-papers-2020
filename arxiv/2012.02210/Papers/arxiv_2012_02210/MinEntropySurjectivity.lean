module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, Or Meir, Avishay Tal,
   "Shrinkage under Random Projections, and Cubic Formula Lower Bounds for $\mathsf{AC}^0$",
   arXiv:2012.02210 (v3), https://arxiv.org/abs/2012.02210, DOI:
   https://doi.org/10.4086/toc.2023.v019a007. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_02210.KhrapchenkoMeasures
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binary Encoding of General-Alphabet Functions and Lemma B.6 (`arXiv:2012.02210v3`, Appendix B)

This module formalizes the binary-encoding lower bounds and min-entropy Khrapchenko bound for
surjectivity from Appendix B of Filmus, Meir, and Tal (`arXiv:2012.02210v3`):

* **Lemma B.3 (`lemma_Khr_Amb`)**:
  $\mathrm{Adv}_s(\mathrm{encodeAlphFun}\,\mathrm{dec}\,f) \ge \sqrt{\mathrm{Khr}_{H_\infty}(f)}$.
* **Corollary B.4 (`cor_min_entropy_khrapchenko_lower_bound`)**:
  $L(\mathrm{encodeAlphFun}\,\mathrm{dec}\,f) \ge \mathrm{Khr}_{H_\infty}(f)$.
* **Corollary B.5 (`cor_min_khrapchenko_hiding`)**: existence of a
  $\sqrt{1 / \mathrm{Khr}_{H_\infty}(f)}$-hiding projection to a single variable for
  $\mathrm{encodeAlphFun}\,\mathrm{dec}\,f$.
* **Symbol multiplicities (`symMult`)**, binary symbol encoding (`encSymbol`,
  `decodeSymbol_encSymbol`), and **Lemma B.6 (`lemma_surj_khrap`)**:
  $\mathrm{Khr}_{H_\infty}(\mathrm{Surj}_{[2s+1], 3s+1}) \ge 2 s^2$ (and $(s+1)(2s+2)$ for
  $s \ge 1$).
-/

public section

namespace Papers.arxiv_2012_02210

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability.PMF
open Finset
open scoped BigOperators ENNReal

/-! ## Binary Encoding of General-Alphabet Functions: Lemma B.3 and Corollaries B.4 & B.5 -/

/-- Binary-encoded version of $f : \Sigma^n \to \{0, 1\}$ on $n \cdot b$ bits via a per-symbol
decoder `dec : BitString b → Alph` (`v019a007.tex:2651-2655`). -/
@[expose] def encodeAlphFun {Alph : Type*} {n b : ℕ} (dec : Cslib.BitString b → Alph)
    (f : (Fin n → Alph) → Bool) : BoolFun (n * b) :=
  fun x => f fun i => dec fun c => x (finProdFinEquiv (i, c))

/-- **Lemma B.3** (`lemma:Khr-Amb`, `v019a007.tex:2657-2674`):
for every finite alphabet `Alph`, encoder/decoder pair `(enc, dec)` with `∀ s, dec (enc s) = s`,
and function $f : \Sigma^n \to \{0, 1\}$,
$\mathrm{Adv}_s(\mathrm{encodeAlphFun}\,\mathrm{dec}\,f) \ge \sqrt{\mathrm{Khr}_{H_\infty}(f)}$. -/
theorem lemma_Khr_Amb {Alph : Type*} [Fintype Alph] [DecidableEq Alph] {n b : ℕ}
    {enc : Alph → Cslib.BitString b} {dec : Cslib.BitString b → Alph}
    (hdec : ∀ s, dec (enc s) = s) (f : (Fin n → Alph) → Bool) :
    Real.sqrt (minEntropyKhrapchenko f) ≤ softAdversary (encodeAlphFun dec f) := by
  classical
  by_cases hf : IsConstant f
  · rw [minEntropyKhrapchenko_eq_zero_of_isConstant hf, Real.sqrt_zero]
    exact softAdversary_nonneg _
  · obtain ⟨μ, hμ, hkm_eq, -, -⟩ := exists_attains_minEntropyKhrapchenko hf
    obtain ⟨p₀, hp₀⟩ := μ.support_nonempty
    obtain ⟨i₀, hi₀, -⟩ := hammingDist_eq_one_iff.mp (hμ p₀ hp₀).2.2
    have : Nonempty Alph := ⟨p₀.1 i₀⟩
    have hn_ne : NeZero n := ⟨fun hn => by subst hn; exact i₀.elim0⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    have hinj_enc : Function.Injective enc := Function.LeftInverse.injective hdec
    have hb_ne : NeZero b := ⟨fun hb0 => by
      subst hb0
      exact hi₀ (hinj_enc (Subsingleton.elim (enc (p₀.1 i₀)) (enc (p₀.2 i₀))))⟩
    have hnb_ne : NeZero (n * b) := ⟨Nat.mul_ne_zero (NeZero.ne n) (NeZero.ne b)⟩
    let liftStr (w : Fin n → Alph) : Cslib.BitString (n * b) :=
      fun u => enc (w (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2
    have hdec_lift : ∀ w : Fin n → Alph, encodeAlphFun dec f (liftStr w) = f w := by
      intro w
      simp only [encodeAlphFun, liftStr, Equiv.symm_apply_apply, hdec]
    have hinj_lift : Function.Injective liftStr := by
      intro w₁ w₂ heq
      funext i
      apply hinj_enc
      funext c
      have h := congrFun heq (finProdFinEquiv (i, c))
      dsimp only [liftStr] at h
      rwa [Equiv.symm_apply_apply] at h
    let μ_bin : PMF (Cslib.BitString (n * b) × Cslib.BitString (n * b)) :=
      μ.map fun q => (liftStr q.1, liftStr q.2)
    have hμ_bin_dist : IsSoftAdvDist (encodeAlphFun dec f) μ_bin := by
      intro q' hq'
      rw [PMF.mem_support_map_iff] at hq'
      obtain ⟨q, hqs, rfl⟩ := hq'
      rw [hdec_lift, hdec_lift]
      exact ⟨(hμ q hqs).1, (hμ q hqs).2.1⟩
    have hprob_bin : ∀ S : Set (Cslib.BitString (n * b) × Cslib.BitString (n * b)),
        probPMF μ_bin S = probPMF μ {q | (liftStr q.1, liftStr q.2) ∈ S} :=
      probPMF_map μ (fun q => (liftStr q.1, liftStr q.2))
    obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_khrDistQ0_and_Q1 hμ
    have hq0_pos : 0 < khrDistQ0 μ := lt_of_lt_of_le (by positivity) hq0_ge
    have hq1_pos : 0 < khrDistQ1 μ := lt_of_lt_of_le (by positivity) hq1_ge
    have hQ1_le : softAdvQ1 μ_bin ≤ khrDistQ1 μ := by
      refine softAdvQ1_le_of_forall fun a_bin u => ?_
      refine condProbPMF_le_of_mul_le hq1_pos.le ?_
      have hinter : ({q' : Cslib.BitString (n * b) × Cslib.BitString (n * b) | q'.1 u ≠ q'.2 u} ∩
          {q' | q'.1 = a_bin}) = {q' | q'.1 u ≠ q'.2 u ∧ q'.1 = a_bin} := rfl
      rw [hinter, hprob_bin, hprob_bin]
      change probPMF μ {q | liftStr q.1 u ≠ liftStr q.2 u ∧ liftStr q.1 = a_bin} ≤
        khrDistQ1 μ * probPMF μ {q | liftStr q.1 = a_bin}
      by_cases hex_a : ∃ a : Fin n → Alph, liftStr a = a_bin
      · obtain ⟨a, rfl⟩ := hex_a
        let i := (finProdFinEquiv.symm u).1
        have hsub : {q : (Fin n → Alph) × (Fin n → Alph) |
            liftStr q.1 u ≠ liftStr q.2 u ∧ liftStr q.1 = liftStr a} ⊆
            ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = a}) := by
          intro q ⟨hbit, hl⟩
          refine ⟨fun heq_i => hbit ?_, hinj_lift hl⟩
          dsimp only [liftStr, i] at heq_i ⊢
          rw [heq_i]
        have heq_den : {q : (Fin n → Alph) × (Fin n → Alph) | liftStr q.1 = liftStr a} =
            {q | q.1 = a} := by ext q; simp [hinj_lift.eq_iff]
        rw [heq_den]
        by_cases hd0 : probPMF μ {q | q.1 = a} = 0
        · have hn0 : probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.1 = a}) = 0 :=
            le_antisymm ((probPMF_mono μ Set.inter_subset_right).trans hd0.le) (probPMF_nonneg _ _)
          exact (probPMF_mono μ hsub).trans (by rw [hn0, hd0, mul_zero])
        · have hd_pos : 0 < probPMF μ {q | q.1 = a} :=
            lt_of_le_of_ne (probPMF_nonneg _ _) (Ne.symm hd0)
          have hc := condProb_le_khrDistQ1 μ a i
          rw [condProbPMF_of_ne_zero _ _ _ hd0, div_le_iff₀ hd_pos] at hc
          exact (probPMF_mono μ hsub).trans hc
      · push Not at hex_a
        have h0L : probPMF μ {q | liftStr q.1 u ≠ liftStr q.2 u ∧ liftStr q.1 = a_bin} = 0 :=
          probPMF_eq_zero_of_forall_notMem μ fun q h => hex_a q.1 h.2
        have h0R : probPMF μ {q | liftStr q.1 = a_bin} = 0 :=
          probPMF_eq_zero_of_forall_notMem μ fun q h => hex_a q.1 h
        rw [h0L, h0R, mul_zero]
    have hQ0_le : softAdvQ0 μ_bin ≤ khrDistQ0 μ := by
      refine softAdvQ0_le_of_forall fun b_bin u => ?_
      refine condProbPMF_le_of_mul_le hq0_pos.le ?_
      have hinter : ({q' : Cslib.BitString (n * b) × Cslib.BitString (n * b) | q'.1 u ≠ q'.2 u} ∩
          {q' | q'.2 = b_bin}) = {q' | q'.1 u ≠ q'.2 u ∧ q'.2 = b_bin} := rfl
      rw [hinter, hprob_bin, hprob_bin]
      change probPMF μ {q | liftStr q.1 u ≠ liftStr q.2 u ∧ liftStr q.2 = b_bin} ≤
        khrDistQ0 μ * probPMF μ {q | liftStr q.2 = b_bin}
      by_cases hex_b : ∃ b₀ : Fin n → Alph, liftStr b₀ = b_bin
      · obtain ⟨b₀, rfl⟩ := hex_b
        let i := (finProdFinEquiv.symm u).1
        have hsub : {q : (Fin n → Alph) × (Fin n → Alph) |
            liftStr q.1 u ≠ liftStr q.2 u ∧ liftStr q.2 = liftStr b₀} ⊆
            ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = b₀}) := by
          intro q ⟨hbit, hl⟩
          refine ⟨fun heq_i => hbit ?_, hinj_lift hl⟩
          dsimp only [liftStr, i] at heq_i ⊢
          rw [heq_i]
        have heq_den : {q : (Fin n → Alph) × (Fin n → Alph) | liftStr q.2 = liftStr b₀} =
            {q | q.2 = b₀} := by ext q; simp [hinj_lift.eq_iff]
        rw [heq_den]
        by_cases hd0 : probPMF μ {q | q.2 = b₀} = 0
        · have hn0 : probPMF μ ({q | q.1 i ≠ q.2 i} ∩ {q | q.2 = b₀}) = 0 :=
            le_antisymm ((probPMF_mono μ Set.inter_subset_right).trans hd0.le) (probPMF_nonneg _ _)
          exact (probPMF_mono μ hsub).trans (by rw [hn0, hd0, mul_zero])
        · have hd_pos : 0 < probPMF μ {q | q.2 = b₀} :=
            lt_of_le_of_ne (probPMF_nonneg _ _) (Ne.symm hd0)
          have hc := condProb_le_khrDistQ0 μ b₀ i
          rw [condProbPMF_of_ne_zero _ _ _ hd0, div_le_iff₀ hd_pos] at hc
          exact (probPMF_mono μ hsub).trans hc
      · push Not at hex_b
        have h0L : probPMF μ {q | liftStr q.1 u ≠ liftStr q.2 u ∧ liftStr q.2 = b_bin} = 0 :=
          probPMF_eq_zero_of_forall_notMem μ fun q h => hex_b q.2 h.2
        have h0R : probPMF μ {q | liftStr q.2 = b_bin} = 0 :=
          probPMF_eq_zero_of_forall_notMem μ fun q h => hex_b q.2 h
        rw [h0L, h0R, mul_zero]
    refine (?_ : Real.sqrt (minEntropyKhrapchenko f) ≤ softAdvVal μ_bin).trans
      (le_softAdversary hμ_bin_dist)
    obtain ⟨hbq0_ge, -, hbq1_ge, -⟩ := one_div_le_softAdvQ0_and_Q1 hμ_bin_dist
    have hnb_pos : (0 : ℝ) < (n * b : ℕ) := Nat.cast_pos.mpr (NeZero.pos (n * b))
    have hbq0_pos : 0 < softAdvQ0 μ_bin := lt_of_lt_of_le (by positivity) hbq0_ge
    have hbq1_pos : 0 < softAdvQ1 μ_bin := lt_of_lt_of_le (by positivity) hbq1_ge
    rw [hkm_eq, khrDistVal_eq, softAdvVal_eq]
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul (one_div_le_one_div_of_le hbq1_pos hQ1_le)
      (one_div_le_one_div_of_le hbq0_pos hQ0_le) (by positivity) (by positivity)

/-- **Corollary B.4** (`cor:min-entropy-khrapchenko-lower-bound`, `v019a007.tex:2682-2686`):
for every finite alphabet `Alph`, encoder/decoder pair `(enc, dec)` with `∀ s, dec (enc s) = s`,
and function $f : \Sigma^n \to \{0, 1\}$,
$L(\mathrm{encodeAlphFun}\,\mathrm{dec}\,f) \ge \mathrm{Khr}_{H_\infty}(f)$. -/
theorem cor_min_entropy_khrapchenko_lower_bound {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    {n b : ℕ} {enc : Alph → Cslib.BitString b} {dec : Cslib.BitString b → Alph}
    (hdec : ∀ s, dec (enc s) = s) (f : (Fin n → Alph) → Bool) :
    minEntropyKhrapchenko f ≤ (formulaComplexity (encodeAlphFun dec f) : ℝ) := by
  have hkm_nn : 0 ≤ minEntropyKhrapchenko f := by
    by_cases hf : IsConstant f
    · simp [minEntropyKhrapchenko_eq_zero_of_isConstant hf]
    · obtain ⟨_, -, _, hge1, -⟩ := exists_attains_minEntropyKhrapchenko hf
      linarith
  have hle := lemma_Khr_Amb hdec f
  calc minEntropyKhrapchenko f
      = (Real.sqrt (minEntropyKhrapchenko f)) ^ 2 := (Real.sq_sqrt hkm_nn).symm
    _ ≤ softAdversary (encodeAlphFun dec f) ^ 2 :=
        sq_le_sq' (by linarith [Real.sqrt_nonneg (minEntropyKhrapchenko f)]) hle
    _ ≤ (formulaComplexity (encodeAlphFun dec f) : ℝ) := prop_L_Am _

/-- **Corollary B.5** (`cor:min-khrapchenko-hiding`, `v019a007.tex:2692-2698`):
for every non-constant $f : \Sigma^n \to \{0, 1\}$ and encoder/decoder pair `(enc, dec)` with
`∀ s, dec (enc s) = s`, there exists a $\sqrt{1 / \mathrm{Khr}_{H_\infty}(f)}$-hiding projection
to a single variable $y$ under which $(\mathrm{encodeAlphFun}\,\mathrm{dec}\,f)|_{\boldsymbol{\pi}}$
is non-constant with probability $1$. -/
theorem cor_min_khrapchenko_hiding {Alph : Type*} [Fintype Alph] [DecidableEq Alph]
    {n b : ℕ} {enc : Alph → Cslib.BitString b} {dec : Cslib.BitString b → Alph}
    (hdec : ∀ s, dec (enc s) = s) {f : (Fin n → Alph) → Bool} (hf : ¬ IsConstant f) :
    ∃ μ_proj : PMF (Projection (n * b) 1),
      IsHidingProjection (Real.sqrt (1 / minEntropyKhrapchenko f)) μ_proj ∧
      (∀ π ∈ μ_proj.support, ¬ IsConstant (projFun (encodeAlphFun dec f) π)) ∧
      probPMF μ_proj {π | ¬ IsConstant (projFun (encodeAlphFun dec f) π)} = 1 := by
  have hf_bin : ¬ IsConstant (encodeAlphFun dec f) := by
    obtain ⟨⟨a, ha⟩, ⟨b₀, hb₀⟩⟩ := not_isConstant_iff.mp hf
    refine not_isConstant_iff.mpr
      ⟨⟨fun u => enc (a (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2, ?_⟩,
       ⟨fun u => enc (b₀ (finProdFinEquiv.symm u).1) (finProdFinEquiv.symm u).2, ?_⟩⟩ <;>
      simp [encodeAlphFun, hdec, ha, hb₀]
  obtain ⟨μ_proj, hhid, hsupp, hprob1⟩ := lemma_ambainis_hiding hf_bin
  obtain ⟨_, -, _, hge1, -⟩ := exists_attains_minEntropyKhrapchenko hf
  have hkm_pos : 0 < Real.sqrt (minEntropyKhrapchenko f) := Real.sqrt_pos.mpr (by linarith)
  have hle : 1 / softAdversary (encodeAlphFun dec f) ≤ Real.sqrt (1 / minEntropyKhrapchenko f) :=
    (one_div_le_one_div_of_le hkm_pos (lemma_Khr_Amb hdec f)).trans_eq
      (by simp only [one_div, Real.sqrt_inv])
  exact ⟨μ_proj, hhid.mono hle, hsupp, hprob1⟩

/-! ## Surjectivity Multiplicity Helpers and Lemma B.6 -/

/-- Multiplicity $|\{j \in [r] \mid \sigma_j = c\}|$ of a symbol $c$ in
$\sigma : [r] \to \Sigma$. -/
@[expose] def symMult {Alph : Type*} [DecidableEq Alph] {r : ℕ} (σ : Fin r → Alph) (c : Alph) : ℕ :=
  (Finset.univ.filter fun j : Fin r => σ j = c).card

theorem symMult_eq_card_filter {Alph : Type*} [DecidableEq Alph] {r : ℕ}
    (σ : Fin r → Alph) (c : Alph) :
    symMult σ c = (Finset.univ.filter fun j : Fin r => σ j = c).card := rfl

theorem symMult_update {Alph : Type*} [DecidableEq Alph] {r : ℕ}
    (σ : Fin r → Alph) (j : Fin r) {c' : Alph} (hc' : c' ≠ σ j) (c : Alph) :
    symMult (Function.update σ j c') c =
      if c = c' then symMult σ c + 1
      else if c = σ j then symMult σ c - 1
      else symMult σ c := by
  unfold symMult
  by_cases h1 : c = c'
  · subst h1
    have hj_not : j ∉ Finset.univ.filter (fun k => σ k = c) := by simp [hc'.symm]
    have heq : (Finset.univ.filter fun k => Function.update σ j c k = c) =
        insert j (Finset.univ.filter fun k => σ k = c) := by
      ext k; by_cases hk : k = j <;> simp [hk]
    rw [ite_eq_left rfl, heq, Finset.card_insert_of_notMem hj_not]
  · by_cases h2 : c = σ j
    · subst h2
      have hj_mem : j ∈ Finset.univ.filter (fun k => σ k = σ j) := by simp
      have heq : (Finset.univ.filter fun k => Function.update σ j c' k = σ j) =
          (Finset.univ.filter fun k => σ k = σ j).erase j := by
        ext k; by_cases hk : k = j <;> simp [hk, hc']
      rw [ite_eq_right h1, ite_eq_left rfl, heq, Finset.card_erase_of_mem hj_mem]
    · have heq : (Finset.univ.filter fun k => Function.update σ j c' k = c) =
          Finset.univ.filter (fun k => σ k = c) := by
        ext k; by_cases hk : k = j <;> simp [hk, Ne.symm h1, Ne.symm h2]
      simp [h1, h2, heq]

theorem sum_symMult_filter {Alph : Type*} [Fintype Alph] [DecidableEq Alph] {r : ℕ}
    (σ : Fin r → Alph) (P : Alph → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin r => P (σ j)).card =
      ∑ c ∈ Finset.univ.filter P, symMult σ c := by
  have heq : (Finset.univ.filter fun j : Fin r => P (σ j)) =
      (Finset.univ.filter P).biUnion fun c => Finset.univ.filter fun j => σ j = c := by
    ext j; simp
  rw [heq, Finset.card_biUnion]
  · rfl
  · intro c₁ _ c₂ _ hne
    exact Finset.disjoint_filter.mpr fun j _ h1 h2 => hne (h1.symm.trans h2)

/-- Binary encoding of `c : Fin s` into `Nat.clog 2 s` bits via `Nat.testBit`. -/
@[expose] def encSymbol (s : ℕ) (c : Fin s) : Cslib.BitString (Nat.clog 2 s) :=
  fun bit => c.val.testBit bit.val

theorem decodeSymbol_encSymbol {s : ℕ} [NeZero s] (c : Fin s) :
    decodeSymbol s (encSymbol s c) = c := by
  have hsum_bits : ∀ (d m : ℕ), m < 2 ^ d →
      (∑ bit : Fin d, if m.testBit bit.val then 2 ^ bit.val else 0) = m := by
    intro d
    induction d with
    | zero =>
      intro m hm
      simp only [pow_zero, Nat.lt_one_iff] at hm
      subst hm; simp
    | succ d ih =>
      intro m hm
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.testBit_zero, pow_zero, Fin.val_succ, Nat.testBit_succ]
      have hdiv : m / 2 < 2 ^ d := by
        rw [pow_succ'] at hm; omega
      have htail : (∑ x : Fin d, if (m / 2).testBit x.val = true then 2 ^ (x.val + 1) else 0) =
          2 * ∑ x : Fin d, if (m / 2).testBit x.val = true then 2 ^ x.val else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs
        · ring
        · simp
      rw [htail, ih (m / 2) hdiv]
      rcases Nat.mod_two_eq_zero_or_one m with hmod | hmod <;> simp [hmod] <;> omega
  have hlt : c.val < 2 ^ Nat.clog 2 s :=
    c.isLt.trans_le (Nat.le_pow_clog (by norm_num : 1 < 2) s)
  have hsum : (∑ k : Fin (Nat.clog 2 s), if encSymbol s c k then 2 ^ k.val else 0) = c.val := by
    unfold encSymbol
    exact hsum_bits (Nat.clog 2 s) c.val hlt
  rw [decodeSymbol_eq_of_lt _ (hsum ▸ c.isLt)]
  exact Fin.ext hsum

/-- **Lemma B.6** (`lemma:surj-khrap`, `v019a007.tex:2717-2753`):
for every $s \in \mathbb{N}$,
$\mathrm{Khr}_{H_\infty}(\mathrm{Surj}_{[2s+1], 3s+1}) \ge 2 s^2$ (and for $s \ge 1$, the exact
paper bound $(s + 1)(2s + 2) \le \mathrm{Khr}_{H_\infty}(\mathrm{Surj}_{[2s+1], 3s+1})$ holds). -/
theorem lemma_surj_khrap (s : ℕ) :
    2 * (s : ℝ) ^ 2 ≤ minEntropyKhrapchenko (surjectivity (Fin (2 * s + 1)) (3 * s + 1)) ∧
      (1 ≤ s → (s + 1 : ℝ) * (2 * s + 2) ≤
        minEntropyKhrapchenko (surjectivity (Fin (2 * s + 1)) (3 * s + 1))) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · refine ⟨?_, fun h => by omega⟩
    have hconst : IsConstant (surjectivity (Fin 1) 1) :=
      ⟨true, fun σ => by
        rw [surjectivity_eq_true_iff]
        intro c
        exact ⟨0, Subsingleton.elim (σ 0) c⟩⟩
    simp [minEntropyKhrapchenko_eq_zero_of_isConstant hconst]
  · suffices hmain : (s + 1 : ℝ) * (2 * s + 2) ≤
        minEntropyKhrapchenko (surjectivity (Fin (2 * s + 1)) (3 * s + 1)) by
      refine ⟨?_, fun _ => hmain⟩
      have : 2 * (s : ℝ) ^ 2 ≤ (s + 1 : ℝ) * (2 * s + 2) := by nlinarith
      exact this.trans hmain
    let M := 2 * s + 1
    let r := 3 * s + 1
    let InB (b : Fin r → Fin M) : Prop :=
      (Finset.univ.filter fun c => symMult b c = 0).card = 1 ∧
      (Finset.univ.filter fun c => symMult b c = 1).card = s - 1 ∧
      (Finset.univ.filter fun c => symMult b c = 2).card = s + 1
    let InA (a : Fin r → Fin M) : Prop :=
      (Finset.univ.filter fun c => symMult a c = 1).card = s + 1 ∧
      (Finset.univ.filter fun c => symMult a c = 2).card = s
    have hA_surj : ∀ a, InA a → surjectivity (Fin M) r a = true := by
      intro a ⟨h1, h2⟩
      rw [surjectivity_eq_true_iff]
      have hunion_card : ((Finset.univ.filter fun c => symMult a c = 1) ∪
          (Finset.univ.filter fun c => symMult a c = 2)).card = M := by
        rw [Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ ha1 ha2 => by omega), h1, h2]
        omega
      have hall_12 : (Finset.univ.filter fun c => symMult a c = 1) ∪
          (Finset.univ.filter fun c => symMult a c = 2) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hunion_card, M])
      intro c
      have hc_mem : c ∈ (Finset.univ.filter fun c => symMult a c = 1) ∪
          (Finset.univ.filter fun c => symMult a c = 2) := by
        rw [hall_12]; exact Finset.mem_univ c
      have hpos : 0 < symMult a c := by
        rcases Finset.mem_union.mp hc_mem with hm | hm <;>
          have := (Finset.mem_filter.mp hm).2 <;> omega
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    have hB_not_surj : ∀ b, InB b → surjectivity (Fin M) r b = false := by
      intro b ⟨h0, _, _⟩
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun c =>
        symMult b c = 0).card)
      have hmult0 : symMult b c₀ = 0 := (Finset.mem_filter.mp hc₀).2
      rw [surjectivity_eq_false_iff]
      intro hsurj
      obtain ⟨j, hj⟩ := hsurj c₀
      have : j ∈ Finset.univ.filter (fun k => b k = c₀) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have := Finset.card_pos.mpr ⟨j, this⟩
      unfold symMult at hmult0
      omega
    have hstep_B_to_A : ∀ b, InB b → ∀ (i : Fin r) (c₀ : Fin M),
        symMult b c₀ = 0 → symMult b (b i) = 2 → InA (Function.update b i c₀) := by
      intro b ⟨hb0, hb1, hb2⟩ i c₀ hc₀ hbi2
      have hc₀_ne : c₀ ≠ b i := fun h => by rw [h, hbi2] at hc₀; omega
      have hall_012 : ∀ c : Fin M, symMult b c = 0 ∨ symMult b c = 1 ∨ symMult b c = 2 := by
        have hdisj01 : Disjoint (Finset.univ.filter fun c => symMult b c = 0)
            (Finset.univ.filter fun c => symMult b c = 1) :=
          Finset.disjoint_filter.mpr fun _ _ x y => by omega
        have hdisj01_2 : Disjoint ((Finset.univ.filter fun c => symMult b c = 0) ∪
            (Finset.univ.filter fun c => symMult b c = 1))
            (Finset.univ.filter fun c => symMult b c = 2) :=
          Finset.disjoint_left.mpr fun c hc1 hc2 => by
            rcases Finset.mem_union.mp hc1 with h | h <;>
              have := (Finset.mem_filter.mp h).2 <;> have := (Finset.mem_filter.mp hc2).2 <;> omega
        have heq_u : ((Finset.univ.filter fun c => symMult b c = 0) ∪
            (Finset.univ.filter fun c => symMult b c = 1)) ∪
            (Finset.univ.filter fun c => symMult b c = 2) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
            rw [Finset.card_union_of_disjoint hdisj01_2, Finset.card_union_of_disjoint hdisj01,
              hb0, hb1, hb2]
            simp [M]; omega)
        intro c
        have hc : c ∈ ((Finset.univ.filter fun c => symMult b c = 0) ∪
            (Finset.univ.filter fun c => symMult b c = 1)) ∪
            (Finset.univ.filter fun c => symMult b c = 2) := by
          rw [heq_u]; exact Finset.mem_univ c
        rcases Finset.mem_union.mp hc with hc01 | hc2
        · rcases Finset.mem_union.mp hc01 with h | h
          · exact .inl (Finset.mem_filter.mp h).2
          · exact .inr (.inl (Finset.mem_filter.mp h).2)
        · exact .inr (.inr (Finset.mem_filter.mp hc2).2)
      have hf1 : (Finset.univ.filter fun c => symMult (Function.update b i c₀) c = 1) =
          insert c₀ (insert (b i) (Finset.univ.filter fun c => symMult b c = 1)) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          symMult_update b i hc₀_ne c]
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp [hc₀]
        · by_cases hcbi : c = b i
          · subst hcbi; simp [hcc₀, hbi2]
          · simp [hcc₀, hcbi]
      have hf2 : (Finset.univ.filter fun c => symMult (Function.update b i c₀) c = 2) =
          (Finset.univ.filter fun c => symMult b c = 2).erase (b i) := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          symMult_update b i hc₀_ne c]
        by_cases hcc₀ : c = c₀
        · subst hcc₀; simp [hc₀, hc₀_ne]
        · by_cases hcbi : c = b i
          · subst hcbi; simp [hcc₀, hbi2]
          · rcases hall_012 c with h | h | h <;> simp [hcc₀, hcbi, h]
      refine ⟨?_, ?_⟩
      · rw [hf1, Finset.card_insert_of_notMem (by simp [hc₀_ne, hc₀]),
          Finset.card_insert_of_notMem (by simp [hbi2]), hb1]
        omega
      · rw [hf2, Finset.card_erase_of_mem (by simp [hbi2]), hb2]; omega
    have hstep_A_to_B : ∀ a, InA a → ∀ (i : Fin r) (c₁ : Fin M),
        symMult a (a i) = 1 → symMult a c₁ = 1 → c₁ ≠ a i →
        let b := Function.update a i c₁
        InB b ∧ symMult b (a i) = 0 ∧ symMult b (b i) = 2 ∧ a = Function.update b i (a i) := by
      intro a ⟨ha1, ha2⟩ i c₁ hai1 hc₁1 hc₁_ne
      dsimp only
      let b := Function.update a i c₁
      have hall_12 : ∀ c : Fin M, symMult a c = 1 ∨ symMult a c = 2 := by
        have hdisj : Disjoint (Finset.univ.filter fun c => symMult a c = 1)
            (Finset.univ.filter fun c => symMult a c = 2) :=
          Finset.disjoint_filter.mpr fun _ _ x y => by omega
        have heq_u : (Finset.univ.filter fun c => symMult a c = 1) ∪
            (Finset.univ.filter fun c => symMult a c = 2) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
            rw [Finset.card_union_of_disjoint hdisj, ha1, ha2]; simp [M]; omega)
        intro c
        have hc : c ∈ (Finset.univ.filter fun c => symMult a c = 1) ∪
            (Finset.univ.filter fun c => symMult a c = 2) := by
          rw [heq_u]; exact Finset.mem_univ c
        rcases Finset.mem_union.mp hc with h | h
        · exact .inl (Finset.mem_filter.mp h).2
        · exact .inr (Finset.mem_filter.mp h).2
      have hf0 : (Finset.univ.filter fun c => symMult b c = 0) = {a i} := by
        ext c
        simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          symMult_update a i hc₁_ne c]
        by_cases hcc₁ : c = c₁
        · subst hcc₁; simp [hc₁_ne, hc₁1]
        · by_cases hcai : c = a i
          · subst hcai; simp [hcc₁, hai1]
          · rcases hall_12 c with h | h <;> simp [hcc₁, hcai, h]
      have hf1 : (Finset.univ.filter fun c => symMult b c = 1) =
          ((Finset.univ.filter fun c => symMult a c = 1).erase c₁).erase (a i) := by
        ext c
        simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          symMult_update a i hc₁_ne c]
        by_cases hcc₁ : c = c₁
        · subst hcc₁; simp [hc₁1]
        · by_cases hcai : c = a i
          · subst hcai; simp [hcc₁, hai1]
          · simp [hcc₁, hcai]
      have hf2 : (Finset.univ.filter fun c => symMult b c = 2) =
          insert c₁ (Finset.univ.filter fun c => symMult a c = 2) := by
        ext c
        simp only [b, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          symMult_update a i hc₁_ne c]
        by_cases hcc₁ : c = c₁
        · subst hcc₁; simp [hc₁1]
        · by_cases hcai : c = a i
          · subst hcai; simp [hcc₁, hai1]
          · simp [hcc₁, hcai]
      have hInB : InB b := by
        refine ⟨by rw [hf0, Finset.card_singleton], ?_, ?_⟩
        · rw [hf1, Finset.card_erase_of_mem (by simp [hc₁_ne.symm, hai1]),
            Finset.card_erase_of_mem (by simp [hc₁1]), ha1]
          omega
        · rw [hf2, Finset.card_insert_of_notMem (by simp [hc₁1]), ha2]
      have hmult_ai : symMult b (a i) = 0 := by
        simp [b, symMult_update a i hc₁_ne (a i), hc₁_ne.symm, hai1]
      have hmult_bi : symMult b (b i) = 2 := by
        have hbi_eq : b i = c₁ := Function.update_self i c₁ a
        rw [hbi_eq]
        simp [b, symMult_update a i hc₁_ne c₁, hc₁1]
      have ha_rec : a = Function.update b i (a i) := by
        funext k; by_cases hk : k = i <;> simp [b, hk]
      exact ⟨hInB, hmult_ai, hmult_bi, ha_rec⟩
    let E_surj : Finset ((Fin r → Fin M) × (Fin r → Fin M)) :=
      Finset.univ.filter fun q =>
        InA q.1 ∧ InB q.2 ∧ ∃ (i : Fin r) (c₀ : Fin M),
          symMult q.2 c₀ = 0 ∧ symMult q.2 (q.2 i) = 2 ∧ q.1 = Function.update q.2 i c₀
    let a₀ : Fin r → Fin M := fun j =>
      if h : j.val < 2 * s then ⟨j.val / 2, by omega⟩
      else ⟨s + (j.val - 2 * s), by omega⟩
    have ha₀_mult : ∀ c : Fin M,
        symMult a₀ c = if c.val < s then 2 else 1 := by
      intro c
      unfold symMult
      by_cases hcs : c.val < s
      · simp only [hcs, ↓reduceIte]
        let j₀ : Fin r := ⟨2 * c.val, by omega⟩
        let j₁ : Fin r := ⟨2 * c.val + 1, by omega⟩
        have heq_f : (Finset.univ.filter fun j : Fin r => a₀ j = c) = {j₀, j₁} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff, j₀, j₁, a₀]
          by_cases hj : j.val < 2 * s
          · simp only [hj, ↓reduceDIte]; omega
          · simp only [hj, ↓reduceDIte]; omega
        rw [heq_f, Finset.card_pair (by simp [Fin.ext_iff, j₀, j₁])]
      · simp only [hcs, ↓reduceIte]
        let j₀ : Fin r := ⟨2 * s + (c.val - s), by omega⟩
        have heq_f : (Finset.univ.filter fun j : Fin r => a₀ j = c) = {j₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, j₀, a₀]
          by_cases hj : j.val < 2 * s
          · simp only [hj, ↓reduceDIte]; omega
          · simp only [hj, ↓reduceDIte]; omega
        rw [heq_f, Finset.card_singleton]
    have ha₀_InA : InA a₀ := by
      refine ⟨?_, ?_⟩
      · let emb1 : Fin (s + 1) ↪ Fin M :=
          ⟨fun t => ⟨s + t.val, by omega⟩, fun t₁ t₂ h => Fin.ext (by
            have hv : s + t₁.val = s + t₂.val := congrArg Fin.val h; omega)⟩
        have heq : (Finset.univ.filter fun c : Fin M => symMult a₀ c = 1) =
            (Finset.univ : Finset (Fin (s + 1))).map emb1 := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha₀_mult, Finset.mem_map, emb1]
          constructor
          · intro h
            by_cases hlt : c.val < s
            · simp [hlt] at h
            · exact ⟨⟨c.val - s, by omega⟩, Fin.ext (by change s + (c.val - s) = c.val; omega)⟩
          · rintro ⟨t, rfl⟩
            change (if s + t.val < s then 2 else 1) = 1
            have hlt : ¬ (s + t.val < s) := by omega
            simp [hlt]
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      · let emb2 : Fin s ↪ Fin M :=
          ⟨fun t => ⟨t.val, by omega⟩, fun t₁ t₂ h => Fin.ext (congrArg (Fin.val : Fin M → ℕ) h)⟩
        have heq : (Finset.univ.filter fun c : Fin M => symMult a₀ c = 2) =
            (Finset.univ : Finset (Fin s)).map emb2 := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, ha₀_mult, Finset.mem_map, emb2]
          constructor
          · intro h
            by_cases hlt : c.val < s
            · exact ⟨⟨c.val, hlt⟩, Fin.ext rfl⟩
            · simp [hlt] at h
          · rintro ⟨t, rfl⟩
            change (if t.val < s then 2 else 1) = 2
            simp [t.isLt]
        rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hE_ne : E_surj.Nonempty := by
      let i_wit : Fin r := ⟨2 * s, by omega⟩
      let c_wit : Fin M := ⟨2 * s, by omega⟩
      have hai_eq : a₀ i_wit = ⟨s, by omega⟩ := by
        simp [a₀, i_wit]
      have hai1 : symMult a₀ (a₀ i_wit) = 1 := by
        rw [ha₀_mult, hai_eq]; simp
      have hc1 : symMult a₀ c_wit = 1 := by
        have hlt : ¬ c_wit.val < s := by simp [c_wit]; omega
        rw [ha₀_mult]; simp [hlt]
      have hne_c : c_wit ≠ a₀ i_wit := by
        rw [hai_eq]; simp [c_wit, Fin.ext_iff]; omega
      obtain ⟨hB_wit, hm0, hm2, hrec⟩ := hstep_A_to_B a₀ ha₀_InA i_wit c_wit hai1 hc1 hne_c
      exact ⟨(a₀, Function.update a₀ i_wit c_wit),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀_InA, hB_wit, i_wit, a₀ i_wit, hm0, hm2, hrec⟩⟩
    let μ : PMF ((Fin r → Fin M) × (Fin r → Fin M)) := uniformOfFinset E_surj hE_ne
    have hμ_khr : IsKhrapchenkoDist (surjectivity (Fin M) r) μ := by
      intro q hq
      rw [mem_support_uniformOfFinset_iff hE_ne] at hq
      obtain ⟨hqA, hqB, i, c₀, hc₀0, hbi2, hq1_eq⟩ := (Finset.mem_filter.mp hq).2
      have hne_c : c₀ ≠ q.2 i := fun h => by rw [h, hbi2] at hc₀0; omega
      exact ⟨hA_surj q.1 hqA, hB_not_surj q.2 hqB,
        hq1_eq ▸ (hammingDist_comm _ _).trans (hammingDist_update_of_ne hne_c.symm)⟩
    have hprob_E : ∀ (P : (Fin r → Fin M) × (Fin r → Fin M) → Prop) [DecidablePred P],
        probPMF μ {q | P q} = ((E_surj.filter P).card : ℝ) / (E_surj.card : ℝ) :=
      fun P _ => probPMF_uniformOfFinset hE_ne P
    have hEcard_pos : (0 : ℝ) < E_surj.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hE_ne)
    have hQ0_le : khrDistQ0 μ ≤ 1 / (2 * (s : ℝ) + 2) := by
      refine khrDistQ0_le_of_forall fun b i => ?_
      refine condProbPMF_le_of_mul_le (by positivity) ?_
      have hinter : ({q : (Fin r → Fin M) × (Fin r → Fin M) | q.1 i ≠ q.2 i} ∩
          {q | q.2 = b}) = {q | q.1 i ≠ q.2 i ∧ q.2 = b} := rfl
      rw [hinter, hprob_E (fun q => q.1 i ≠ q.2 i ∧ q.2 = b), hprob_E (fun q => q.2 = b)]
      by_cases hbB : InB b
      · obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hbB.1
        have hc₀_mem : c₀ ∈ Finset.univ.filter (fun c => symMult b c = 0) := by
          rw [hc₀]; exact Finset.mem_singleton_self c₀
        have hc₀0 : symMult b c₀ = 0 := (Finset.mem_filter.mp hc₀_mem).2
        have hc₀_uniq : ∀ c, symMult b c = 0 → c = c₀ := fun c h => by
          have hm : c ∈ Finset.univ.filter (fun c => symMult b c = 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [hc₀] at hm
          exact Finset.mem_singleton.mp hm
        have hnum_le1 : (E_surj.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
          obtain ⟨hq₁E, hdiff₁, rfl⟩ := Finset.mem_filter.mp hq₁
          obtain ⟨hq₂E, hdiff₂, hq₂b⟩ := Finset.mem_filter.mp hq₂
          obtain ⟨_, _, i₁, c₁, hc₁0, _, hq₁_eq⟩ := (Finset.mem_filter.mp hq₁E).2
          obtain ⟨_, _, i₂, c₂, hc₂0, _, hq₂_eq⟩ := (Finset.mem_filter.mp hq₂E).2
          have hc₁_eq : c₁ = c₀ := hc₀_uniq c₁ hc₁0
          have hc₂_eq : c₂ = c₀ := hc₀_uniq c₂ (hq₂b ▸ hc₂0)
          have hi₁_eq : i₁ = i := by_contra fun hne => hdiff₁ (by simp [hq₁_eq, Ne.symm hne])
          have hi₂_eq : i₂ = i := by_contra fun hne => hdiff₂ (by simp [hq₂_eq, Ne.symm hne])
          subst hc₁_eq hc₂_eq hi₁_eq hi₂_eq
          exact Prod.ext (by rw [hq₁_eq, hq₂_eq, hq₂b]) hq₂b.symm
        let J₂ := Finset.univ.filter fun j : Fin r => symMult b (b j) = 2
        have hJ₂_card : J₂.card = 2 * s + 2 := by
          have hsum := sum_symMult_filter b (fun c => symMult b c = 2)
          have hconst : ∑ c ∈ Finset.univ.filter (fun c => symMult b c = 2), symMult b c =
              (Finset.univ.filter fun c => symMult b c = 2).card * 2 := by
            refine (Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2).trans ?_
            simp
          dsimp only [J₂]; rw [hsum, hconst, hbB.2.2]; omega
        have hden_ge : 2 * s + 2 ≤ (E_surj.filter fun q => q.2 = b).card := by
          rw [← hJ₂_card]
          refine Finset.card_le_card_of_injOn (fun j => (Function.update b j c₀, b))
            (fun j hj => ?_) (fun j₁ hj₁ j₂ _ heq => ?_)
          · have hbj2 : symMult b (b j) = 2 := (Finset.mem_filter.mp hj).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              hstep_B_to_A b hbB j c₀ hc₀0 hbj2, hbB, j, c₀, hc₀0, hbj2, rfl⟩, rfl⟩
          · by_contra hne
            have h1 := congrFun (Prod.mk.inj heq).1 j₁
            simp only [Function.update_self, Function.update_of_ne hne] at h1
            have hbj2 : symMult b (b j₁) = 2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)).2
            rw [← h1, hc₀0] at hbj2; omega
        rw [div_eq_mul_inv, div_eq_mul_inv (a := ((E_surj.filter fun q => q.2 = b).card : ℝ)),
          ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hEcard_pos.le)
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        have hc1 : ((E_surj.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b).card : ℝ) ≤ 1 := by
          exact_mod_cast hnum_le1
        have hc2 : 2 * (s : ℝ) + 2 ≤ (E_surj.filter fun q => q.2 = b).card := by
          exact_mod_cast hden_ge
        nlinarith
      · have h0L : (E_surj.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = b) = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hqE _ hqb; exact hbB (hqb ▸ (Finset.mem_filter.mp hqE).2.2.1)
        rw [h0L, Finset.card_empty, Nat.cast_zero, zero_div]
        exact mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hQ1_le : khrDistQ1 μ ≤ 1 / ((s : ℝ) + 1) := by
      refine khrDistQ1_le_of_forall fun a i => ?_
      refine condProbPMF_le_of_mul_le (by positivity) ?_
      have hinter : ({q : (Fin r → Fin M) × (Fin r → Fin M) | q.1 i ≠ q.2 i} ∩
          {q | q.1 = a}) = {q | q.1 i ≠ q.2 i ∧ q.1 = a} := rfl
      rw [hinter, hprob_E (fun q => q.1 i ≠ q.2 i ∧ q.1 = a), hprob_E (fun q => q.1 = a)]
      by_cases haA : InA a
      · let C₁ := Finset.univ.filter fun c : Fin M => symMult a c = 1
        have hC₁_card : C₁.card = s + 1 := haA.1
        have hnum_le_s : (E_surj.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a).card ≤ s := by
          by_cases hai1 : a i ∈ C₁
          · have hsub_img : (E_surj.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a) ⊆
                (C₁.erase (a i)).image (fun c₁ => (a, Function.update a i c₁)) := by
              intro q hq
              obtain ⟨hqE, hdiff, rfl⟩ := Finset.mem_filter.mp hq
              obtain ⟨_, hqB, i', c₀, hc₀0, hbi2, ha_eq⟩ := (Finset.mem_filter.mp hqE).2
              have hi' : i' = i := by_contra fun hne => hdiff (by simp [ha_eq, Ne.symm hne])
              subst i'
              have hai_c₀ : q.1 i = c₀ := by rw [ha_eq]; simp
              subst hai_c₀
              have hne_c : q.1 i ≠ q.2 i := hdiff
              have hm_bi : symMult q.1 (q.2 i) = 1 := by
                rw [ha_eq, symMult_update q.2 i hne_c (q.2 i)]
                simp [hne_c.symm, hbi2]
              have hb_eq : q.2 = Function.update q.1 i (q.2 i) := by
                funext k; by_cases hk : k = i
                · subst hk; simp
                · rw [ha_eq, Function.update_of_ne hk, Function.update_of_ne hk]
              exact Finset.mem_image.mpr ⟨q.2 i,
                Finset.mem_erase.mpr ⟨hne_c.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_bi⟩⟩,
                Prod.ext rfl hb_eq.symm⟩
            calc (E_surj.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a).card
                ≤ ((C₁.erase (a i)).image (fun c₁ => (a, Function.update a i c₁))).card :=
                  Finset.card_le_card hsub_img
              _ ≤ (C₁.erase (a i)).card := Finset.card_image_le
              _ = s := by rw [Finset.card_erase_of_mem hai1, hC₁_card]; omega
          · have hemp : (E_surj.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a) = ∅ := by
              ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
              intro hqE hdiff hqa
              subst hqa
              obtain ⟨_, _, i', c₀, hc₀0, hbi2, ha_eq⟩ := (Finset.mem_filter.mp hqE).2
              have hi' : i' = i := by_contra fun hne => hdiff (by simp [ha_eq, Ne.symm hne])
              subst i'
              have hc₀_ne : c₀ ≠ q.2 i := fun h => by rw [h, hbi2] at hc₀0; omega
              have hm1 : symMult q.1 (q.1 i) = 1 := by
                have hai_c₀ : q.1 i = c₀ := by rw [ha_eq]; simp
                rw [hai_c₀, ha_eq, symMult_update q.2 i hc₀_ne c₀]; simp [hc₀0]
              exact hai1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩)
            rw [hemp, Finset.card_empty]; omega
        let J₁ := Finset.univ.filter fun j : Fin r => symMult a (a j) = 1
        have hJ₁_card : J₁.card = s + 1 := by
          have hsum := sum_symMult_filter a (fun c => symMult a c = 1)
          have hconst : ∑ c ∈ Finset.univ.filter (fun c => symMult a c = 1), symMult a c =
              (Finset.univ.filter fun c => symMult a c = 1).card := by
            refine (Finset.sum_congr rfl fun c hc => (Finset.mem_filter.mp hc).2).trans ?_
            simp
          dsimp only [J₁]; rw [hsum, hconst, haA.1]
        let P_pairs := (J₁ ×ˢ C₁).filter fun p => p.2 ≠ a p.1
        have hP_card : P_pairs.card = (s + 1) * s := by
          have hbi : P_pairs = J₁.biUnion fun j =>
              (C₁.erase (a j)).map ⟨fun c₁ => (j, c₁), fun _ _ h => (Prod.mk.inj h).2⟩ := by
            ext ⟨j, c₁⟩
            simp only [P_pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
              Finset.mem_map, Finset.mem_erase]
            exact ⟨fun ⟨⟨hj, hc₁⟩, hne⟩ => ⟨j, hj, c₁, ⟨hne, hc₁⟩, rfl⟩,
              fun ⟨j', hj', c₁', ⟨hne, hc₁'⟩, hp⟩ => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; exact ⟨⟨hj', hc₁'⟩, hne⟩⟩
          rw [hbi, Finset.card_biUnion]
          · have hterm : ∀ j ∈ J₁,
                ((C₁.erase (a j)).map ⟨fun c₁ => (j, c₁), fun _ _ h => (Prod.mk.inj h).2⟩).card =
                  s := by
              intro j hj
              have hajC : a j ∈ C₁ :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
              rw [Finset.card_map, Finset.card_erase_of_mem hajC, hC₁_card]; omega
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, hJ₁_card, smul_eq_mul]
          · intro j₁ _ j₂ _ hne
            refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
            simp only [Finset.mem_map] at hp1 hp2
            obtain ⟨_, -, rfl⟩ := hp1; obtain ⟨_, -, hp⟩ := hp2
            exact (Prod.mk.inj hp).1.symm
        have hden_ge : (s + 1) * s ≤ (E_surj.filter fun q => q.1 = a).card := by
          rw [← hP_card]
          refine Finset.card_le_card_of_injOn (fun p => (a, Function.update a p.1 p.2))
            (fun ⟨j, c₁⟩ hp => ?_) (fun ⟨j₁, c₁⟩ hp₁ ⟨j₂, c₂⟩ _ heq => ?_)
          · have hp' : (j ∈ J₁ ∧ c₁ ∈ C₁) ∧ c₁ ≠ a j := by simpa [P_pairs] using hp
            obtain ⟨⟨hjJ, hc₁C⟩, hne_c⟩ := hp'
            obtain ⟨hB', hm0, hm2, hrec⟩ := hstep_A_to_B a haA j c₁
              (Finset.mem_filter.mp hjJ).2 (Finset.mem_filter.mp hc₁C).2 hne_c
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              haA, hB', j, a j, hm0, hm2, hrec⟩, rfl⟩
          · have h1 : (j₁ ∈ J₁ ∧ c₁ ∈ C₁) ∧ c₁ ≠ a j₁ := by
              simpa [P_pairs] using Finset.mem_coe.mp hp₁
            have hb_eq : Function.update a j₁ c₁ = Function.update a j₂ c₂ := (Prod.mk.inj heq).2
            have hj_eq : j₁ = j₂ := by
              by_contra hne_j
              have := congrFun hb_eq j₁
              simp only [Function.update_self, Function.update_of_ne hne_j] at this
              exact h1.2 this
            subst hj_eq
            have hc_eq : c₁ = c₂ := by
              have := congrFun hb_eq j₁
              simpa using this
            exact Prod.ext rfl hc_eq
        rw [div_eq_mul_inv, div_eq_mul_inv (a := ((E_surj.filter fun q => q.1 = a).card : ℝ)),
          ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hEcard_pos.le)
        rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        have hc1 : ((E_surj.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a).card : ℝ) ≤ s := by
          exact_mod_cast hnum_le_s
        have hc2 : ((s : ℝ) + 1) * s ≤ (E_surj.filter fun q => q.1 = a).card := by
          exact_mod_cast hden_ge
        have hs_nn : (0 : ℝ) ≤ (s : ℝ) + 1 := by positivity
        nlinarith
      · have h0L : (E_surj.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = a) = ∅ := by
          ext q; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
          intro hqE _ hqa; exact haA (hqa ▸ (Finset.mem_filter.mp hqE).2.1)
        rw [h0L, Finset.card_empty, Nat.cast_zero, zero_div]
        exact mul_nonneg (by positivity) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    refine (?_ : (s + 1 : ℝ) * (2 * s + 2) ≤ khrDistVal μ).trans (le_minEntropyKhrapchenko hμ_khr)
    obtain ⟨hq0_ge, -, hq1_ge, -⟩ := one_div_le_khrDistQ0_and_Q1 hμ_khr
    have hnr_pos : (0 : ℝ) < r := by dsimp [r]; positivity
    have hq0_pos : 0 < khrDistQ0 μ := lt_of_lt_of_le (by positivity) hq0_ge
    have hq1_pos : 0 < khrDistQ1 μ := lt_of_lt_of_le (by positivity) hq1_ge
    have h1 : (s : ℝ) + 1 ≤ 1 / khrDistQ1 μ := by
      simpa using one_div_le_one_div_of_le hq1_pos hQ1_le
    have h0 : 2 * (s : ℝ) + 2 ≤ 1 / khrDistQ0 μ := by
      simpa using one_div_le_one_div_of_le hq0_pos hQ0_le
    rw [khrDistVal_eq]
    exact mul_le_mul h1 h0 (by positivity) (by positivity)

end Papers.arxiv_2012_02210
