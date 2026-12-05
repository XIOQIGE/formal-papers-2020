module

/- Source paper attribution (adapted work):
Will Boultinghouse, Jane Long, Olena Kozhushkina, and Justin Trulen,
"2-Adic Valuations of Quadratic Sequences", arXiv:2012.10332 (2020-12-18;
Journal of Integer Sequences 24 (2021), 22), https://arxiv.org/abs/2012.10332.
Copyright (c) 2020 The authors. Licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2012_10332.Defs

/-!
# 2-Adic Valuations of Quadratic Sequences: Infinite Trees and Unbounded Cases

Formalization of Section 3 of Boultinghouse, Long, Kozhushkina, and Trulen (arXiv:2012.10332),
establishing the bijection between infinite branches of the $2$-adic valuation tree and roots of
$a X^2 + b X + c$ in $\mathbb{Z}_2$, the two trivial constant-zero parity cases of Theorem 1, and
the exact tree structure, branch count, and strict unboundedness for all four unbounded cases
(Cases 2, 3(a), 3(b), and 4 of Theorem 1).

## Main declarations

- Infinite branches and $\mathbb{Z}_2$ roots:
  `isInfiniteBranch_iff_exists_root`,
  `infiniteBranchEquivRoots`,
  `infiniteBranchEquivRoots_symm_apply`,
  `infiniteBranchEquivRoots_apply_appr`.
- Trivial constant-zero cases (Theorem 1 Cases 1 and 5):
  `quadValSeq_eq_zero_of_even_even_odd`,
  `quadValSeq_eq_zero_of_odd_odd_odd`.
- Proposition 1 (`\label{InfCase1}`, $a$ even, $b$ odd; Theorem 1 Case 2):
  `infCase1_level_structure`,
  `infCase1_existsUnique_infiniteBranch`,
  `infCase1_unbounded`.
- Proposition 2 (`\label{InfCase2}`, $a, b$ odd, $c$ even; Theorem 1 Case 4):
  `infCase2_level_one`,
  `infCase2_level_structure`,
  `infCase2_two_infiniteBranches`,
  `infCase2_unbounded`,
  `erratum_infCase2_counterexample`.
- Proposition 3 (`\label{InfSpecThm}`, $a$ odd, $b$ even, $b^2 - 4ac = 4^\ell \Delta$,
  $\Delta \equiv 1 \pmod{8}$; Theorem 1 Case 3(b)):
  `infSpecThm_two_roots`,
  `infSpecThm_two_infiniteBranches`,
  `infSpecThm_unbounded`.
- Corollary 4 (`\label{InfSpecCor}`, $a$ odd, $b$ even, $b^2 - 4ac = 0$; Theorem 1 Case 3(a)):
  `infSpecCor_unique_root`,
  `infSpecCor_unique_infiniteBranch`,
  `infSpecCor_unbounded`.

## Source correspondence

- `arxiv3.tex` (Section 1 Theorem 1 and Section 3, lines 123–138,
  252–340):
  - Theorem 1 Cases 1 and 5 (`lines 125, 135, 172`): `quadValSeq_eq_zero_of_even_even_odd`,
    `quadValSeq_eq_zero_of_odd_odd_odd`.
  - Section 3 root–branch correspondence (`line 254`): `isInfiniteBranch_iff_exists_root`,
    `infiniteBranchEquivRoots`.
  - Proposition `\label{InfCase1}` (`lines 268–284`, Theorem 1 Case 2): `infCase1_level_structure`,
    `infCase1_existsUnique_infiniteBranch`, `infCase1_unbounded`.
  - Proposition `\label{InfCase2}` (`lines 286–304`, Theorem 1 Case 4): `infCase2_level_one`,
    `infCase2_level_structure`, `infCase2_two_infiniteBranches`, `infCase2_unbounded`,
    `erratum_infCase2_counterexample`.
  - Proposition `\label{InfSpecThm}` (`lines 308–321`, Theorem 1 Case 3(b)):
    `infSpecThm_two_roots`, `infSpecThm_two_infiniteBranches`, `infSpecThm_unbounded`.
  - Corollary `\label{InfSpecCor}` (`lines 323–329`, Theorem 1 Case 3(a)):
    `infSpecCor_unique_root`, `infSpecCor_unique_infiniteBranch`, `infSpecCor_unbounded`.

## Formalization Notes

- In Proposition `\label{InfCase2}` (`arxiv3.tex`, line 287) and the following Remark (line 334),
  the valuation of a terminating node at level $i$ is stated as $i$ (and the Remark states that
  level $i \ge 1$ has two terminating nodes of valuation $i$). In fact, as the paper's own proof
  (lines 297–300) demonstrates, level $1$ has no terminating nodes
  (`terminalTreeNodes a b c 1 = ∅`), and for every level $i \ge 2$ the two terminating nodes have
  valuation $i - 1$. Both the
  corrected theorem (`infCase2_level_one`, `infCase2_level_structure`,
  `infCase2_two_infiniteBranches`) and an explicit counterexample $f(n) = n^2 + n + 2$
  (`erratum_infCase2_counterexample`) are proved below.
- In the proof of Proposition `\label{InfCase2}` (`arxiv3.tex`, line 300), $a + b + c$ is written
  as $2(r + k + p)$ instead of $2(r + k + p + 1)$ (the next sentence uses $r + k + p + 1$).
- In the proof of Proposition `\label{InfSpecThm}` (`arxiv3.tex`, line 313), the discriminant is
  printed as $4k^2 - ac = 2^{2\ell}\Delta$ instead of $4k^2 - 4ac = 2^{2\ell}\Delta$ (corrected in
  line 320).
-/

public section

open Polynomial PaperLib

namespace Papers.arxiv_2012_10332

section BranchRootCorrespondence

private lemma quadPoly_padic_dist (a b c : ℤ) (x y : ℤ_[2]) :
    ‖(quadPoly a b c).aeval x - (quadPoly a b c).aeval y‖ ≤ ‖x - y‖ := by
  have hfac : (quadPoly a b c).aeval x - (quadPoly a b c).aeval y =
      (x - y) * ((a : ℤ_[2]) * (x + y) + (b : ℤ_[2])) := by
    rw [quadPoly_aeval_padicInt, quadPoly_aeval_padicInt]
    ring
  rw [hfac]
  calc
    ‖(x - y) * ((a : ℤ_[2]) * (x + y) + (b : ℤ_[2]))‖
        ≤ ‖x - y‖ * ‖(a : ℤ_[2]) * (x + y) + (b : ℤ_[2])‖ := norm_mul_le _ _
    _ ≤ ‖x - y‖ * 1 := mul_le_mul_of_nonneg_left (PadicInt.norm_le_one _) (norm_nonneg _)
    _ = ‖x - y‖ := mul_one _

private lemma exists_root_of_isInfiniteBranch {a b c : ℤ} {br : ℕ → ℕ}
    (hbr : IsInfiniteBranch a b c br) :
    ∃ ξ : ℤ_[2], (quadPoly a b c).aeval ξ = 0 ∧ ∀ i : ℕ, br i = ξ.appr i := by
  obtain ⟨ξ, hξ_appr, -⟩ := isInfiniteBranch_eq_appr_of_limit hbr
  refine ⟨ξ, ?_, hξ_appr⟩
  by_contra hne
  set P := quadPoly a b c
  set M := (P.aeval ξ).valuation
  have hval_ξ : PadicInt.enatVal (P.aeval ξ) = (M : ℕ∞) := PadicInt.enatVal_of_ne_zero hne
  have hterm : isTerminalNode a b c (M + 1) (br (M + 1)) := by
    refine (isTerminalNode_iff a b c (M + 1) (br (M + 1))).mpr ⟨(M : ℕ∞), fun q ↦ ?_⟩
    rw [quadValSeq_eq_enatVal_aeval]
    set n : ℕ := 2 ^ (M + 1) * q + br (M + 1)
    have hclose_appr : ‖(ξ.appr (M + 1) : ℤ_[2]) - ξ‖ ≤ ((2 : ℕ) : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
      rw [norm_sub_rev, PadicInt.norm_le_pow_iff_mem_span_pow]
      exact PadicInt.appr_spec (M + 1) ξ
    have hclose_n : ‖(n : ℤ_[2]) - ξ‖ ≤ ((2 : ℕ) : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) := by
      have hsplit : (n : ℤ_[2]) - ξ =
          ((ξ.appr (M + 1) : ℤ_[2]) - ξ) +
            (q : ℤ_[2]) * ((2 : ℕ) : ℤ_[2]) ^ (M + 1) := by
        simp only [n, hξ_appr (M + 1)]
        push_cast
        ring
      rw [hsplit]
      refine (PadicInt.nonarchimedean _ _).trans (max_le hclose_appr ?_)
      rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
      exact dvd_mul_left _ _
    have hdiff_norm : ‖P.aeval (n : ℤ_[2]) - P.aeval ξ‖ ≤
        ((2 : ℕ) : ℝ) ^ (-((M + 1 : ℕ) : ℤ)) :=
      (quadPoly_padic_dist a b c (n : ℤ_[2]) ξ).trans hclose_n
    have hdiff_val : ((M + 1 : ℕ) : ℕ∞) ≤ PadicInt.enatVal (P.aeval (n : ℤ_[2]) - P.aeval ξ) :=
      (PadicInt.le_enatVal_iff_norm_le _ (M + 1)).mpr hdiff_norm
    have hlt : PadicInt.enatVal (P.aeval ξ) <
        PadicInt.enatVal (P.aeval (n : ℤ_[2]) - P.aeval ξ) := by
      rw [hval_ξ]
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self M) hdiff_val
    have hsum : P.aeval (n : ℤ_[2]) = P.aeval ξ + (P.aeval (n : ℤ_[2]) - P.aeval ξ) := by ring
    rw [hsum, PadicInt.enatVal_add_eq_min_of_ne hlt.ne, min_eq_left hlt.le, hval_ξ]
  exact (isInfiniteBranch_iff_modEq.mp hbr).2.2 (M + 1) hterm

private lemma strictlyUnbounded_of_root {a b c : ℤ} (hP : quadPoly a b c ≠ 0)
    {ξ : ℤ_[2]} (hξ : (quadPoly a b c).aeval ξ = 0) :
    IsStrictlyUnboundedValSeq a b c ∧ IsUnboundedValSeq (quadValSeq a b c) := by
  have hstrict : IsStrictlyUnboundedValSeq a b c := by
    rw [isStrictlyUnboundedValSeq_iff]
    intro M
    obtain ⟨n, hne, hle, -⟩ := Polynomial.exists_le_padicValSeq_of_root hP hξ M
    rw [← quadEval_eq_eval] at hne hle
    exact ⟨n, hne, hle⟩
  exact ⟨hstrict, hstrict.isUnboundedValSeq⟩

/-- For $a \neq 0$, a sequence `br : ℕ → ℕ` is an infinite branch of the $2$-adic valuation tree
of $a n^2 + b n + c$ if and only if it is the canonical truncation sequence `ξ.appr` of a root
$\xi \in \mathbb{Z}_2$ of `quadPoly a b c`. -/
theorem isInfiniteBranch_iff_exists_root {a b c : ℤ} (ha : a ≠ 0) {br : ℕ → ℕ} :
    IsInfiniteBranch a b c br ↔
      ∃ ξ : ℤ_[2], (quadPoly a b c).aeval ξ = 0 ∧ ∀ i : ℕ, br i = ξ.appr i := by
  constructor
  · exact exists_root_of_isInfiniteBranch
  · rintro ⟨ξ, hξ, hbr_eq⟩
    have hfun : br = ξ.appr := funext hbr_eq
    rw [hfun]
    refine isInfiniteBranch_appr_of_not_isTerminal fun i ht ↦ ?_
    obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c i (ξ.appr i)).mp ht
    have hv_ne_top : v ≠ ⊤ := isTerminalNode_val_ne_top ha hv
    set B := v.toNat
    set M := max i (B + 1)
    have hiM : i ≤ M := le_max_left i (B + 1)
    have hBM : B + 1 ≤ M := le_max_right i (B + 1)
    have hmod : ξ.appr M ≡ ξ.appr i [MOD 2 ^ i] := PadicInt.appr_modEq ξ hiM
    have hrem : ξ.appr M % 2 ^ i = ξ.appr i := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt (ξ.appr_lt i)] at hmod
      exact hmod
    have hdecomp : 2 ^ i * (ξ.appr M / 2 ^ i) + ξ.appr i = ξ.appr M := by
      have hdiv := Nat.div_add_mod (ξ.appr M) (2 ^ i)
      omega
    have hval_eq : quadValSeq a b c (ξ.appr M) = (B : ℕ∞) := by
      rw [← hdecomp, hv (ξ.appr M / 2 ^ i), ENat.natCast_toNat hv_ne_top]
    have hclose : ‖(ξ.appr M : ℤ_[2]) - ξ‖ ≤ ((2 : ℕ) : ℝ) ^ (-(M : ℤ)) := by
      rw [norm_sub_rev, PadicInt.norm_le_pow_iff_mem_span_pow]
      exact PadicInt.appr_spec M ξ
    have hnorm_eval : ‖(quadPoly a b c).aeval (ξ.appr M : ℤ_[2])‖ ≤
        ((2 : ℕ) : ℝ) ^ (-(M : ℤ)) := by
      have hlip := quadPoly_padic_dist a b c (ξ.appr M : ℤ_[2]) ξ
      rw [hξ, sub_zero] at hlip
      exact hlip.trans hclose
    have hM_le : (M : ℕ∞) ≤ quadValSeq a b c (ξ.appr M) := by
      rw [quadValSeq_eq_enatVal_aeval, PadicInt.le_enatVal_iff_norm_le]
      exact hnorm_eval
    rw [hval_eq] at hM_le
    have hle_nat : M ≤ B := by exact_mod_cast hM_le
    omega

/-- For $a \neq 0$, explicit bijection between infinite branches of the $2$-adic valuation tree
of $a n^2 + b n + c$ and roots of `quadPoly a b c` in $\mathbb{Z}_2$. -/
noncomputable def infiniteBranchEquivRoots {a b c : ℤ} (ha : a ≠ 0) :
    {br : ℕ → ℕ // IsInfiniteBranch a b c br} ≃
      {ξ : ℤ_[2] // (quadPoly a b c).aeval ξ = 0} where
  toFun br :=
    let h := (isInfiniteBranch_iff_exists_root ha).mp br.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  invFun ξ :=
    ⟨fun i ↦ ξ.1.appr i,
      (isInfiniteBranch_iff_exists_root ha).mpr ⟨ξ.1, ξ.2, fun _ ↦ rfl⟩⟩
  left_inv br := by
    apply Subtype.ext
    funext i
    exact ((Classical.choose_spec ((isInfiniteBranch_iff_exists_root ha).mp br.2)).2 i).symm
  right_inv ξ := by
    apply Subtype.ext
    have hspec := Classical.choose_spec
      ((isInfiniteBranch_iff_exists_root ha).mp
        ((isInfiniteBranch_iff_exists_root ha).mpr ⟨ξ.1, ξ.2, fun _ ↦ rfl⟩))
    apply PadicInt.ext_of_toZModPow.mp
    intro i
    rw [PadicInt.toZModPow_eq_natCast_appr, PadicInt.toZModPow_eq_natCast_appr, ← hspec.2 i]

/-- The inverse of `infiniteBranchEquivRoots` maps a root $\xi \in \mathbb{Z}_2$ to its canonical
truncation sequence `fun i ↦ ξ.1.appr i`. -/
@[simp]
theorem infiniteBranchEquivRoots_symm_apply {a b c : ℤ} (ha : a ≠ 0)
    (ξ : {ξ : ℤ_[2] // (quadPoly a b c).aeval ξ = 0}) :
    ((infiniteBranchEquivRoots ha).symm ξ).1 = fun i ↦ ξ.1.appr i := by
  rw [infiniteBranchEquivRoots]
  rfl

/-- The $i$-th canonical truncation of the root assigned to an infinite branch `br` equals `br i`.
-/
@[simp]
theorem infiniteBranchEquivRoots_apply_appr {a b c : ℤ} (ha : a ≠ 0)
    (br : {br : ℕ → ℕ // IsInfiniteBranch a b c br}) (i : ℕ) :
    (infiniteBranchEquivRoots ha br).1.appr i = br.1 i := by
  rw [infiniteBranchEquivRoots]
  exact ((Classical.choose_spec ((isInfiniteBranch_iff_exists_root ha).mp br.2)).2 i).symm

end BranchRootCorrespondence

section ConstantZeroCases

/-- If $a$ and $b$ are even and $c$ is odd, then $\nu_2(a n^2 + b n + c) = 0$
for all $n \in \mathbb{N}$. -/
theorem quadValSeq_eq_zero_of_even_even_odd {a b c : ℤ}
    (ha : Even a) (hb : Even b) (hc : Odd c) (n : ℕ) :
    quadValSeq a b c n = 0 := by
  refine quadValSeq_eq_zero_of_odd ?_
  rcases ha with ⟨k, rfl⟩
  rcases hb with ⟨m, rfl⟩
  rcases hc with ⟨r, rfl⟩
  refine ⟨k * (n : ℤ) ^ 2 + m * (n : ℤ) + r, ?_⟩
  rw [quadEval_apply]
  ring

/-- If $a$, $b$, and $c$ are all odd, then $\nu_2(a n^2 + b n + c) = 0$ for all
$n \in \mathbb{N}$. -/
theorem quadValSeq_eq_zero_of_odd_odd_odd {a b c : ℤ}
    (ha : Odd a) (hb : Odd b) (hc : Odd c) (n : ℕ) :
    quadValSeq a b c n = 0 := by
  refine quadValSeq_eq_zero_of_odd ?_
  rcases ha with ⟨r, rfl⟩
  rcases hb with ⟨k, rfl⟩
  rcases hc with ⟨m, rfl⟩
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · refine ⟨(2 * r + 1) * (2 * (q : ℤ) ^ 2) + (2 * k + 1) * (q : ℤ) + m, ?_⟩
    rw [quadEval_apply]
    push_cast
    ring
  · refine ⟨(2 * r + 1) * (2 * (q : ℤ) ^ 2 + 2 * (q : ℤ)) +
      (2 * k + 1) * (q : ℤ) + r + k + m + 1, ?_⟩
    rw [quadEval_apply]
    push_cast
    ring

end ConstantZeroCases

section OddBSplitting

private lemma le_quadValSeq_of_two_pow_dvd {a b c : ℤ} {i n : ℕ}
    (h : (2 : ℤ) ^ i ∣ quadEval a b c (n : ℤ)) :
    (i : ℕ∞) ≤ quadValSeq a b c n := by
  rw [quadValSeq_eq_enatVal_eval, PadicInt.le_enatVal_iff_pow_dvd]
  exact (PadicInt.pow_p_dvd_int_iff (p := 2) i (quadEval a b c (n : ℤ))).mpr (by simpa using h)

private lemma two_pow_dvd_of_le_quadValSeq {a b c : ℤ} {i n : ℕ}
    (h : (i : ℕ∞) ≤ quadValSeq a b c n) :
    (2 : ℤ) ^ i ∣ quadEval a b c (n : ℤ) := by
  rw [quadValSeq_eq_enatVal_eval, PadicInt.le_enatVal_iff_pow_dvd] at h
  simpa using (PadicInt.pow_p_dvd_int_iff (p := 2) i (quadEval a b c (n : ℤ))).mp h

private lemma quadValSeq_eq_of_two_pow_mul_odd {a b c u : ℤ} {i n : ℕ} (hu : Odd u)
    (heq : quadEval a b c (n : ℤ) = 2 ^ i * u) :
    quadValSeq a b c n = (i : ℕ∞) := by
  rw [quadValSeq_eq_enatVal_eval, heq, mul_comm, enatVal_odd_mul hu, Int.cast_pow,
    Int.cast_ofNat, PadicInt.enatVal_pow]
  have hp2 : PadicInt.enatVal (2 : ℤ_[2]) = 1 := by
    simpa only [Nat.cast_ofNat] using PadicInt.enatVal_p (p := 2)
  rw [hp2, mul_one]

private lemma two_pow_succ_dvd_mul_two_pow_two_mul {a : ℤ} {i : ℕ} (hi : 1 ≤ i) :
    (2 : ℤ) ^ (i + 1) ∣ a * (2 : ℤ) ^ (2 * i) :=
  dvd_mul_of_dvd_right (pow_dvd_pow (2 : ℤ) (by omega)) a

private lemma odd_b_step_children {a b c : ℤ} {i r : ℕ} (hb : Odd b)
    (h2i : (2 : ℤ) ^ (i + 1) ∣ a * (2 : ℤ) ^ (2 * i))
    (hdvd : (2 : ℤ) ^ i ∣ quadEval a b c (r : ℤ)) :
    ((∀ q : ℕ, ((i + 1 : ℕ) : ℕ∞) ≤ quadValSeq a b c (2 ^ (i + 1) * q + r)) ∧
      (∀ q : ℕ, quadValSeq a b c (2 ^ (i + 1) * q + (r + 2 ^ i)) = (i : ℕ∞))) ∨
    ((∀ q : ℕ, ((i + 1 : ℕ) : ℕ∞) ≤ quadValSeq a b c (2 ^ (i + 1) * q + (r + 2 ^ i))) ∧
      (∀ q : ℕ, quadValSeq a b c (2 ^ (i + 1) * q + r) = (i : ℕ∞))) := by
  obtain ⟨β, hβ⟩ := hdvd
  obtain ⟨m, hm⟩ := h2i
  obtain ⟨kb, hkb⟩ := hb
  have hr : a * (r : ℤ) ^ 2 + b * (r : ℤ) + c = 2 ^ i * β := by
    rwa [quadEval_apply] at hβ
  have hm' : a * ((2 : ℤ) ^ i) ^ 2 = 2 ^ i * 2 * m := by
    have hpow2 : ((2 : ℤ) ^ i) ^ 2 = (2 : ℤ) ^ (2 * i) := by
      rw [← pow_mul, mul_comm]
    rw [hpow2, hm, pow_succ]
  have hleft (q : ℕ) :
      quadEval a b c ((2 ^ (i + 1) * q + r : ℕ) : ℤ) =
        2 ^ i * (β + 2 * ((q : ℤ) * (2 * a * (r : ℤ) + b) +
          (2 : ℤ) ^ (i + 1) * a * (q : ℤ) ^ 2)) := by
    rw [quadEval_apply]
    push_cast
    rw [pow_succ]
    linear_combination hr
  have hright (q : ℕ) :
      quadEval a b c ((2 ^ (i + 1) * q + (r + 2 ^ i) : ℕ) : ℤ) =
        2 ^ i * (β + (2 * a * (r : ℤ) + b) +
          2 * (m + (q : ℤ) * (2 * a * ((r : ℤ) + 2 ^ i) + b) +
            (2 : ℤ) ^ (i + 1) * a * (q : ℤ) ^ 2)) := by
    rw [quadEval_apply]
    push_cast
    rw [pow_succ]
    linear_combination hr + hm'
  rcases Int.even_or_odd β with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · left
    refine ⟨fun q ↦ le_quadValSeq_of_two_pow_dvd ?_, fun q ↦ ?_⟩
    · refine ⟨t + ((q : ℤ) * (2 * a * (r : ℤ) + b) +
        (2 : ℤ) ^ (i + 1) * a * (q : ℤ) ^ 2), ?_⟩
      rw [hleft q, pow_succ]
      ring
    · refine quadValSeq_eq_of_two_pow_mul_odd
        (u := t + t + (2 * a * (r : ℤ) + b) +
          2 * (m + (q : ℤ) * (2 * a * ((r : ℤ) + 2 ^ i) + b) +
            (2 : ℤ) ^ (i + 1) * a * (q : ℤ) ^ 2)) ?_ (hright q)
      refine ⟨t + a * (r : ℤ) + kb +
        (m + (q : ℤ) * (2 * a * ((r : ℤ) + 2 ^ i) + b) +
          (2 : ℤ) ^ (i + 1) * a * (q : ℤ) ^ 2), ?_⟩
      rw [hkb]
      ring
  · right
    refine ⟨fun q ↦ le_quadValSeq_of_two_pow_dvd ?_, fun q ↦ ?_⟩
    · refine ⟨t + a * (r : ℤ) + kb + 1 +
        (m + (q : ℤ) * (2 * a * ((r : ℤ) + 2 ^ i) + b) +
          (2 : ℤ) ^ (i + 1) * a * (q : ℤ) ^ 2), ?_⟩
      rw [hright q, hkb, pow_succ]
      ring
    · refine quadValSeq_eq_of_two_pow_mul_odd
        (u := 2 * t + 1 + 2 * ((q : ℤ) * (2 * a * (r : ℤ) + b) +
          (2 : ℤ) ^ (i + 1) * a * (q : ℤ) ^ 2)) ?_ (hleft q)
      refine ⟨t + ((q : ℤ) * (2 * a * (r : ℤ) + b) +
        (2 : ℤ) ^ (i + 1) * a * (q : ℤ) ^ 2), ?_⟩
      ring

private lemma not_isTerminalNode_of_odd_b_dvd {a b c : ℤ} {i r : ℕ} (hb : Odd b)
    (h2i : (2 : ℤ) ^ (i + 1) ∣ a * (2 : ℤ) ^ (2 * i))
    (hdvd : (2 : ℤ) ^ i ∣ quadEval a b c (r : ℤ)) :
    ¬ isTerminalNode a b c i r := by
  intro ht
  obtain ⟨v, hv⟩ := (isTerminalNode_iff a b c i r).mp ht
  have hv0 : quadValSeq a b c r = v := by
    have h0 := hv 0
    rwa [mul_zero, zero_add] at h0
  have hv1 : quadValSeq a b c (r + 2 ^ i) = v := by
    have h1 := hv 1
    rwa [mul_one, add_comm] at h1
  rcases odd_b_step_children hb h2i hdvd with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · have hge : ((i + 1 : ℕ) : ℕ∞) ≤ v := by
      have h0 := hl 0
      rwa [mul_zero, zero_add, hv0] at h0
    have heq : v = (i : ℕ∞) := by
      have h0 := hr 0
      rwa [mul_zero, zero_add, hv1] at h0
    rw [heq] at hge
    have hnat : i + 1 ≤ i := by exact_mod_cast hge
    omega
  · have hge : ((i + 1 : ℕ) : ℕ∞) ≤ v := by
      have h0 := hr 0
      rwa [mul_zero, zero_add, hv1] at h0
    have heq : v = (i : ℕ∞) := by
      have h0 := hl 0
      rwa [mul_zero, zero_add, hv0] at h0
    rw [heq] at hge
    have hnat : i + 1 ≤ i := by exact_mod_cast hge
    omega

private lemma odd_b_split_node {a b c : ℤ} {i r : ℕ} (hb : Odd b)
    (h2i : (2 : ℤ) ^ (i + 1) ∣ a * (2 : ℤ) ^ (2 * i))
    (hdvd : (2 : ℤ) ^ i ∣ quadEval a b c (r : ℤ)) :
    ∃ r_nt r_t : ℕ,
      ({r, r + 2 ^ i} : Set ℕ) = {r_nt, r_t} ∧
      ¬ isTerminalNode a b c (i + 1) r_nt ∧
      isTerminalNode a b c (i + 1) r_t ∧
      (∀ q : ℕ, ((i + 1 : ℕ) : ℕ∞) ≤ quadValSeq a b c (2 ^ (i + 1) * q + r_nt)) ∧
      (∀ q : ℕ, quadValSeq a b c (2 ^ (i + 1) * q + r_t) = (i : ℕ∞)) := by
  have h2next : (2 : ℤ) ^ (i + 1 + 1) ∣ a * (2 : ℤ) ^ (2 * (i + 1)) :=
    two_pow_succ_dvd_mul_two_pow_two_mul (Nat.le_add_left 1 i)
  rcases odd_b_step_children hb h2i hdvd with ⟨hl, hr⟩ | ⟨hr, hl⟩
  · have hdvd_next : (2 : ℤ) ^ (i + 1) ∣ quadEval a b c (r : ℤ) :=
      two_pow_dvd_of_le_quadValSeq (by simpa using hl 0)
    exact ⟨r, r + 2 ^ i, rfl, not_isTerminalNode_of_odd_b_dvd hb h2next hdvd_next,
      (isTerminalNode_iff a b c (i + 1) (r + 2 ^ i)).mpr ⟨(i : ℕ∞), hr⟩, hl, hr⟩
  · have hdvd_next : (2 : ℤ) ^ (i + 1) ∣ quadEval a b c ((r + 2 ^ i : ℕ) : ℤ) :=
      two_pow_dvd_of_le_quadValSeq (by simpa using hr 0)
    exact ⟨r + 2 ^ i, r, Set.pair_comm r (r + 2 ^ i),
      not_isTerminalNode_of_odd_b_dvd hb h2next hdvd_next,
      (isTerminalNode_iff a b c (i + 1) r).mpr ⟨(i : ℕ∞), hl⟩, hr, hl⟩

end OddBSplitting

section InfCase1

private lemma infCase1_root_nonterminal {a b c : ℤ} (ha : Even a) (hb : Odd b) :
    ¬ isTerminalNode a b c 0 0 := by
  have h20 : (2 : ℤ) ^ (0 + 1) ∣ a * (2 : ℤ) ^ (2 * 0) := by
    simpa [even_iff_two_dvd] using ha
  exact not_isTerminalNode_of_odd_b_dvd hb h20 (by simp)

private lemma infCase1_level_sets {a b c : ℤ} (ha : Even a) (hb : Odd b) (k : ℕ) :
    ∃ r_nt r_t : ℕ,
      nonterminalTreeNodes a b c (k + 1) = {r_nt} ∧
      terminalTreeNodes a b c (k + 1) = {r_t} ∧
      (∀ q : ℕ, ((k + 1 : ℕ) : ℕ∞) ≤ quadValSeq a b c (2 ^ (k + 1) * q + r_nt)) ∧
      (∀ q : ℕ, quadValSeq a b c (2 ^ (k + 1) * q + r_t) = (k : ℕ∞)) := by
  induction k with
  | zero =>
    have h20 : (2 : ℤ) ^ (0 + 1) ∣ a * (2 : ℤ) ^ (2 * 0) := by
      simpa [even_iff_two_dvd] using ha
    obtain ⟨r_nt, r_t, hpair, hnt, ht, hge, heq⟩ :=
      odd_b_split_node (i := 0) (r := 0) (c := c) hb h20 (by simp)
    have hval1 : valTreeNodes a b c 1 = {r_nt, r_t} := by
      rw [← hpair]
      ext x
      simp only [valTreeNodes_succ, valTreeNodes_zero, Set.mem_singleton_iff, exists_eq_left,
        pow_zero, zero_add, Set.mem_ofPred_eq, Set.mem_insert_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨infCase1_root_nonterminal ha hb, h⟩⟩
    refine ⟨r_nt, r_t, ?_, ?_, hge, heq⟩
    · ext x
      simp only [mem_nonterminalTreeNodes_iff, hval1, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd ht hx
      · rintro rfl
        exact ⟨Or.inl rfl, hnt⟩
    · ext x
      simp only [mem_terminalTreeNodes_iff, hval1, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact absurd hx hnt
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, ht⟩
  | succ k ih =>
    obtain ⟨r_prev, -, hnt_prev, -, hge_prev, -⟩ := ih
    have hdvd_prev : (2 : ℤ) ^ (k + 1) ∣ quadEval a b c (r_prev : ℤ) :=
      two_pow_dvd_of_le_quadValSeq (by simpa using hge_prev 0)
    have h2next : (2 : ℤ) ^ (k + 1 + 1) ∣ a * (2 : ℤ) ^ (2 * (k + 1)) :=
      two_pow_succ_dvd_mul_two_pow_two_mul (Nat.le_add_left 1 k)
    obtain ⟨r_nt, r_t, hpair, hnt, ht, hge, heq⟩ :=
      odd_b_split_node (c := c) hb h2next hdvd_prev
    have hval_next : valTreeNodes a b c (k + 2) = {r_nt, r_t} := by
      rw [← hpair]
      ext x
      rw [valTreeNodes_succ]
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨r, hr_val, hr_nt, hchoice⟩
        have hr_mem : r ∈ nonterminalTreeNodes a b c (k + 1) :=
          mem_nonterminalTreeNodes_iff.mpr ⟨hr_val, hr_nt⟩
        rw [hnt_prev, Set.mem_singleton_iff] at hr_mem
        subst hr_mem
        exact hchoice
      · intro hchoice
        have hr_mem : r_prev ∈ nonterminalTreeNodes a b c (k + 1) := by
          rw [hnt_prev, Set.mem_singleton_iff]
        obtain ⟨hr_val, hr_nt⟩ := mem_nonterminalTreeNodes_iff.mp hr_mem
        exact ⟨r_prev, hr_val, hr_nt, hchoice⟩
    refine ⟨r_nt, r_t, ?_, ?_, hge, heq⟩
    · ext x
      simp only [mem_nonterminalTreeNodes_iff, hval_next, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · rfl
        · exact absurd ht hx
      · rintro rfl
        exact ⟨Or.inl rfl, hnt⟩
    · ext x
      simp only [mem_terminalTreeNodes_iff, hval_next, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact absurd hx hnt
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, ht⟩

/-- Level-by-level structure of the $2$-adic valuation tree when $a$ is even and $b$ is odd:
every level $i \ge 1$ has a unique nonterminal node (with valuations $\ge i$) and a unique terminal
node (with constant valuation $i - 1$). -/
theorem infCase1_level_structure {a b c : ℤ} (ha : Even a) (hb : Odd b) {i : ℕ} (hi : 1 ≤ i) :
    (∃! r : ℕ, r ∈ nonterminalTreeNodes a b c i) ∧
    (∃! r : ℕ, r ∈ terminalTreeNodes a b c i) ∧
    (∀ r ∈ nonterminalTreeNodes a b c i, ∀ q : ℕ,
      (i : ℕ∞) ≤ quadValSeq a b c (2 ^ i * q + r)) ∧
    (∀ r ∈ terminalTreeNodes a b c i, ∀ q : ℕ,
      quadValSeq a b c (2 ^ i * q + r) = ((i - 1 : ℕ) : ℕ∞)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨r_nt, r_t, hnt_eq, ht_eq, hge, heq⟩ := infCase1_level_sets (c := c) ha hb k
  refine ⟨⟨r_nt, by rw [hnt_eq]; rfl, fun r hr ↦ by simpa [hnt_eq] using hr⟩,
    ⟨r_t, by rw [ht_eq]; rfl, fun r hr ↦ by simpa [ht_eq] using hr⟩, ?_, ?_⟩
  · intro r hr q
    rw [hnt_eq, Set.mem_singleton_iff] at hr
    subst hr
    exact hge q
  · intro r hr q
    rw [ht_eq, Set.mem_singleton_iff] at hr
    subst hr
    simpa using heq q

/-- If $a$ is even and $b$ is odd, then the
$2$-adic valuation tree of $a n^2 + b n + c$ has a unique infinite branch, and at every level
$i \ge 1$ there is a unique terminal node with constant valuation $i - 1$. -/
theorem infCase1_existsUnique_infiniteBranch {a b c : ℤ} (ha : Even a) (hb : Odd b) :
    (∃! br : ℕ → ℕ, IsInfiniteBranch a b c br) ∧
    (∀ i : ℕ, 1 ≤ i →
      (∃! r : ℕ, r ∈ terminalTreeNodes a b c i) ∧
      ∀ r ∈ terminalTreeNodes a b c i, ∀ q : ℕ,
        quadValSeq a b c (2 ^ i * q + r) = ((i - 1 : ℕ) : ℕ∞)) := by
  have huniq : ∀ i : ℕ, ∃! r : ℕ, r ∈ nonterminalTreeNodes a b c i := by
    intro i
    cases i with
    | zero =>
      refine ⟨0, mem_nonterminalTreeNodes_iff.mpr
        ⟨by rw [valTreeNodes_zero]; rfl, infCase1_root_nonterminal ha hb⟩, fun r hr ↦ ?_⟩
      have hr0 := (mem_nonterminalTreeNodes_iff.mp hr).1
      rwa [valTreeNodes_zero, Set.mem_singleton_iff] at hr0
    | succ k =>
      exact (infCase1_level_structure ha hb (Nat.succ_pos k)).1
  let br : ℕ → ℕ := fun i ↦ Classical.choose (huniq i).exists
  have hbr_mem : ∀ i : ℕ, br i ∈ nonterminalTreeNodes a b c i :=
    fun i ↦ Classical.choose_spec (huniq i).exists
  have hbr_uniq : ∀ i r : ℕ, r ∈ nonterminalTreeNodes a b c i → r = br i :=
    fun i r hr ↦ (huniq i).unique hr (hbr_mem i)
  have hbr_inf : IsInfiniteBranch a b c br := by
    rw [isInfiniteBranch_iff]
    refine ⟨?_, hbr_mem, fun i ↦ ?_⟩
    · have h0 := (mem_nonterminalTreeNodes_iff.mp (hbr_mem 0)).1
      rwa [valTreeNodes_zero, Set.mem_singleton_iff] at h0
    · have hsucc := (mem_nonterminalTreeNodes_iff.mp (hbr_mem (i + 1))).1
      rw [valTreeNodes_succ] at hsucc
      rcases hsucc with ⟨r, hr_val, hr_nt, hchoice⟩
      have hr_eq : r = br i := hbr_uniq i r (mem_nonterminalTreeNodes_iff.mpr ⟨hr_val, hr_nt⟩)
      rwa [hr_eq] at hchoice
  refine ⟨⟨br, hbr_inf, fun br' hbr' ↦ funext fun i ↦
    hbr_uniq i (br' i) (((isInfiniteBranch_iff a b c br').mp hbr').2.1 i)⟩, fun i hi ↦ ?_⟩
  have hst := infCase1_level_structure (c := c) ha hb hi
  exact ⟨hst.2.1, hst.2.2.2⟩

/-- If $a$ is even and $b$ is odd, then the $2$-adic valuation sequence of
$a n^2 + b n + c$ is strictly unbounded (and in particular unbounded). -/
theorem infCase1_unbounded {a b c : ℤ} (ha : Even a) (hb : Odd b) :
    IsStrictlyUnboundedValSeq a b c ∧ IsUnboundedValSeq (quadValSeq a b c) := by
  obtain ⟨⟨br, hbr, -⟩, -⟩ := infCase1_existsUnique_infiniteBranch (c := c) ha hb
  obtain ⟨ξ, hξ, -⟩ := exists_root_of_isInfiniteBranch hbr
  have hP_ne : quadPoly a b c ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun P : ℤ[X] ↦ P.coeff 1) h0
    rw [quadPoly_coeff_one, Polynomial.coeff_zero] at hcoeff
    rw [hcoeff] at hb
    exact Int.not_odd_zero hb
  exact strictlyUnbounded_of_root hP_ne hξ

end InfCase1

section InfCase2

private lemma infCase2_level_one_dvd {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Even c) :
    ((2 : ℤ) ^ 1 ∣ quadEval a b c (0 : ℤ)) ∧ ((2 : ℤ) ^ 1 ∣ quadEval a b c (1 : ℤ)) := by
  rcases ha with ⟨r, rfl⟩
  rcases hb with ⟨k, rfl⟩
  rcases hc with ⟨p, rfl⟩
  refine ⟨⟨p, ?_⟩, ⟨r + k + p + 1, ?_⟩⟩
  · rw [quadEval_apply]
    ring
  · rw [quadEval_apply]
    ring

private lemma infCase2_root_nonterminal {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Even c) :
    ¬ isTerminalNode a b c 0 0 := by
  have hdvd0 := (infCase2_level_one_dvd ha hb hc).1
  have hnt10 : ¬ isTerminalNode a b c 1 0 :=
    not_isTerminalNode_of_odd_b_dvd hb (two_pow_succ_dvd_mul_two_pow_two_mul le_rfl) hdvd0
  exact fun h0 ↦ hnt10 (isTerminalNode_left_child h0)

/-- Level $1$ of the $2$-adic valuation tree when $a, b$ are odd and $c$ is even: both level-$1$
nodes $0$ and $1$ are nonterminal, and there are no terminal nodes at level $1$. -/
theorem infCase2_level_one {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Even c) :
    nonterminalTreeNodes a b c 1 = {0, 1} ∧ terminalTreeNodes a b c 1 = ∅ := by
  obtain ⟨hdvd0, hdvd1⟩ := infCase2_level_one_dvd ha hb hc
  have h21 : (2 : ℤ) ^ (1 + 1) ∣ a * (2 : ℤ) ^ (2 * 1) :=
    two_pow_succ_dvd_mul_two_pow_two_mul le_rfl
  have hnt10 : ¬ isTerminalNode a b c 1 0 := not_isTerminalNode_of_odd_b_dvd hb h21 hdvd0
  have hnt11 : ¬ isTerminalNode a b c 1 1 := not_isTerminalNode_of_odd_b_dvd hb h21 hdvd1
  have hval1 : valTreeNodes a b c 1 = {0, 1} := by
    ext x
    simp only [valTreeNodes_succ, valTreeNodes_zero, Set.mem_singleton_iff, exists_eq_left,
      pow_zero, zero_add, Set.mem_ofPred_eq, Set.mem_insert_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨infCase2_root_nonterminal ha hb hc, h⟩⟩
  constructor
  · ext x
    simp only [mem_nonterminalTreeNodes_iff, hval1, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · exact fun h ↦ h.1
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hnt10⟩
      · exact ⟨Or.inr rfl, hnt11⟩
  · ext x
    simp only [mem_terminalTreeNodes_iff, hval1, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro (rfl | rfl)
    · exact hnt10
    · exact hnt11

private lemma infCase2_split_pair {a b c : ℤ} (hb : Odd b) {i r₀ r₁ : ℕ} (hi : 1 ≤ i)
    (he₀ : Even r₀) (ho₁ : Odd r₁)
    (hnt_eq : nonterminalTreeNodes a b c i = {r₀, r₁})
    (hdvd₀ : (2 : ℤ) ^ i ∣ quadEval a b c (r₀ : ℤ))
    (hdvd₁ : (2 : ℤ) ^ i ∣ quadEval a b c (r₁ : ℤ)) :
    (∃ r₀' r₁' : ℕ, Even r₀' ∧ Odd r₁' ∧ nonterminalTreeNodes a b c (i + 1) = {r₀', r₁'} ∧
      (∀ q : ℕ, ((i + 1 : ℕ) : ℕ∞) ≤ quadValSeq a b c (2 ^ (i + 1) * q + r₀')) ∧
      (∀ q : ℕ, ((i + 1 : ℕ) : ℕ∞) ≤ quadValSeq a b c (2 ^ (i + 1) * q + r₁'))) ∧
    (∃ t₀' t₁' : ℕ, Even t₀' ∧ Odd t₁' ∧ terminalTreeNodes a b c (i + 1) = {t₀', t₁'} ∧
      (∀ q : ℕ, quadValSeq a b c (2 ^ (i + 1) * q + t₀') = (i : ℕ∞)) ∧
      (∀ q : ℕ, quadValSeq a b c (2 ^ (i + 1) * q + t₁') = (i : ℕ∞))) := by
  have h2i : (2 : ℤ) ^ (i + 1) ∣ a * (2 : ℤ) ^ (2 * i) :=
    two_pow_succ_dvd_mul_two_pow_two_mul hi
  obtain ⟨r₀', t₀', hpair₀, hnt₀, ht₀, hge₀, heq₀⟩ := odd_b_split_node (c := c) hb h2i hdvd₀
  obtain ⟨r₁', t₁', hpair₁, hnt₁, ht₁, hge₁, heq₁⟩ := odd_b_split_node (c := c) hb h2i hdvd₁
  have heven_pow : Even (2 ^ i) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_succ']
    exact even_two_mul _
  have he_r₀' : Even r₀' := by
    have hmem : r₀' ∈ ({r₀, r₀ + 2 ^ i} : Set ℕ) := by rw [hpair₀]; simp
    rcases hmem with rfl | rfl
    · exact he₀
    · exact he₀.add heven_pow
  have he_t₀' : Even t₀' := by
    have hmem : t₀' ∈ ({r₀, r₀ + 2 ^ i} : Set ℕ) := by rw [hpair₀]; simp
    rcases hmem with rfl | rfl
    · exact he₀
    · exact he₀.add heven_pow
  have ho_r₁' : Odd r₁' := by
    have hmem : r₁' ∈ ({r₁, r₁ + 2 ^ i} : Set ℕ) := by rw [hpair₁]; simp
    rcases hmem with rfl | rfl
    · exact ho₁
    · exact ho₁.add_even heven_pow
  have ho_t₁' : Odd t₁' := by
    have hmem : t₁' ∈ ({r₁, r₁ + 2 ^ i} : Set ℕ) := by rw [hpair₁]; simp
    rcases hmem with rfl | rfl
    · exact ho₁
    · exact ho₁.add_even heven_pow
  have hval_next : valTreeNodes a b c (i + 1) = {r₀', t₀', r₁', t₁'} := by
    ext x
    simp only [valTreeNodes_succ, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨r, hr_val, hr_nt, hchoice⟩
      have hr_mem : r ∈ nonterminalTreeNodes a b c i :=
        mem_nonterminalTreeNodes_iff.mpr ⟨hr_val, hr_nt⟩
      rw [hnt_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr_mem
      rcases hr_mem with rfl | rfl
      · have hx : x ∈ ({r₀', t₀'} : Set ℕ) := by rw [← hpair₀]; exact hchoice
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
      · have hx : x ∈ ({r₁', t₁'} : Set ℕ) := by rw [← hpair₁]; exact hchoice
        rcases hx with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    · intro hx
      have hr₀_mem : r₀ ∈ nonterminalTreeNodes a b c i := by rw [hnt_eq]; simp
      have hr₁_mem : r₁ ∈ nonterminalTreeNodes a b c i := by rw [hnt_eq]; simp
      obtain ⟨hr₀_val, hr₀_nt⟩ := mem_nonterminalTreeNodes_iff.mp hr₀_mem
      obtain ⟨hr₁_val, hr₁_nt⟩ := mem_nonterminalTreeNodes_iff.mp hr₁_mem
      rcases hx with rfl | rfl | rfl | rfl
      · have hch : x ∈ ({r₀, r₀ + 2 ^ i} : Set ℕ) := by rw [hpair₀]; simp
        exact ⟨r₀, hr₀_val, hr₀_nt, hch⟩
      · have hch : x ∈ ({r₀, r₀ + 2 ^ i} : Set ℕ) := by rw [hpair₀]; simp
        exact ⟨r₀, hr₀_val, hr₀_nt, hch⟩
      · have hch : x ∈ ({r₁, r₁ + 2 ^ i} : Set ℕ) := by rw [hpair₁]; simp
        exact ⟨r₁, hr₁_val, hr₁_nt, hch⟩
      · have hch : x ∈ ({r₁, r₁ + 2 ^ i} : Set ℕ) := by rw [hpair₁]; simp
        exact ⟨r₁, hr₁_val, hr₁_nt, hch⟩
  refine ⟨⟨r₀', r₁', he_r₀', ho_r₁', ?_, hge₀, hge₁⟩,
    ⟨t₀', t₁', he_t₀', ho_t₁', ?_, heq₀, heq₁⟩⟩
  · ext x
    simp only [mem_nonterminalTreeNodes_iff, hval_next, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
      · exact Or.inl rfl
      · exact absurd ht₀ hx
      · exact Or.inr rfl
      · exact absurd ht₁ hx
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, hnt₀⟩
      · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hnt₁⟩
  · ext x
    simp only [mem_terminalTreeNodes_iff, hval_next, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hx⟩
      · exact absurd hx hnt₀
      · exact Or.inl rfl
      · exact absurd hx hnt₁
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inr (Or.inl rfl), ht₀⟩
      · exact ⟨Or.inr (Or.inr (Or.inr rfl)), ht₁⟩

/-- Level-by-level structure of the $2$-adic valuation tree when $a, b$ are odd and $c$ is even:
for every level $i \ge 2$, there are exactly two nonterminal nodes (one even, one odd, with
valuations $\ge i$) and two terminal nodes (one even, one odd, with constant valuation $i - 1$). -/
theorem infCase2_level_structure {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Even c)
    {i : ℕ} (hi : 2 ≤ i) :
    (∃ r₀ r₁ : ℕ, Even r₀ ∧ Odd r₁ ∧ nonterminalTreeNodes a b c i = {r₀, r₁} ∧
      (∀ q : ℕ, (i : ℕ∞) ≤ quadValSeq a b c (2 ^ i * q + r₀)) ∧
      (∀ q : ℕ, (i : ℕ∞) ≤ quadValSeq a b c (2 ^ i * q + r₁))) ∧
    (∃ t₀ t₁ : ℕ, Even t₀ ∧ Odd t₁ ∧ terminalTreeNodes a b c i = {t₀, t₁} ∧
      (∀ q : ℕ, quadValSeq a b c (2 ^ i * q + t₀) = ((i - 1 : ℕ) : ℕ∞)) ∧
      (∀ q : ℕ, quadValSeq a b c (2 ^ i * q + t₁) = ((i - 1 : ℕ) : ℕ∞))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  clear hi
  induction k with
  | zero =>
    obtain ⟨hdvd0, hdvd1⟩ := infCase2_level_one_dvd ha hb hc
    have hnt1 := (infCase2_level_one ha hb hc).1
    simpa using infCase2_split_pair (c := c) hb (i := 1) le_rfl Even.zero odd_one hnt1 hdvd0 hdvd1
  | succ k ih =>
    obtain ⟨⟨r₀, r₁, he₀, ho₁, hnt_eq, hge₀, hge₁⟩, -⟩ := ih
    have hdvd₀ : (2 : ℤ) ^ (k + 2) ∣ quadEval a b c (r₀ : ℤ) :=
      two_pow_dvd_of_le_quadValSeq (by simpa using hge₀ 0)
    have hdvd₁ : (2 : ℤ) ^ (k + 2) ∣ quadEval a b c (r₁ : ℤ) :=
      two_pow_dvd_of_le_quadValSeq (by simpa using hge₁ 0)
    simpa [Nat.add_assoc] using
      infCase2_split_pair (c := c) hb (i := k + 2) (by omega) he₀ ho₁ hnt_eq hdvd₀ hdvd₁

/-- If $a, b$ are odd and $c$ is
even, then the $2$-adic valuation tree of $a n^2 + b n + c$ has exactly two infinite branches, and
every terminal node at level $i \ge 2$ has constant valuation $i - 1$. -/
theorem infCase2_two_infiniteBranches {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Even c) :
    (∃ br₀ br₁ : ℕ → ℕ, br₀ ≠ br₁ ∧
      {br : ℕ → ℕ | IsInfiniteBranch a b c br} = {br₀, br₁}) ∧
    (∀ i : ℕ, 2 ≤ i → ∀ r ∈ terminalTreeNodes a b c i, ∀ q : ℕ,
      quadValSeq a b c (2 ^ i * q + r) = ((i - 1 : ℕ) : ℕ∞)) := by
  have huniq_even : ∀ i : ℕ, 1 ≤ i → ∃! r : ℕ, r ∈ nonterminalTreeNodes a b c i ∧ Even r := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have h1 := (infCase2_level_one ha hb hc).1
      refine ⟨0, ⟨by rw [h1]; simp, Even.zero⟩, ?_⟩
      rintro r ⟨hr, hre⟩
      rw [h1, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · rfl
      · exact absurd hre (by decide)
    · obtain ⟨⟨r₀, r₁, he₀, ho₁, hnt_eq, -, -⟩, -⟩ := infCase2_level_structure ha hb hc hlt
      refine ⟨r₀, ⟨by rw [hnt_eq]; simp, he₀⟩, ?_⟩
      rintro r ⟨hr, hre⟩
      rw [hnt_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · rfl
      · exact absurd hre (Nat.not_even_iff_odd.mpr ho₁)
  have huniq_odd : ∀ i : ℕ, 1 ≤ i → ∃! r : ℕ, r ∈ nonterminalTreeNodes a b c i ∧ Odd r := by
    intro i hi
    rcases eq_or_lt_of_le hi with rfl | hlt
    · have h1 := (infCase2_level_one ha hb hc).1
      refine ⟨1, ⟨by rw [h1]; simp, odd_one⟩, ?_⟩
      rintro r ⟨hr, hro⟩
      rw [h1, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact absurd hro (by decide)
      · rfl
    · obtain ⟨⟨r₀, r₁, he₀, ho₁, hnt_eq, -, -⟩, -⟩ := infCase2_level_structure ha hb hc hlt
      refine ⟨r₁, ⟨by rw [hnt_eq]; simp, ho₁⟩, ?_⟩
      rintro r ⟨hr, hro⟩
      rw [hnt_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
      rcases hr with rfl | rfl
      · exact absurd hro (Nat.not_odd_iff_even.mpr he₀)
      · rfl
  let br₀ : ℕ → ℕ := fun i ↦ if hi : 1 ≤ i then Classical.choose (huniq_even i hi).exists else 0
  let br₁ : ℕ → ℕ := fun i ↦ if hi : 1 ≤ i then Classical.choose (huniq_odd i hi).exists else 0
  have hbr₀_spec : ∀ i : ℕ, (hi : 1 ≤ i) →
      br₀ i ∈ nonterminalTreeNodes a b c i ∧ Even (br₀ i) := fun i hi ↦ by
    simpa only [br₀, dite_eq_left hi] using Classical.choose_spec (huniq_even i hi).exists
  have hbr₁_spec : ∀ i : ℕ, (hi : 1 ≤ i) →
      br₁ i ∈ nonterminalTreeNodes a b c i ∧ Odd (br₁ i) := fun i hi ↦ by
    simpa only [br₁, dite_eq_left hi] using Classical.choose_spec (huniq_odd i hi).exists
  have hbr₀_uniq : ∀ i : ℕ, 1 ≤ i → ∀ r,
      r ∈ nonterminalTreeNodes a b c i → Even r → r = br₀ i :=
    fun i hi r hr hre ↦ (huniq_even i hi).unique ⟨hr, hre⟩ (hbr₀_spec i hi)
  have hbr₁_uniq : ∀ i : ℕ, 1 ≤ i → ∀ r,
      r ∈ nonterminalTreeNodes a b c i → Odd r → r = br₁ i :=
    fun i hi r hr hro ↦ (huniq_odd i hi).unique ⟨hr, hro⟩ (hbr₁_spec i hi)
  have hbr₀_one : br₀ 1 = 0 :=
    (hbr₀_uniq 1 le_rfl 0 (by rw [(infCase2_level_one ha hb hc).1]; simp) Even.zero).symm
  have hbr₁_one : br₁ 1 = 1 :=
    (hbr₁_uniq 1 le_rfl 1 (by rw [(infCase2_level_one ha hb hc).1]; simp) odd_one).symm
  have hroot_mem : 0 ∈ nonterminalTreeNodes a b c 0 :=
    mem_nonterminalTreeNodes_iff.mpr
      ⟨by rw [valTreeNodes_zero]; rfl, infCase2_root_nonterminal ha hb hc⟩
  have hne : br₀ ≠ br₁ := by
    intro heq
    have h1 := congrFun heq 1
    rw [hbr₀_one, hbr₁_one] at h1
    omega
  have heven_pow : ∀ i : ℕ, 1 ≤ i → Even (2 ^ i) := fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [pow_succ']
    exact even_two_mul _
  have hbr₀_inf : IsInfiniteBranch a b c br₀ := by
    rw [isInfiniteBranch_iff]
    refine ⟨by simp [br₀], fun i ↦ ?_, fun i ↦ ?_⟩
    · cases i with
      | zero => simpa [br₀] using hroot_mem
      | succ k => exact (hbr₀_spec (k + 1) (Nat.succ_pos k)).1
    · cases i with
      | zero =>
        left
        rw [hbr₀_one]
        simp [br₀]
      | succ k =>
        have hsucc := (mem_nonterminalTreeNodes_iff.mp
          (hbr₀_spec (k + 2) (by omega)).1).1
        rw [valTreeNodes_succ] at hsucc
        rcases hsucc with ⟨r, hr_val, hr_nt, hchoice⟩
        have hre : Even r := by
          have he := (hbr₀_spec (k + 2) (by omega)).2
          rcases hchoice with h | h
          · rwa [← h]
          · rw [h, Nat.even_add] at he
            exact he.mpr (heven_pow (k + 1) (Nat.succ_pos k))
        have hr_eq : r = br₀ (k + 1) :=
          hbr₀_uniq (k + 1) (Nat.succ_pos k) r
            (mem_nonterminalTreeNodes_iff.mpr ⟨hr_val, hr_nt⟩) hre
        rwa [hr_eq] at hchoice
  have hbr₁_inf : IsInfiniteBranch a b c br₁ := by
    rw [isInfiniteBranch_iff]
    refine ⟨by simp [br₁], fun i ↦ ?_, fun i ↦ ?_⟩
    · cases i with
      | zero => simpa [br₁] using hroot_mem
      | succ k => exact (hbr₁_spec (k + 1) (Nat.succ_pos k)).1
    · cases i with
      | zero =>
        right
        rw [hbr₁_one]
        simp [br₁]
      | succ k =>
        have hsucc := (mem_nonterminalTreeNodes_iff.mp
          (hbr₁_spec (k + 2) (by omega)).1).1
        rw [valTreeNodes_succ] at hsucc
        rcases hsucc with ⟨r, hr_val, hr_nt, hchoice⟩
        have hro : Odd r := by
          have ho := (hbr₁_spec (k + 2) (by omega)).2
          rcases hchoice with h | h
          · rwa [← h]
          · rw [h, Nat.odd_add] at ho
            exact ho.mpr (heven_pow (k + 1) (Nat.succ_pos k))
        have hr_eq : r = br₁ (k + 1) :=
          hbr₁_uniq (k + 1) (Nat.succ_pos k) r
            (mem_nonterminalTreeNodes_iff.mpr ⟨hr_val, hr_nt⟩) hro
        rwa [hr_eq] at hchoice
  refine ⟨⟨br₀, br₁, hne, ?_⟩, fun i hi r hr q ↦ ?_⟩
  · ext br
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hbr
      obtain ⟨h0, hmem, hstep⟩ := (isInfiniteBranch_iff a b c br).mp hbr
      have h1 : br 1 = 0 ∨ br 1 = 1 := by
        have hmem1 : br 1 ∈ ({0, 1} : Set ℕ) := by
          rw [← (infCase2_level_one ha hb hc).1]
          exact hmem 1
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem1
      rcases h1 with h10 | h11
      · left
        have heven_all : ∀ k : ℕ, Even (br (k + 1)) := by
          intro k
          induction k with
          | zero => simp [h10]
          | succ k ih =>
            rcases hstep (k + 1) with h | h
            · rwa [h]
            · rw [h]
              exact ih.add (heven_pow (k + 1) (Nat.succ_pos k))
        funext i
        cases i with
        | zero => simp [br₀, h0]
        | succ k =>
          exact hbr₀_uniq (k + 1) (Nat.succ_pos k) (br (k + 1)) (hmem (k + 1)) (heven_all k)
      · right
        have hodd_all : ∀ k : ℕ, Odd (br (k + 1)) := by
          intro k
          induction k with
          | zero => simp [h11]
          | succ k ih =>
            rcases hstep (k + 1) with h | h
            · rwa [h]
            · rw [h]
              exact ih.add_even (heven_pow (k + 1) (Nat.succ_pos k))
        funext i
        cases i with
        | zero => simp [br₁, h0]
        | succ k =>
          exact hbr₁_uniq (k + 1) (Nat.succ_pos k) (br (k + 1)) (hmem (k + 1)) (hodd_all k)
    · rintro (rfl | rfl)
      · exact hbr₀_inf
      · exact hbr₁_inf
  · obtain ⟨-, t₀, t₁, -, -, ht_eq, hv₀, hv₁⟩ := infCase2_level_structure ha hb hc hi
    rw [ht_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · exact hv₀ q
    · exact hv₁ q

/-- If $a$ and $b$ are odd and $c$ is even, then the $2$-adic valuation sequence
of $a n^2 + b n + c$ is strictly unbounded (and in particular unbounded). -/
theorem infCase2_unbounded {a b c : ℤ} (ha : Odd a) (hb : Odd b) (hc : Even c) :
    IsStrictlyUnboundedValSeq a b c ∧ IsUnboundedValSeq (quadValSeq a b c) := by
  obtain ⟨⟨br₀, br₁, -, hset⟩, -⟩ := infCase2_two_infiniteBranches ha hb hc
  have hbr₀ : IsInfiniteBranch a b c br₀ := by
    have hmem : br₀ ∈ ({br₀, br₁} : Set (ℕ → ℕ)) := Or.inl rfl
    rw [← hset] at hmem
    exact hmem
  obtain ⟨ξ, hξ, -⟩ := exists_root_of_isInfiniteBranch hbr₀
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  exact strictlyUnbounded_of_root (quadPoly_ne_zero ha_ne) hξ

/-- Counterexample witnessing the level-shift discrepancy in the $a, b$ odd, $c$ even case:
for $f(n) = n^2 + n + 2$ ($a = 1, b = 1, c = 2$), level $1$ has no terminal nodes, while at level
$2$ the residue $0$ is terminal with constant $2$-adic valuation $1$ rather than $2$. -/
theorem erratum_infCase2_counterexample :
    terminalTreeNodes 1 1 2 1 = ∅ ∧
    (0 ∈ terminalTreeNodes 1 1 2 2 ∧
      ∀ q : ℕ, quadValSeq 1 1 2 (2 ^ 2 * q + 0) = 1) ∧
    ¬ (∀ r ∈ terminalTreeNodes 1 1 2 2, ∀ q : ℕ,
      quadValSeq 1 1 2 (2 ^ 2 * q + r) = 2) := by
  have ha : Odd (1 : ℤ) := ⟨0, by norm_num⟩
  have hb : Odd (1 : ℤ) := ⟨0, by norm_num⟩
  have hc : Even (2 : ℤ) := ⟨1, by norm_num⟩
  obtain ⟨hnt1, ht1⟩ := infCase2_level_one ha hb hc
  have hval0 : ∀ q : ℕ, quadValSeq 1 1 2 (2 ^ 2 * q + 0) = 1 := by
    intro q
    have heq : quadEval 1 1 2 ((2 ^ 2 * q + 0 : ℕ) : ℤ) =
        2 ^ 1 * (2 * (4 * (q : ℤ) ^ 2 + (q : ℤ)) + 1) := by
      rw [quadEval_apply]
      push_cast
      ring
    simpa using quadValSeq_eq_of_two_pow_mul_odd (i := 1) ⟨4 * (q : ℤ) ^ 2 + (q : ℤ), rfl⟩ heq
  have hterm0 : isTerminalNode 1 1 2 2 0 :=
    (isTerminalNode_iff 1 1 2 2 0).mpr ⟨1, hval0⟩
  have h0_val : 0 ∈ valTreeNodes 1 1 2 2 := by
    rw [valTreeNodes_succ]
    have h0_nt1 : 0 ∈ nonterminalTreeNodes 1 1 2 1 := by rw [hnt1]; simp
    obtain ⟨h0_v1, h0_n1⟩ := mem_nonterminalTreeNodes_iff.mp h0_nt1
    exact ⟨0, h0_v1, h0_n1, Or.inl rfl⟩
  have h0_term : 0 ∈ terminalTreeNodes 1 1 2 2 :=
    mem_terminalTreeNodes_iff.mpr ⟨h0_val, hterm0⟩
  refine ⟨ht1, ⟨h0_term, hval0⟩, ?_⟩
  intro hfalse
  have h12 := hfalse 0 h0_term 0
  rw [hval0 0] at h12
  norm_num at h12

end InfCase2

section InfSpec

private lemma odd_intCast_isUnit_padicInt {a : ℤ} (ha : Odd a) : IsUnit (a : ℤ_[2]) := by
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  have hval : PadicInt.enatVal (a : ℤ_[2]) = 0 := by
    simpa only [mul_one, Int.cast_one, PadicInt.enatVal_one] using enatVal_odd_mul ha (z := 1)
  rw [PadicInt.isUnit_iff, PadicInt.norm_eq_zpow_neg_enatVal (by exact_mod_cast ha_ne), hval]
  simp

private lemma quadPoly_aeval_completing_square {a b c k : ℤ} (hb : b = 2 * k) (ξ : ℤ_[2]) :
    (a : ℤ_[2]) * (quadPoly a b c).aeval ξ =
      ((a : ℤ_[2]) * ξ + (k : ℤ_[2])) ^ 2 - ((k ^ 2 - a * c : ℤ) : ℤ_[2]) := by
  rw [quadPoly_aeval_padicInt, hb]
  push_cast
  ring

/-- If $a$ is odd, $b$ is even, and
$b^2 - 4 a c = 4^\ell \Delta$ with $\ell \ge 1$ and $\Delta \equiv 1 \pmod{8}$, then
`quadPoly a b c` has exactly two distinct roots in $\mathbb{Z}_2$. -/
theorem infSpecThm_two_roots {a b c Δ : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) (hΔ : Δ ≡ 1 [ZMOD 8]) :
    ∃ ξ₁ ξ₂ : ℤ_[2], ξ₁ ≠ ξ₂ ∧
      {ξ : ℤ_[2] | (quadPoly a b c).aeval ξ = 0} = {ξ₁, ξ₂} := by
  obtain ⟨k, hk⟩ := hb
  have hb_eq : b = 2 * k := by omega
  have hdisc_k : k ^ 2 - a * c = 4 ^ (ℓ - 1) * Δ := by
    have h4pow : (4 : ℤ) ^ ℓ = 4 * 4 ^ (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ']
    have h4 : 4 * (k ^ 2 - a * c) = 4 * (4 ^ (ℓ - 1) * Δ) := by
      calc
        4 * (k ^ 2 - a * c) = b ^ 2 - 4 * a * c := by rw [hb_eq]; ring
        _ = 4 ^ ℓ * Δ := hdisc
        _ = 4 * (4 ^ (ℓ - 1) * Δ) := by rw [h4pow]; ring
    omega
  obtain ⟨u, hu⟩ := (PadicInt.exists_unit_sq_sub_eq_zero_iff Δ).mpr hΔ
  have hu_sq : (u : ℤ_[2]) ^ 2 = (Δ : ℤ_[2]) := sub_eq_zero.mp hu
  set s : ℤ_[2] := (2 : ℤ_[2]) ^ (ℓ - 1) * (u : ℤ_[2])
  have hs_sq : s ^ 2 = ((k ^ 2 - a * c : ℤ) : ℤ_[2]) := by
    rw [hdisc_k]
    push_cast
    calc
      s ^ 2 = ((2 : ℤ_[2]) ^ 2) ^ (ℓ - 1) * (u : ℤ_[2]) ^ 2 := by
        simp only [s, mul_pow]
        rw [← pow_mul, mul_comm (ℓ - 1) 2, pow_mul]
      _ = (4 : ℤ_[2]) ^ (ℓ - 1) * (Δ : ℤ_[2]) := by
        rw [hu_sq]
        norm_num
  have hs_ne : s ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) u.ne_zero
  obtain ⟨ua, hua⟩ := odd_intCast_isUnit_padicInt ha
  set aInv : ℤ_[2] := ((ua⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
  have ha_mul_inv : (a : ℤ_[2]) * aInv = 1 := by
    rw [← hua]
    exact ua.mul_inv
  have hinv_mul_a : aInv * (a : ℤ_[2]) = 1 := by
    rw [← hua]
    exact ua.inv_mul
  have ha_cast_ne : (a : ℤ_[2]) ≠ 0 := by
    rw [← hua]
    exact ua.ne_zero
  set ξ₁ : ℤ_[2] := aInv * (-(k : ℤ_[2]) + s)
  set ξ₂ : ℤ_[2] := aInv * (-(k : ℤ_[2]) - s)
  have hξ_ne : ξ₁ ≠ ξ₂ := by
    intro heq
    have hmul : (a : ℤ_[2]) * ξ₁ = (a : ℤ_[2]) * ξ₂ := congrArg ((a : ℤ_[2]) * ·) heq
    simp only [ξ₁, ξ₂, ← mul_assoc, ha_mul_inv, one_mul] at hmul
    have h2s : (2 : ℤ_[2]) * s = 0 := by linear_combination hmul
    exact mul_ne_zero (by norm_num : (2 : ℤ_[2]) ≠ 0) hs_ne h2s
  refine ⟨ξ₁, ξ₂, hξ_ne, ?_⟩
  ext ξ
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hiff1 : (quadPoly a b c).aeval ξ = 0 ↔ (a : ℤ_[2]) * (quadPoly a b c).aeval ξ = 0 := by
    rw [mul_eq_zero]
    exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left ha_cast_ne⟩
  rw [hiff1, quadPoly_aeval_completing_square hb_eq, ← hs_sq]
  have hfac : ((a : ℤ_[2]) * ξ + (k : ℤ_[2])) ^ 2 - s ^ 2 =
      ((a : ℤ_[2]) * ξ + (k : ℤ_[2]) - s) * ((a : ℤ_[2]) * ξ + (k : ℤ_[2]) + s) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left
      have hlin : (a : ℤ_[2]) * ξ = -(k : ℤ_[2]) + s := by linear_combination h
      calc
        ξ = (aInv * (a : ℤ_[2])) * ξ := by rw [hinv_mul_a, one_mul]
        _ = aInv * ((a : ℤ_[2]) * ξ) := by rw [mul_assoc]
        _ = ξ₁ := by rw [hlin]
    · right
      have hlin : (a : ℤ_[2]) * ξ = -(k : ℤ_[2]) - s := by linear_combination h
      calc
        ξ = (aInv * (a : ℤ_[2])) * ξ := by rw [hinv_mul_a, one_mul]
        _ = aInv * ((a : ℤ_[2]) * ξ) := by rw [mul_assoc]
        _ = ξ₂ := by rw [hlin]
  · rintro (rfl | rfl)
    · left
      simp only [ξ₁, ← mul_assoc, ha_mul_inv, one_mul]
      ring
    · right
      simp only [ξ₂, ← mul_assoc, ha_mul_inv, one_mul]
      ring

/-- If $a$ is odd, $b$ is even, and
$b^2 - 4 a c = 4^\ell \Delta$ with $\ell \ge 1$ and $\Delta \equiv 1 \pmod{8}$, then the
$2$-adic valuation tree of $a n^2 + b n + c$ has exactly two infinite branches. -/
theorem infSpecThm_two_infiniteBranches {a b c Δ : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) (hΔ : Δ ≡ 1 [ZMOD 8]) :
    ∃ br₁ br₂ : ℕ → ℕ, br₁ ≠ br₂ ∧
      {br : ℕ → ℕ | IsInfiniteBranch a b c br} = {br₁, br₂} := by
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  obtain ⟨ξ₁, ξ₂, hξ_ne, hroots⟩ := infSpecThm_two_roots ha hb hℓ hdisc hΔ
  refine ⟨fun i ↦ ξ₁.appr i, fun i ↦ ξ₂.appr i, ?_, ?_⟩
  · intro heq
    apply hξ_ne
    apply PadicInt.ext_of_toZModPow.mp
    intro i
    rw [PadicInt.toZModPow_eq_natCast_appr, PadicInt.toZModPow_eq_natCast_appr, congrFun heq i]
  · ext br
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      isInfiniteBranch_iff_exists_root ha_ne]
    constructor
    · rintro ⟨ξ, hξ, happr⟩
      have hmem : ξ ∈ ({ξ₁, ξ₂} : Set ℤ_[2]) := by rwa [← hroots]
      rcases hmem with rfl | rfl
      · exact Or.inl (funext happr)
      · exact Or.inr (funext happr)
    · rintro (rfl | rfl)
      · have hξ₁ : (quadPoly a b c).aeval ξ₁ = 0 := by
          have hmem : ξ₁ ∈ ({ξ₁, ξ₂} : Set ℤ_[2]) := Or.inl rfl
          rwa [← hroots] at hmem
        exact ⟨ξ₁, hξ₁, fun _ ↦ rfl⟩
      · have hξ₂ : (quadPoly a b c).aeval ξ₂ = 0 := by
          have hmem : ξ₂ ∈ ({ξ₁, ξ₂} : Set ℤ_[2]) := Or.inr rfl
          rwa [← hroots] at hmem
        exact ⟨ξ₂, hξ₂, fun _ ↦ rfl⟩

/-- If $a$ is odd, $b$ is even, and $b^2 - 4 a c = 4^\ell \Delta$ with
$\ell \ge 1$ and $\Delta \equiv 1 \pmod{8}$, then the $2$-adic valuation sequence of
$a n^2 + b n + c$ is strictly unbounded (and in particular unbounded). -/
theorem infSpecThm_unbounded {a b c Δ : ℤ} {ℓ : ℕ}
    (ha : Odd a) (hb : Even b) (hℓ : 1 ≤ ℓ)
    (hdisc : b ^ 2 - 4 * a * c = 4 ^ ℓ * Δ) (hΔ : Δ ≡ 1 [ZMOD 8]) :
    IsStrictlyUnboundedValSeq a b c ∧ IsUnboundedValSeq (quadValSeq a b c) := by
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  obtain ⟨ξ₁, ξ₂, -, hroots⟩ := infSpecThm_two_roots ha hb hℓ hdisc hΔ
  have hξ₁ : (quadPoly a b c).aeval ξ₁ = 0 := by
    have hmem : ξ₁ ∈ ({ξ₁, ξ₂} : Set ℤ_[2]) := Or.inl rfl
    rwa [← hroots] at hmem
  exact strictlyUnbounded_of_root (quadPoly_ne_zero ha_ne) hξ₁

/-- If $a$ is odd, $b$ is even,
and $b^2 - 4 a c = 0$, then `quadPoly a b c` has a unique root in $\mathbb{Z}_2$. -/
theorem infSpecCor_unique_root {a b c : ℤ}
    (ha : Odd a) (hb : Even b) (hdisc : b ^ 2 - 4 * a * c = 0) :
    ∃! ξ : ℤ_[2], (quadPoly a b c).aeval ξ = 0 := by
  obtain ⟨k, hk⟩ := hb
  have hb_eq : b = 2 * k := by omega
  have hdisc_k : k ^ 2 - a * c = 0 := by
    have h4 : 4 * (k ^ 2 - a * c) = 0 := by
      calc
        4 * (k ^ 2 - a * c) = b ^ 2 - 4 * a * c := by rw [hb_eq]; ring
        _ = 0 := hdisc
    omega
  obtain ⟨ua, hua⟩ := odd_intCast_isUnit_padicInt ha
  set aInv : ℤ_[2] := ((ua⁻¹ : ℤ_[2]ˣ) : ℤ_[2])
  have ha_mul_inv : (a : ℤ_[2]) * aInv = 1 := by
    rw [← hua]
    exact ua.mul_inv
  have hinv_mul_a : aInv * (a : ℤ_[2]) = 1 := by
    rw [← hua]
    exact ua.inv_mul
  have ha_cast_ne : (a : ℤ_[2]) ≠ 0 := by
    rw [← hua]
    exact ua.ne_zero
  refine ⟨aInv * (-(k : ℤ_[2])), ?_, fun ξ hξ ↦ ?_⟩
  · have hmul : (a : ℤ_[2]) * (quadPoly a b c).aeval (aInv * (-(k : ℤ_[2]))) = 0 := by
      rw [quadPoly_aeval_completing_square hb_eq, hdisc_k, Int.cast_zero, sub_zero,
        ← mul_assoc, ha_mul_inv, one_mul, neg_add_cancel, zero_pow (by decide)]
    exact (mul_eq_zero.mp hmul).resolve_left ha_cast_ne
  · have hmul : (a : ℤ_[2]) * (quadPoly a b c).aeval ξ = 0 := by rw [hξ, mul_zero]
    rw [quadPoly_aeval_completing_square hb_eq, hdisc_k, Int.cast_zero, sub_zero,
      sq_eq_zero_iff] at hmul
    have hlin : (a : ℤ_[2]) * ξ = -(k : ℤ_[2]) := by linear_combination hmul
    calc
      ξ = (aInv * (a : ℤ_[2])) * ξ := by rw [hinv_mul_a, one_mul]
      _ = aInv * ((a : ℤ_[2]) * ξ) := by rw [mul_assoc]
      _ = aInv * (-(k : ℤ_[2])) := by rw [hlin]

/-- If $a$ is odd, $b$ is even, and
$b^2 - 4 a c = 0$, then the $2$-adic valuation tree of $a n^2 + b n + c$ has a unique infinite
branch. -/
theorem infSpecCor_unique_infiniteBranch {a b c : ℤ}
    (ha : Odd a) (hb : Even b) (hdisc : b ^ 2 - 4 * a * c = 0) :
    ∃! br : ℕ → ℕ, IsInfiniteBranch a b c br := by
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  obtain ⟨ξ, hξ, huniq⟩ := infSpecCor_unique_root ha hb hdisc
  refine ⟨fun i ↦ ξ.appr i,
    (isInfiniteBranch_iff_exists_root ha_ne).mpr ⟨ξ, hξ, fun _ ↦ rfl⟩, ?_⟩
  intro br hbr
  obtain ⟨ξ', hξ', happr⟩ := (isInfiniteBranch_iff_exists_root ha_ne).mp hbr
  have heq : ξ' = ξ := huniq ξ' hξ'
  subst heq
  exact funext happr

/-- If $a$ is odd, $b$ is even, and $b^2 - 4 a c = 0$, then the $2$-adic
valuation sequence of $a n^2 + b n + c$ is strictly unbounded (and in particular unbounded). -/
theorem infSpecCor_unbounded {a b c : ℤ}
    (ha : Odd a) (hb : Even b) (hdisc : b ^ 2 - 4 * a * c = 0) :
    IsStrictlyUnboundedValSeq a b c ∧ IsUnboundedValSeq (quadValSeq a b c) := by
  have ha_ne : a ≠ 0 := by
    rintro rfl
    exact Int.not_odd_zero ha
  obtain ⟨ξ, hξ, -⟩ := infSpecCor_unique_root ha hb hdisc
  exact strictlyUnbounded_of_root (quadPoly_ne_zero ha_ne) hξ

end InfSpec

end Papers.arxiv_2012_10332
