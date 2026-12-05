module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Haase, Jakub Różycki, "On the Expressiveness of Büchi Arithmetic", arXiv:2010.12892
(v3), https://arxiv.org/abs/2010.12892. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2010_12892.BuchiSyntax

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Expressive Completeness of the $\Sigma_2$-Fragment of Büchi Arithmetic

Formalizes Section 4 (*Expressive completeness of the $\Sigma_2$-fragment of Büchi arithmetic*,
lines 837–881 of `main.tex`, `arXiv:2010.12892v3`) of Haase and Różycki (2021):
- Existential $\Sigma_1$ digit-extraction formula `digitPosSigma1` ($\Phi_{p,j}(x, y)$,
  lines 850–853) and amended universal $\Pi_1$ digit-extraction formula `digitPosPi1` expressing
  that $x = p^m$ and the coefficient of $p^m$ in the base-$p$ expansion of $y$ is $j$
  ($0 \le j < p$).
- Source universal formula `sourceTildePhi_pj` (lines 865–868) together with compiling witness
  `erratum_sourceTildePhi_pj` showing that `sourceTildePhi_pj` is identically false (and in
  particular fails on the valid instance $(p, j, x, y) = (2, 0, 2, 4)$).
- Semantics- and prefix-class-preserving translations between `FirstOrder.Language.buchi`
  (`buchiStructureNat p`) and relational Büchi arithmetic `BuchiRelFormula`, mapping `IsUniversal`
  to `IsPi 1` and `IsExistsForall` to `IsSigma 2`.
- Collapse of the quantifier-alternation hierarchy in Büchi arithmetic (`2 ≤ p`):
  `mem_definableBA_iff_isPRecognizable` and Theorem 2 `sigmaTwoBA_eq_BA`
  ($\Sigma_2\text{-}\mathbf{BA}_p = \mathbf{BA}_p$, lines 879–881).

## Main declarations

- `Papers.arxiv_2010_12892.digitPosSigma1`,
  `Papers.arxiv_2010_12892.isSigma_one_digitPosSigma1`,
  `Papers.arxiv_2010_12892.realize_digitPosSigma1`,
  `Papers.arxiv_2010_12892.digitPosPi1`, `Papers.arxiv_2010_12892.isPi_one_digitPosPi1`,
  `Papers.arxiv_2010_12892.realize_digitPosPi1`.
- `Papers.arxiv_2010_12892.sourceTildePhi_pj`,
  `Papers.arxiv_2010_12892.erratum_sourceTildePhi_pj`.
- `Papers.arxiv_2010_12892.buchiFormulaToRel`,
  `Papers.arxiv_2010_12892.realize_buchiFormulaToRel`,
  `Papers.arxiv_2010_12892.relToBuchiFormula`,
  `Papers.arxiv_2010_12892.realize_relToBuchiFormula`.
- `Papers.arxiv_2010_12892.mem_definableBA_iff_isPRecognizable`,
  `Papers.arxiv_2010_12892.sigmaTwoBA_eq_BA`.

## Source correspondence

- `main.tex` (`arXiv:2010.12892v3`, Section 4, lines 837–881, Theorem 2 at lines 879–881).

## Formalization notes

- In Section 4 (lines 865–868), $\widetilde{\Phi}_{p,j}(x, y)$ places $\forall s\,\forall t\,
  \forall u\,\forall z$ outside the implication with the disjunct $z \ge x$ in the antecedent,
  making the formula identically false for all $p, j, x, y$ (choosing $(s, t, u, z) = (y, 0, 0, x)$
  satisfies $z \ge x$ while falsifying $\neg(s = y)$). In particular, on the valid instance
  $(p, j, x, y) = (2, 0, 2, 4)$ (`4 = 100₂` has digit `0` at `2¹ = 2`), `digitPosPi1` holds while
  `sourceTildePhi_pj` fails (`erratum_sourceTildePhi_pj`).
-/

@[expose] public section

namespace Papers.arxiv_2010_12892

open FirstOrder FirstOrder.Language FirstOrder.Buchi

/-! ### 1. $\Sigma_1$ and $\Pi_1$ Digit-Extraction Formulas -/

/-- Existential $\Sigma_1$ digit-extraction formula $\Phi_{p,j}(x, y)$ (Section 4, lines 850–853
of `main.tex`) for $0 \le j < p$:
$\exists t\,\exists u\,\exists z\,\exists w_1\,\exists w_2\colon P_p(x) \wedge
y = z + j \cdot x + t \wedge z + 1 + w_1 = x \wedge ((V_p(u, t) \wedge x + 1 + w_2 = u) \vee
t = 0)$. -/
def digitPosSigma1 {k : ℕ} (j : ℕ) (x y : LinTerm k) : BuchiRelFormula k :=
  let x5 := x.weakenLast.weakenLast.weakenLast.weakenLast.weakenLast
  let y5 := y.weakenLast.weakenLast.weakenLast.weakenLast.weakenLast
  let t : LinTerm (k + 5) :=
    .var (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k)))))
  let u : LinTerm (k + 5) :=
    .var (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last (k + 1)))))
  let z : LinTerm (k + 5) :=
    .var (Fin.castSucc (Fin.castSucc (Fin.last (k + 2))))
  let w₁ : LinTerm (k + 5) := .var (Fin.castSucc (Fin.last (k + 3)))
  let w₂ : LinTerm (k + 5) := .var (Fin.last (k + 4))
  .ex (.ex (.ex (.ex (.ex
    (.and (.powPred x5)
      (.and (.eq y5 (z + j • x5 + t))
        (.and (.eq (z + .ofConst 1 + w₁) x5)
          (.or (.and (.vpRel u t) (.eq (x5 + .ofConst 1 + w₂) u)) (.eq t 0)))))))))

/-- `digitPosSigma1 j x y` is syntactically $\Sigma_1$ (`IsSigma 1`). -/
theorem isSigma_one_digitPosSigma1 {k : ℕ} (j : ℕ) (x y : LinTerm k) :
    (digitPosSigma1 j x y).IsSigma 1 :=
  .ex (.ex (.ex (.ex (.ex (.of_qf
    (.and (.vpRel _ _)
      (.and (.eq _ _)
        (.and (.eq _ _)
          (.or (.and (.vpRel _ _) (.eq _ _)) (.eq _ _))))))))))

/-- Correctness of `digitPosSigma1` for every base `p ≥ 2` and digit `j < p`. -/
theorem realize_digitPosSigma1 {k : ℕ} {p : ℕ} (hp : 2 ≤ p) {j : ℕ} (hj : j < p)
    (x y : LinTerm k) (xs : Fin k → ℕ) :
    (digitPosSigma1 j x y).Realize p xs ↔
      (∃ m : ℕ, x.eval xs = p ^ m) ∧ (y.eval xs / x.eval xs) % p = j := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  simp only [digitPosSigma1, BuchiRelFormula.realize_ex, BuchiRelFormula.realize_and,
    BuchiRelFormula.realize_powPred hp, BuchiRelFormula.realize_eq, BuchiRelFormula.realize_or,
    BuchiRelFormula.realize_vpRel, LinTerm.eval_weakenLast, LinTerm.eval_add, LinTerm.eval_nsmul,
    LinTerm.eval_ofConst, LinTerm.eval_var, LinTerm.eval_zero, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro ⟨t, u, z, w₁, w₂, ⟨m, hx⟩, hy, hz, hcase⟩
    rw [hx] at hy hz hcase ⊢
    refine ⟨⟨m, rfl⟩, ?_⟩
    have hpm_pos : 0 < p ^ m := Nat.pow_pos hp0
    rcases hcase with ⟨⟨htpos, hu⟩, hxu⟩ | rfl
    · have hr : Nat.powVal p t = p ^ multiplicity p t :=
        Nat.powVal_eq_pow_multiplicity hp htpos
      rw [hr] at hu
      have hmr : m < multiplicity p t := (Nat.pow_lt_pow_iff_right hp1).mp (by omega)
      have hdvd_pm1 : p ^ (m + 1) ∣ t :=
        (Nat.pow_dvd_iff_le_powVal hp htpos (m + 1)).mpr
          (by rw [hr]; exact Nat.pow_le_pow_right hp0 (by omega))
      obtain ⟨a, ha⟩ := hdvd_pm1
      have hy' : y.eval xs = z + p ^ m * (p * a + j) := by
        calc y.eval xs = z + j * p ^ m + p ^ (m + 1) * a := by rw [hy, ha]
          _ = z + p ^ m * (p * a + j) := by rw [pow_succ']; ring
      rw [hy', Nat.add_mul_div_left _ _ hpm_pos, Nat.div_eq_of_lt (by omega : z < p ^ m),
        zero_add, mul_comm p a, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]
    · have hy' : y.eval xs = z + p ^ m * j := by rw [hy]; ring
      rw [hy', Nat.add_mul_div_left _ _ hpm_pos, Nat.div_eq_of_lt (by omega : z < p ^ m),
        zero_add, Nat.mod_eq_of_lt hj]
  · rintro ⟨⟨m, hx⟩, hdig⟩
    rw [hx] at hdig ⊢
    have hpm_pos : 0 < p ^ m := Nat.pow_pos hp0
    let r := y.eval xs % p ^ m
    let q := y.eval xs / p ^ m
    let c := q / p
    have hr_lt : r < p ^ m := Nat.mod_lt _ hpm_pos
    have hq_eq : q = p * c + j := by
      have h := Nat.div_add_mod q p
      dsimp only [c]; rw [hdig] at h; exact h.symm
    have hy_eq : y.eval xs = r + j * p ^ m + c * p ^ (m + 1) := by
      have h : p ^ m * q + r = y.eval xs := Nat.div_add_mod (y.eval xs) (p ^ m)
      rw [hq_eq] at h
      calc y.eval xs = p ^ m * (p * c + j) + r := h.symm
        _ = r + j * p ^ m + c * p ^ (m + 1) := by rw [pow_succ']; ring
    refine ⟨c * p ^ (m + 1), Nat.powVal p (c * p ^ (m + 1)), r, p ^ m - (r + 1), ?_⟩
    rcases eq_or_ne c 0 with hc0 | hc0
    · rw [hc0, zero_mul] at hy_eq ⊢
      exact ⟨0, ⟨m, rfl⟩, hy_eq, by omega, Or.inr rfl⟩
    · have ht_pos : 0 < c * p ^ (m + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hc0) (Nat.pow_pos hp0)
      have hle_u : p ^ (m + 1) ≤ Nat.powVal p (c * p ^ (m + 1)) :=
        (Nat.pow_dvd_iff_le_powVal hp ht_pos (m + 1)).mp ⟨c, by ring⟩
      have hpm_lt_u : p ^ m < Nat.powVal p (c * p ^ (m + 1)) :=
        lt_of_lt_of_le (Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self m)) hle_u
      refine ⟨Nat.powVal p (c * p ^ (m + 1)) - (p ^ m + 1), ⟨m, rfl⟩, hy_eq, by omega,
        Or.inl ⟨⟨ht_pos, rfl⟩, by omega⟩⟩

/-- Amended $\Pi_1$ digit-extraction formula replacing $\widetilde{\Phi}_{p,j}(x, y)$ (Section 4,
lines 865–868 of `main.tex`) for $0 \le j < p$:
$\forall z\,\forall t\,\forall u\,\forall w\colon P_p(x) \wedge
((y + w = j \cdot x) \to w = 0) \wedge
((y = z + j \cdot x + t \wedge \neg(z + w = x \to w = 0) \wedge V_p(u, t)) \to \neg(u = x))$. -/
def digitPosPi1 {k : ℕ} (j : ℕ) (x y : LinTerm k) : BuchiRelFormula k :=
  let x4 := x.weakenLast.weakenLast.weakenLast.weakenLast
  let y4 := y.weakenLast.weakenLast.weakenLast.weakenLast
  let z : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k))))
  let t : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.last (k + 1))))
  let u : LinTerm (k + 4) := .var (Fin.castSucc (Fin.last (k + 2)))
  let w : LinTerm (k + 4) := .var (Fin.last (k + 3))
  .all (.all (.all (.all
    (.and (.powPred x4)
      (.and
        (.imp (.eq (y4 + w) (j • x4)) (.eq w 0))
        (.imp
          (.and (.eq y4 (z + j • x4 + t))
            (.and (.not (.imp (.eq (z + w) x4) (.eq w 0))) (.vpRel u t)))
          (.not (.eq u x4))))))))

/-- `digitPosPi1 j x y` is syntactically $\Pi_1$ (`IsPi 1`). -/
theorem isPi_one_digitPosPi1 {k : ℕ} (j : ℕ) (x y : LinTerm k) :
    (digitPosPi1 j x y).IsPi 1 :=
  .all (.all (.all (.all (.of_qf
    (.and (.vpRel _ _)
      (.and (.imp (.eq _ _) (.eq _ _))
        (.imp (.and (.eq _ _) (.and (.not (.imp (.eq _ _) (.eq _ _))) (.vpRel _ _)))
          (.not (.eq _ _)))))))))

private lemma powVal_pow_mul_of_not_dvd {p m a : ℕ} (hp : 2 ≤ p) (hndvd : ¬ p ∣ a) :
    Nat.powVal p (p ^ m * a) = p ^ m := by
  induction m with
  | zero => simpa using Nat.powVal_eq_one_of_not_dvd hndvd
  | succ m ih => rw [pow_succ', mul_assoc, Nat.powVal_mul_left hp, ih]

/-- Correctness of `digitPosPi1` for every base `p ≥ 2` and digit `j < p`. -/
theorem realize_digitPosPi1 {k : ℕ} {p : ℕ} (hp : 2 ≤ p) {j : ℕ} (hj : j < p)
    (x y : LinTerm k) (xs : Fin k → ℕ) :
    (digitPosPi1 j x y).Realize p xs ↔
      (∃ m : ℕ, x.eval xs = p ^ m) ∧ (y.eval xs / x.eval xs) % p = j := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  simp only [digitPosPi1, BuchiRelFormula.realize_all, BuchiRelFormula.realize_and,
    BuchiRelFormula.realize_powPred hp, BuchiRelFormula.realize_imp, BuchiRelFormula.realize_eq,
    BuchiRelFormula.realize_not, BuchiRelFormula.realize_vpRel, LinTerm.eval_weakenLast,
    LinTerm.eval_add, LinTerm.eval_nsmul, LinTerm.eval_var, LinTerm.eval_zero,
    Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · intro hall
    obtain ⟨m, hx⟩ := (hall 0 0 0 0).1
    rw [hx] at hall ⊢
    refine ⟨⟨m, rfl⟩, ?_⟩
    have hpm_pos : 0 < p ^ m := Nat.pow_pos hp0
    let r := y.eval xs % p ^ m
    let q := y.eval xs / p ^ m
    let d := q % p
    let c := q / p
    have hr_lt : r < p ^ m := Nat.mod_lt _ hpm_pos
    have hd_lt : d < p := Nat.mod_lt _ hp0
    have hy_eq : y.eval xs = r + d * p ^ m + c * p ^ (m + 1) := by
      have h1 := Nat.div_add_mod (y.eval xs) (p ^ m)
      have h2 := Nat.div_add_mod q p
      dsimp only [q, r, d, c] at h1 h2 ⊢
      rw [← h2] at h1
      calc y.eval xs = p ^ m * (p * c + d) + r := h1.symm
        _ = r + d * p ^ m + c * p ^ (m + 1) := by rw [pow_succ']; ring
    have hle_y : j * p ^ m ≤ y.eval xs := by
      by_contra hlt; rw [not_le] at hlt
      have hw0 := (hall 0 0 0 (j * p ^ m - y.eval xs)).2.1 (by omega)
      omega
    change d = j
    rcases eq_or_ne c 0 with hc0 | hc0
    · rw [hc0, Nat.zero_mul, Nat.add_zero] at hy_eq
      have hj_le_d : j ≤ d := by
        by_contra hlt; rw [not_le] at hlt
        have h1 : (d + 1) * p ^ m ≤ j * p ^ m := Nat.mul_le_mul_right _ hlt
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      by_contra hne
      have hdj_pos : 0 < d - j := by omega
      have hdj_lt : d - j < p := by omega
      let t' := (d - j) * p ^ m
      have ht'_pos : 0 < t' := Nat.mul_pos hdj_pos hpm_pos
      have hu'_eq : Nat.powVal p t' = p ^ m := by
        dsimp only [t']
        rw [mul_comm]
        exact powVal_pow_mul_of_not_dvd hp (Nat.not_dvd_of_pos_of_lt hdj_pos hdj_lt)
      have hy_t' : y.eval xs = r + j * p ^ m + t' := by
        dsimp only [t']
        calc y.eval xs = r + (j + (d - j)) * p ^ m := by rw [hy_eq, Nat.add_sub_of_le hj_le_d]
          _ = r + j * p ^ m + (d - j) * p ^ m := by ring
      have hnot_eq := (hall r t' (Nat.powVal p t') (p ^ m - r)).2.2
        ⟨hy_t', ⟨fun himp ↦ by have := himp (by omega); omega, ⟨ht'_pos, rfl⟩⟩⟩
      exact hnot_eq hu'_eq
    · by_contra hne
      let k' := c * p + d - j
      have hk'_pos : 0 < k' := by
        have hcp : p ≤ c * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hc0)
        omega
      let t' := k' * p ^ m
      have ht'_pos : 0 < t' := Nat.mul_pos hk'_pos hpm_pos
      have hy_t' : y.eval xs = r + j * p ^ m + t' := by
        dsimp only [t', k']
        have hcp : j ≤ c * p + d := by
          have : p ≤ c * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hc0)
          omega
        calc y.eval xs = r + (c * p + d) * p ^ m := by rw [hy_eq, pow_succ']; ring
          _ = r + (j + (c * p + d - j)) * p ^ m := by rw [Nat.add_sub_of_le hcp]
          _ = r + j * p ^ m + (c * p + d - j) * p ^ m := by ring
      have hnot_dvd : ¬ p ∣ k' := by
        rintro ⟨a, ha⟩
        have hcp : j ≤ c * p + d := by
          have : p ≤ c * p := Nat.le_mul_of_pos_left p (Nat.pos_of_ne_zero hc0)
          omega
        have ha' : c * p + d = j + p * a := by omega
        have hmod := congrArg (· % p) ha'
        rw [mul_comm c p, Nat.mul_add_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt hj] at hmod
        exact hne hmod
      have hu'_eq : Nat.powVal p t' = p ^ m := by
        dsimp only [t']
        rw [mul_comm]
        exact powVal_pow_mul_of_not_dvd hp hnot_dvd
      have hnot_eq := (hall r t' (Nat.powVal p t') (p ^ m - r)).2.2
        ⟨hy_t', ⟨fun himp ↦ by have := himp (by omega); omega, ⟨ht'_pos, rfl⟩⟩⟩
      exact hnot_eq hu'_eq
  · rintro ⟨⟨m, hx⟩, hdig⟩ z t u w
    rw [hx] at hdig ⊢
    have hpm_pos : 0 < p ^ m := Nat.pow_pos hp0
    let r := y.eval xs % p ^ m
    let q := y.eval xs / p ^ m
    let c := q / p
    have hr_lt : r < p ^ m := Nat.mod_lt _ hpm_pos
    have hq_eq : q = p * c + j := by
      have h := Nat.div_add_mod q p
      dsimp only [c]; rw [hdig] at h; exact h.symm
    have hy_eq : y.eval xs = r + j * p ^ m + c * p ^ (m + 1) := by
      have h : p ^ m * q + r = y.eval xs := Nat.div_add_mod (y.eval xs) (p ^ m)
      rw [hq_eq] at h
      calc y.eval xs = p ^ m * (p * c + j) + r := h.symm
        _ = r + j * p ^ m + c * p ^ (m + 1) := by rw [pow_succ']; ring
    refine ⟨⟨m, rfl⟩, fun hw ↦ ?_, ?_⟩
    · rw [hy_eq] at hw
      have hpos1 : 0 ≤ r := Nat.zero_le r
      have hpos2 : 0 ≤ c * p ^ (m + 1) := Nat.zero_le _
      omega
    rintro ⟨hy_zt, hzw, ⟨htpos, hu⟩⟩ hupm
    have hz_lt : z < p ^ m := by
      by_contra hle; rw [not_lt] at hle
      have hw0 : w = 0 := by omega
      exact hzw fun _ ↦ hw0
    rw [hupm] at hu
    obtain ⟨b, hb⟩ := hu ▸ Nat.powVal_dvd p t
    have hzt_eq : z + p ^ m * b = r + p ^ m * (c * p) := by
      have h : z + j * p ^ m + t = r + j * p ^ m + c * p ^ (m + 1) := hy_zt.symm.trans hy_eq
      rw [hb, pow_succ', show c * (p * p ^ m) = p ^ m * (c * p) by ring] at h
      omega
    have hb_eq : b = c * p := by
      have hdiv := congrArg (· / p ^ m) hzt_eq
      rw [Nat.add_mul_div_left _ _ hpm_pos, Nat.div_eq_of_lt hz_lt, zero_add,
        Nat.add_mul_div_left _ _ hpm_pos, Nat.div_eq_of_lt hr_lt, zero_add] at hdiv
      exact hdiv
    have hc_pos : 0 < c := by
      rcases eq_or_ne c 0 with hc0 | hc0
      · rw [hc0, zero_mul] at hb_eq
        simp [hb_eq] at hb
        omega
      · exact Nat.pos_of_ne_zero hc0
    have hdvd_pm1 : p ^ (m + 1) ∣ t := ⟨c, by rw [hb, hb_eq, pow_succ']; ring⟩
    have hle_pm1 : p ^ (m + 1) ≤ Nat.powVal p t :=
      (Nat.pow_dvd_iff_le_powVal hp htpos (m + 1)).mp hdvd_pm1
    rw [← hu] at hle_pm1
    have hlt_pm1 : p ^ m < p ^ (m + 1) := Nat.pow_lt_pow_right hp1 (Nat.lt_succ_self m)
    omega

/-! ### 2. Witness for $\widetilde{\Phi}_{p,j}(x, y)$ (Lines 865–868 of `main.tex`) -/

/-- Source universal formula $\widetilde{\Phi}_{p,j}(x, y)$ from Section 4 (lines 865–868 of
`main.tex`):
$P_p(x) \wedge \forall s\,\forall t\,\forall u\,\forall z\colon
((\neg(s = z + j \cdot x + t) \vee x \le z \vee ((\neg V_p(u, t) \vee u \le x) \wedge
\neg(t = 0))) \to \neg(s = y))$. -/
def sourceTildePhi_pj {k : ℕ} (j : ℕ) (x y : LinTerm k) : BuchiRelFormula k :=
  let x4 := x.weakenLast.weakenLast.weakenLast.weakenLast
  let y4 := y.weakenLast.weakenLast.weakenLast.weakenLast
  let s : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k))))
  let t : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.last (k + 1))))
  let u : LinTerm (k + 4) := .var (Fin.castSucc (Fin.last (k + 2)))
  let z : LinTerm (k + 4) := .var (Fin.last (k + 3))
  .and (.powPred x)
    (.all (.all (.all (.all
      (.imp
        (.or (.not (.eq s (z + j • x4 + t)))
          (.or (.leEx x4 z)
            (.and (.or (.not (.vpRel u t)) (.leEx u x4)) (.not (.eq t 0)))))
        (.not (.eq s y4)))))))

/-- Witness for $\widetilde{\Phi}_{p,j}(x, y)$ (Section 4, lines 865–868 of `main.tex`):
- On the valid instance $(p, j, x, y) = (2, 0, 2, 4)$ (`4 = 100₂` has digit `0` at `2¹ = 2`),
  `digitPosPi1` holds whereas `sourceTildePhi_pj` fails.
- More generally, `sourceTildePhi_pj` is identically false for all `p, j, x, y`, since
  instantiating `(s, t, u, z) = (y, 0, 0, x)` satisfies `x ≤ z` while falsifying `¬(s = y)`. -/
theorem erratum_sourceTildePhi_pj :
    (digitPosPi1 0 (LinTerm.ofConst 2) (LinTerm.ofConst 4)).Realize 2 Fin.elim0 ∧
      ¬ (sourceTildePhi_pj 0 (LinTerm.ofConst 2) (LinTerm.ofConst 4)).Realize 2 Fin.elim0 ∧
      ∀ p j x y : ℕ,
        ¬ (sourceTildePhi_pj j (LinTerm.ofConst x) (LinTerm.ofConst y)).Realize p
          Fin.elim0 := by
  have hfalse : ∀ p j x y : ℕ,
      ¬ (sourceTildePhi_pj j (LinTerm.ofConst x) (LinTerm.ofConst y)).Realize p Fin.elim0 := by
    intro p j x y h
    simp only [sourceTildePhi_pj, BuchiRelFormula.realize_and, BuchiRelFormula.realize_all,
      BuchiRelFormula.realize_imp, BuchiRelFormula.realize_or, BuchiRelFormula.realize_not,
      BuchiRelFormula.realize_eq, BuchiRelFormula.realize_leEx, LinTerm.eval_weakenLast,
      LinTerm.eval_ofConst, LinTerm.eval_var, Fin.snoc_castSucc, Fin.snoc_last] at h
    exact h.2 y 0 0 x (Or.inr (Or.inl le_rfl)) rfl
  refine ⟨?_, hfalse 2 0 2 4, hfalse⟩
  rw [realize_digitPosPi1 le_rfl (by decide)]
  exact ⟨⟨1, by decide⟩, by decide⟩

/-! ### 3. Translation Between `Language.buchi` and `BuchiRelFormula` -/

/-- Renames free variables of a linear term `t : LinTerm k` along `ρ : Fin k → Fin k'`. -/
def renameLinTerm {k k' : ℕ} (ρ : Fin k → Fin k') (t : LinTerm k) : LinTerm k' where
  const := t.const
  coeff j := ∑ i : Fin k, if ρ i = j then t.coeff i else 0

private lemma eval_renameLinTerm {k k' : ℕ} (ρ : Fin k → Fin k') (t : LinTerm k)
    (ys : Fin k' → ℕ) :
    (renameLinTerm ρ t).eval ys = t.eval (ys ∘ ρ) := by
  change (renameLinTerm ρ t).const + ∑ j : Fin k', (renameLinTerm ρ t).coeff j * ys j =
    t.const + ∑ i : Fin k, t.coeff i * ys (ρ i)
  simp only [renameLinTerm, Finset.sum_mul]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Lifts a variable renaming `ρ : Fin k → Fin k'` across one bound variable. -/
def liftFinMap {k k' : ℕ} (ρ : Fin k → Fin k') : Fin (k + 1) → Fin (k' + 1) :=
  Fin.lastCases (Fin.last k') (fun i ↦ (ρ i).castSucc)

private lemma snoc_comp_liftFinMap {k k' : ℕ} (ρ : Fin k → Fin k') (ys : Fin k' → ℕ) (z : ℕ) :
    (Fin.snoc ys z) ∘ liftFinMap ρ = Fin.snoc (ys ∘ ρ) z := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [liftFinMap]
  · simp [liftFinMap]

/-- Renames free variables of a `BuchiRelFormula k` along `ρ : Fin k → Fin k'`. -/
def renameFormula :
    ∀ {k k' : ℕ}, (Fin k → Fin k') → BuchiRelFormula k → BuchiRelFormula k'
  | _, _, _, .falsum => .falsum
  | _, _, _, .verum => .verum
  | _, _, ρ, .eq t₁ t₂ => .eq (renameLinTerm ρ t₁) (renameLinTerm ρ t₂)
  | _, _, ρ, .vpRel t₁ t₂ => .vpRel (renameLinTerm ρ t₁) (renameLinTerm ρ t₂)
  | _, _, ρ, .not φ => .not (renameFormula ρ φ)
  | _, _, ρ, .and φ ψ => .and (renameFormula ρ φ) (renameFormula ρ ψ)
  | _, _, ρ, .or φ ψ => .or (renameFormula ρ φ) (renameFormula ρ ψ)
  | _, _, ρ, .imp φ ψ => .imp (renameFormula ρ φ) (renameFormula ρ ψ)
  | _, _, ρ, .ex φ => .ex (renameFormula (liftFinMap ρ) φ)
  | _, _, ρ, .all φ => .all (renameFormula (liftFinMap ρ) φ)

/-- Variable renaming preserves `BuchiRelFormula.IsQF`. -/
lemma isQF_renameFormula :
    ∀ {k k' : ℕ} (ρ : Fin k → Fin k') {φ : BuchiRelFormula k},
      φ.IsQF → (renameFormula ρ φ).IsQF
  | _, _, _, .falsum, _ => .falsum
  | _, _, _, .verum, _ => .verum
  | _, _, _, .eq _ _, _ => .eq _ _
  | _, _, _, .vpRel _ _, _ => .vpRel _ _
  | _, _, ρ, .not _, h => by cases h with | not h' => exact .not (isQF_renameFormula ρ h')
  | _, _, ρ, .and _ _, h => by
    cases h with | and h₁ h₂ => exact .and (isQF_renameFormula ρ h₁) (isQF_renameFormula ρ h₂)
  | _, _, ρ, .or _ _, h => by
    cases h with | or h₁ h₂ => exact .or (isQF_renameFormula ρ h₁) (isQF_renameFormula ρ h₂)
  | _, _, ρ, .imp _ _, h => by
    cases h with | imp h₁ h₂ => exact .imp (isQF_renameFormula ρ h₁) (isQF_renameFormula ρ h₂)

private lemma realize_renameFormula (p : ℕ) :
    ∀ {k k' : ℕ} (ρ : Fin k → Fin k') (φ : BuchiRelFormula k) (ys : Fin k' → ℕ),
      (renameFormula ρ φ).Realize p ys ↔ φ.Realize p (ys ∘ ρ)
  | _, _, _, .falsum, _ => Iff.rfl
  | _, _, _, .verum, _ => Iff.rfl
  | _, _, ρ, .eq t₁ t₂, ys => by
    simp only [renameFormula, BuchiRelFormula.realize_eq, eval_renameLinTerm]
  | _, _, ρ, .vpRel t₁ t₂, ys => by
    simp only [renameFormula, BuchiRelFormula.realize_vpRel, eval_renameLinTerm]
  | _, _, ρ, .not φ, ys => not_congr (realize_renameFormula p ρ φ ys)
  | _, _, ρ, .and φ ψ, ys =>
    and_congr (realize_renameFormula p ρ φ ys) (realize_renameFormula p ρ ψ ys)
  | _, _, ρ, .or φ ψ, ys =>
    or_congr (realize_renameFormula p ρ φ ys) (realize_renameFormula p ρ ψ ys)
  | _, _, ρ, .imp φ ψ, ys =>
    imp_congr (realize_renameFormula p ρ φ ys) (realize_renameFormula p ρ ψ ys)
  | _, _, ρ, .ex φ, ys =>
    exists_congr fun z ↦ by
      rw [realize_renameFormula p (liftFinMap ρ) φ (Fin.snoc ys z), snoc_comp_liftFinMap]
  | _, _, ρ, .all φ, ys =>
    forall_congr' fun z ↦ by
      rw [realize_renameFormula p (liftFinMap ρ) φ (Fin.snoc ys z), snoc_comp_liftFinMap]

/-- Left variable embedding `Fin (k + m₁) → Fin (k + (m₁ + m₂))`. -/
def leftEmbed (k m₁ m₂ : ℕ) : Fin (k + m₁) → Fin (k + (m₁ + m₂)) :=
  Fin.addCases (fun i ↦ Fin.castAdd (m₁ + m₂) i)
    (fun j ↦ Fin.natAdd k (Fin.castAdd m₂ j))

/-- Right variable embedding `Fin (k + m₂) → Fin (k + (m₁ + m₂))`. -/
def rightEmbed (k m₁ m₂ : ℕ) : Fin (k + m₂) → Fin (k + (m₁ + m₂)) :=
  Fin.addCases (fun i ↦ Fin.castAdd (m₁ + m₂) i)
    (fun j ↦ Fin.natAdd k (Fin.natAdd m₁ j))

private lemma append_comp_leftEmbed {k m₁ m₂ : ℕ} (xs : Fin k → ℕ) (ys : Fin (m₁ + m₂) → ℕ) :
    (Fin.append xs ys) ∘ leftEmbed k m₁ m₂ =
      Fin.append xs (fun j : Fin m₁ ↦ ys (Fin.castAdd m₂ j)) := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp [leftEmbed]
  · simp [leftEmbed]

private lemma append_comp_rightEmbed {k m₁ m₂ : ℕ} (xs : Fin k → ℕ) (ys : Fin (m₁ + m₂) → ℕ) :
    (Fin.append xs ys) ∘ rightEmbed k m₁ m₂ =
      Fin.append xs (fun j : Fin m₂ ↦ ys (Fin.natAdd m₁ j)) := by
  ext idx
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
  · simp [rightEmbed]
  · simp [rightEmbed]

/-- Prefixes `m` universal quantifiers onto `φ : BuchiRelFormula (k + m)`. -/
def allsN : ∀ {k : ℕ} (m : ℕ), BuchiRelFormula (k + m) → BuchiRelFormula k
  | _, 0, φ => φ
  | _, m + 1, φ => allsN m φ.all

private lemma isPi_one_allsN :
    ∀ {k m : ℕ} {φ : BuchiRelFormula (k + m)}, φ.IsPi 1 → (allsN m φ).IsPi 1
  | _, 0, _, h => h
  | _, m + 1, _, h => isPi_one_allsN (m := m) (.all h)

private lemma snoc_append_nat {k m : ℕ} (xs : Fin k → ℕ) (ys : Fin m → ℕ) (y : ℕ) :
    Fin.snoc (Fin.append xs ys) y = Fin.append xs (Fin.snoc ys y) := by
  ext i
  refine Fin.lastCases ?_ (Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_)) i
  · rw [Fin.snoc_last,
      show (Fin.last (k.add m) : Fin (k.add m + 1)) = Fin.natAdd k (Fin.last m) by ext; rfl,
      Fin.append_right, Fin.snoc_last]
  · rw [Fin.snoc_castSucc,
      show (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a by ext; rfl,
      Fin.append_left, Fin.append_left]
  · rw [Fin.snoc_castSucc,
      show (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc by ext; rfl,
      Fin.append_right, Fin.append_right, Fin.snoc_castSucc]

private lemma realize_allsN (p : ℕ) :
    ∀ {k m : ℕ} (φ : BuchiRelFormula (k + m)) (xs : Fin k → ℕ),
      (allsN m φ).Realize p xs ↔ ∀ ys : Fin m → ℕ, φ.Realize p (Fin.append xs ys)
  | _, 0, φ, xs => by
    have happ (ys : Fin 0 → ℕ) : Fin.append xs ys = xs := by
      ext i; simpa using Fin.append_left xs ys i
    exact ⟨fun h ys ↦ by rw [happ ys]; exact h, fun h ↦ by have h0 := h Fin.elim0; rwa [happ] at h0⟩
  | _, m + 1, φ, xs => by
    rw [allsN, realize_allsN p φ.all xs]
    simp only [BuchiRelFormula.realize_all]
    exact ⟨fun h zs ↦ by
      have h' := h (Fin.init zs) (zs (Fin.last m))
      rwa [snoc_append_nat, Fin.snoc_init_self] at h',
      fun h ys y ↦ by rw [snoc_append_nat]; exact h (Fin.snoc ys y)⟩

/-- Compiled representation of a `Language.buchi` term via auxiliary `V_p`-graph variables. -/
structure CompiledTerm (k : ℕ) where
  /-- Number of auxiliary `V_p`-graph variables. -/
  numVars : ℕ
  /-- Quantifier-free formula asserting that each auxiliary variable equals its `V_p` term. -/
  cond : BuchiRelFormula (k + numVars)
  /-- Proof that `cond` is quantifier-free. -/
  cond_isQF : cond.IsQF
  /-- Resulting linear term over the original and auxiliary variables. -/
  term : LinTerm (k + numVars)

/-- Compiles a `Language.buchi.Term (Empty ⊕ Fin k)` into `CompiledTerm k`. -/
def compileTerm {k : ℕ} : Language.buchi.Term (Empty ⊕ Fin k) → CompiledTerm k
  | .var (.inl e) => e.elim
  | .var (.inr i) =>
    { numVars := 0
      cond := .verum
      cond_isQF := .verum
      term := .var (Fin.castAdd 0 i) }
  | .func .zero _ =>
    { numVars := 0
      cond := .verum
      cond_isQF := .verum
      term := 0 }
  | .func .succ ts =>
    let c := compileTerm (ts 0)
    { numVars := c.numVars
      cond := c.cond
      cond_isQF := c.cond_isQF
      term := c.term + .ofConst 1 }
  | .func .add ts =>
    let c₁ := compileTerm (ts 0)
    let c₂ := compileTerm (ts 1)
    let ρ₁ := leftEmbed k c₁.numVars c₂.numVars
    let ρ₂ := rightEmbed k c₁.numVars c₂.numVars
    { numVars := c₁.numVars + c₂.numVars
      cond := .and (renameFormula ρ₁ c₁.cond) (renameFormula ρ₂ c₂.cond)
      cond_isQF := .and (isQF_renameFormula ρ₁ c₁.cond_isQF) (isQF_renameFormula ρ₂ c₂.cond_isQF)
      term := renameLinTerm ρ₁ c₁.term + renameLinTerm ρ₂ c₂.term }
  | .func .vp ts =>
    let c := compileTerm (ts 0)
    let v : LinTerm (k + c.numVars + 1) := .var (Fin.last (k + c.numVars))
    let t' := c.term.weakenLast
    { numVars := c.numVars + 1
      cond := .and (renameFormula Fin.castSucc c.cond)
        (.or (.and (.eq t' 0) (.eq v 0)) (.vpRel v t'))
      cond_isQF := .and (isQF_renameFormula Fin.castSucc c.cond_isQF)
        (.or (.and (.eq _ _) (.eq _ _)) (.vpRel _ _))
      term := v }

private lemma fin_snoc_append_last {k m : ℕ} (xs : Fin k → ℕ) (ys : Fin m → ℕ) (y : ℕ) :
    Fin.snoc (α := fun _ ↦ ℕ) (Fin.append xs ys) y (Fin.last (k + m)) = y :=
  Fin.snoc_last (α := fun _ ↦ ℕ) y (Fin.append xs ys)

private lemma compileTerm_spec (p : ℕ) {k : ℕ} (t : Language.buchi.Term (Empty ⊕ Fin k))
    (xs : Fin k → ℕ) :
    (∃ ys : Fin (compileTerm t).numVars → ℕ,
        (compileTerm t).cond.Realize p (Fin.append xs ys)) ∧
      (∀ ys : Fin (compileTerm t).numVars → ℕ,
        (compileTerm t).cond.Realize p (Fin.append xs ys) →
        (compileTerm t).term.eval (Fin.append xs ys) =
          @Term.realize Language.buchi ℕ (buchiStructureNat p) _ (Sum.elim Empty.elim xs) t) := by
  let _ := buchiStructureNat p
  induction t with
  | var a =>
    rcases a with e | i
    · exact e.elim
    · simp only [compileTerm]
      refine ⟨⟨Fin.elim0, trivial⟩, fun ys _ ↦ ?_⟩
      simp only [LinTerm.eval_var, Term.realize_var, Sum.elim_inr]
      exact Fin.append_left xs ys i
  | func f ts ih =>
    cases f with
    | zero =>
      simp only [compileTerm]
      refine ⟨⟨Fin.elim0, trivial⟩, fun ys _ ↦ ?_⟩
      rw [LinTerm.eval_zero, Subsingleton.elim ts default]
      rfl
    | succ =>
      obtain ⟨⟨ys₀, hys₀⟩, hval⟩ := ih 0
      simp only [compileTerm]
      refine ⟨⟨ys₀, hys₀⟩, fun ys hys ↦ ?_⟩
      change _ = Term.realize (Sum.elim Empty.elim xs) (succTerm (ts 0))
      simp [hval ys hys]
    | add =>
      obtain ⟨⟨ys₁, hys₁⟩, hval₁⟩ := ih 0
      obtain ⟨⟨ys₂, hys₂⟩, hval₂⟩ := ih 1
      simp only [compileTerm]
      refine ⟨⟨Fin.append ys₁ ys₂, ?_⟩, fun ys hys ↦ ?_⟩
      · simp only [BuchiRelFormula.realize_and, realize_renameFormula,
          append_comp_leftEmbed, append_comp_rightEmbed]
        have h1 : (fun j : Fin (compileTerm (ts 0)).numVars ↦
            Fin.append ys₁ ys₂ (Fin.castAdd (compileTerm (ts 1)).numVars j)) = ys₁ := by
          ext j; simp
        have h2 : (fun j : Fin (compileTerm (ts 1)).numVars ↦
            Fin.append ys₁ ys₂ (Fin.natAdd (compileTerm (ts 0)).numVars j)) = ys₂ := by
          ext j; simp
        rw [h1, h2]
        exact ⟨hys₁, hys₂⟩
      · simp only [BuchiRelFormula.realize_and, realize_renameFormula,
          LinTerm.eval_add, eval_renameLinTerm] at hys ⊢
        rw [append_comp_leftEmbed, append_comp_rightEmbed] at hys ⊢
        change _ = Term.realize (Sum.elim Empty.elim xs) (ts 0 + ts 1)
        simp [hval₁ _ hys.1, hval₂ _ hys.2]
    | vp =>
      obtain ⟨⟨ys₀, hys₀⟩, hval⟩ := ih 0
      let m := (compileTerm (ts 0)).numVars
      let cur := (compileTerm (ts 0)).term.eval (Fin.append xs ys₀)
      simp only [compileTerm]
      refine ⟨⟨Fin.snoc ys₀ (Nat.powVal p cur), ?_⟩, fun (ys : Fin (m + 1) → ℕ) hys ↦ ?_⟩
      · simp only [BuchiRelFormula.realize_and, BuchiRelFormula.realize_or,
          BuchiRelFormula.realize_eq, BuchiRelFormula.realize_vpRel, realize_renameFormula,
          ← snoc_append_nat, Fin.snoc_comp_castSucc, LinTerm.eval_weakenLast, LinTerm.eval_var,
          LinTerm.eval_zero]
        rw [fin_snoc_append_last]
        refine ⟨hys₀, ?_⟩
        rcases eq_or_ne cur 0 with h0 | hpos
        · exact Or.inl ⟨h0, by simp [cur, h0]⟩
        · exact Or.inr ⟨Nat.pos_of_ne_zero hpos, rfl⟩
      · simp only [BuchiRelFormula.realize_and, BuchiRelFormula.realize_or,
          BuchiRelFormula.realize_eq, BuchiRelFormula.realize_vpRel, realize_renameFormula,
          LinTerm.eval_var, LinTerm.eval_zero] at hys ⊢
        have hsnoc : Fin.append xs ys =
            Fin.snoc (Fin.append xs (Fin.init ys)) (ys (Fin.last m)) := by
          conv_lhs => rw [← Fin.snoc_init_self ys]
          rw [← snoc_append_nat]
        rw [hsnoc] at hys ⊢
        simp only [Fin.snoc_comp_castSucc, LinTerm.eval_weakenLast] at hys ⊢
        rw [fin_snoc_append_last] at hys ⊢
        have hev := hval (Fin.init ys) hys.1
        rw [hev] at hys
        change _ = Term.realize (Sum.elim Empty.elim xs) (vpTerm (ts 0))
        simp only [realize_vpTerm, buchiVp_buchiStructureNat]
        rcases hys.2 with ⟨h0, hv0⟩ | ⟨_, hvp⟩
        · rw [hv0, h0, Nat.powVal_zero]
        · exact hvp

/-- Compiled representation of a quantifier-free `Language.buchi` formula as an auxiliary
variable count `numVars`, a quantifier-free environment condition `cond`, and a quantifier-free
matrix `matrix`. -/
structure CompiledQF (k : ℕ) where
  /-- Number of auxiliary `V_p`-graph variables. -/
  numVars : ℕ
  /-- Quantifier-free formula asserting that each auxiliary variable equals its `V_p` term. -/
  cond : BuchiRelFormula (k + numVars)
  /-- Proof that `cond` is quantifier-free. -/
  cond_isQF : cond.IsQF
  /-- Quantifier-free matrix formula over the original and auxiliary variables. -/
  matrix : BuchiRelFormula (k + numVars)
  /-- Proof that `matrix` is quantifier-free. -/
  matrix_isQF : matrix.IsQF

/-- Universal prenex formula `∀ ys, cond → matrix` associated with `c : CompiledQF k`. -/
def CompiledQF.toFormula {k : ℕ} (c : CompiledQF k) : BuchiRelFormula k :=
  allsN c.numVars (.imp c.cond c.matrix)

private lemma isPi_one_compiledQF {k : ℕ} (c : CompiledQF k) : c.toFormula.IsPi 1 :=
  isPi_one_allsN (.of_qf (.imp c.cond_isQF c.matrix_isQF))

/-- Compiles a quantifier-free `Language.buchi` formula into `CompiledQF k`. -/
def compileQF {k : ℕ} : Language.buchi.BoundedFormula Empty k → CompiledQF k
  | .falsum =>
    { numVars := 0
      cond := .verum
      cond_isQF := .verum
      matrix := .falsum
      matrix_isQF := .falsum }
  | .equal t₁ t₂ =>
    let c₁ := compileTerm t₁
    let c₂ := compileTerm t₂
    let ρ₁ := leftEmbed k c₁.numVars c₂.numVars
    let ρ₂ := rightEmbed k c₁.numVars c₂.numVars
    { numVars := c₁.numVars + c₂.numVars
      cond := .and (renameFormula ρ₁ c₁.cond) (renameFormula ρ₂ c₂.cond)
      cond_isQF := .and (isQF_renameFormula ρ₁ c₁.cond_isQF) (isQF_renameFormula ρ₂ c₂.cond_isQF)
      matrix := .eq (renameLinTerm ρ₁ c₁.term) (renameLinTerm ρ₂ c₂.term)
      matrix_isQF := .eq _ _ }
  | .rel r _ => r.elim
  | .imp φ₁ φ₂ =>
    let c₁ := compileQF φ₁
    let c₂ := compileQF φ₂
    let ρ₁ := leftEmbed k c₁.numVars c₂.numVars
    let ρ₂ := rightEmbed k c₁.numVars c₂.numVars
    { numVars := c₁.numVars + c₂.numVars
      cond := .and (renameFormula ρ₁ c₁.cond) (renameFormula ρ₂ c₂.cond)
      cond_isQF := .and (isQF_renameFormula ρ₁ c₁.cond_isQF) (isQF_renameFormula ρ₂ c₂.cond_isQF)
      matrix := .imp (renameFormula ρ₁ c₁.matrix) (renameFormula ρ₂ c₂.matrix)
      matrix_isQF := .imp (isQF_renameFormula ρ₁ c₁.matrix_isQF)
        (isQF_renameFormula ρ₂ c₂.matrix_isQF) }
  | .all _ =>
    { numVars := 0
      cond := .verum
      cond_isQF := .verum
      matrix := .falsum
      matrix_isQF := .falsum }

private lemma compileQF_spec (p : ℕ) {k : ℕ} {φ : Language.buchi.BoundedFormula Empty k}
    (hqf : φ.IsQF) (xs : Fin k → ℕ) :
    (∃ ys : Fin (compileQF φ).numVars → ℕ,
        (compileQF φ).cond.Realize p (Fin.append xs ys)) ∧
      (∀ ys : Fin (compileQF φ).numVars → ℕ,
        (compileQF φ).cond.Realize p (Fin.append xs ys) →
        ((compileQF φ).matrix.Realize p (Fin.append xs ys) ↔
          @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k
            φ Empty.elim xs)) := by
  let _ := buchiStructureNat p
  induction hqf with
  | falsum =>
    simp only [compileQF]
    exact ⟨⟨Fin.elim0, trivial⟩, fun _ _ ↦ Iff.rfl⟩
  | @of_isAtomic _ hat =>
    cases hat with
    | @equal t₁ t₂ =>
      obtain ⟨⟨ys₁, hys₁⟩, hval₁⟩ := compileTerm_spec p t₁ xs
      obtain ⟨⟨ys₂, hys₂⟩, hval₂⟩ := compileTerm_spec p t₂ xs
      rw [Term.bdEqual]
      dsimp only [compileQF]
      refine ⟨⟨Fin.append ys₁ ys₂, ?_⟩, fun ys hys ↦ ?_⟩
      · simp only [BuchiRelFormula.realize_and, realize_renameFormula,
          append_comp_leftEmbed, append_comp_rightEmbed]
        have h1 : (fun j : Fin (compileTerm t₁).numVars ↦
            Fin.append ys₁ ys₂ (Fin.castAdd (compileTerm t₂).numVars j)) = ys₁ := by ext j; simp
        have h2 : (fun j : Fin (compileTerm t₂).numVars ↦
            Fin.append ys₁ ys₂ (Fin.natAdd (compileTerm t₁).numVars j)) = ys₂ := by ext j; simp
        rw [h1, h2]
        exact ⟨hys₁, hys₂⟩
      · simp only [BuchiRelFormula.realize_and, realize_renameFormula,
          BuchiRelFormula.realize_eq, eval_renameLinTerm] at hys ⊢
        rw [append_comp_leftEmbed, append_comp_rightEmbed] at hys ⊢
        rw [hval₁ _ hys.1, hval₂ _ hys.2]
        exact Iff.rfl
    | rel r _ => exact r.elim
  | imp h₁ h₂ ih₁ ih₂ =>
    obtain ⟨⟨ys₁, hys₁⟩, heqv₁⟩ := ih₁
    obtain ⟨⟨ys₂, hys₂⟩, heqv₂⟩ := ih₂
    simp only [compileQF]
    refine ⟨⟨Fin.append ys₁ ys₂, ?_⟩, fun ys hys ↦ ?_⟩
    · simp only [BuchiRelFormula.realize_and, realize_renameFormula,
        append_comp_leftEmbed, append_comp_rightEmbed]
      have h1 : (fun j : Fin (compileQF _).numVars ↦
          Fin.append ys₁ ys₂ (Fin.castAdd (compileQF _).numVars j)) = ys₁ := by ext j; simp
      have h2 : (fun j : Fin (compileQF _).numVars ↦
          Fin.append ys₁ ys₂ (Fin.natAdd (compileQF _).numVars j)) = ys₂ := by ext j; simp
      rw [h1, h2]
      exact ⟨hys₁, hys₂⟩
    · simp only [BuchiRelFormula.realize_and, realize_renameFormula,
        BuchiRelFormula.realize_imp, BoundedFormula.realize_imp] at hys ⊢
      rw [append_comp_leftEmbed, append_comp_rightEmbed] at hys ⊢
      exact imp_congr (heqv₁ _ hys.1) (heqv₂ _ hys.2)

private lemma realize_compileQF_toFormula (p : ℕ) {k : ℕ}
    {φ : Language.buchi.BoundedFormula Empty k} (hqf : φ.IsQF) (xs : Fin k → ℕ) :
    (compileQF φ).toFormula.Realize p xs ↔
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k φ Empty.elim xs := by
  obtain ⟨⟨ys₀, hys₀⟩, heqv⟩ := compileQF_spec p hqf xs
  rw [CompiledQF.toFormula, realize_allsN]
  exact ⟨fun h ↦ (heqv ys₀ hys₀).mp (h ys₀ hys₀), fun h ys hys ↦ (heqv ys hys).mpr h⟩

private def compileUniversal :
    ∀ {k : ℕ}, Language.buchi.BoundedFormula Empty k → BuchiRelFormula k
  | _, .all φ => (compileUniversal φ).all
  | _, φ => (compileQF φ).toFormula

private lemma isPi_one_compileUniversal {k : ℕ} {φ : Language.buchi.BoundedFormula Empty k}
    (hu : φ.IsUniversal) : (compileUniversal φ).IsPi 1 := by
  induction hu with
  | of_isQF hqf =>
    cases hqf with
    | falsum => simp only [compileUniversal]; exact isPi_one_compiledQF _
    | of_isAtomic hat =>
      cases hat with
      | equal => exact isPi_one_compiledQF _
      | rel r => exact r.elim
    | imp => simp only [compileUniversal]; exact isPi_one_compiledQF _
  | all _ ih => simp only [compileUniversal]; exact .all ih

private lemma realize_compileUniversal (p : ℕ) {k : ℕ}
    {φ : Language.buchi.BoundedFormula Empty k} (hu : φ.IsUniversal) (xs : Fin k → ℕ) :
    (compileUniversal φ).Realize p xs ↔
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k φ Empty.elim xs := by
  let _ := buchiStructureNat p
  induction hu with
  | of_isQF hqf =>
    cases hqf with
    | falsum => simp only [compileUniversal]; exact realize_compileQF_toFormula p .falsum xs
    | of_isAtomic hat =>
      cases hat with
      | equal t₁ t₂ =>
        exact realize_compileQF_toFormula p (BoundedFormula.IsAtomic.equal t₁ t₂).isQF xs
      | rel r => exact r.elim
    | imp h₁ h₂ =>
      simp only [compileUniversal]; exact realize_compileQF_toFormula p (.imp h₁ h₂) xs
  | all _ ih =>
    simp only [compileUniversal, BuchiRelFormula.realize_all, BoundedFormula.realize_all]
    exact forall_congr' fun z ↦ ih (Fin.snoc xs z)

private def compileExistsForall :
    ∀ {k : ℕ}, Language.buchi.BoundedFormula Empty k → BuchiRelFormula k
  | _, .imp (.all (.imp φ .falsum)) .falsum => (compileExistsForall φ).ex
  | _, φ => compileUniversal φ

private lemma compileExistsForall_of_isUniversal {k : ℕ}
    {φ : Language.buchi.BoundedFormula Empty k} (hu : φ.IsUniversal) :
    compileExistsForall φ = compileUniversal φ := by
  cases φ with
  | falsum | equal | rel | all => simp only [compileExistsForall]
  | imp a b =>
    cases a with
    | falsum | equal | rel | imp => simp only [compileExistsForall]
    | all c =>
      cases b with
      | falsum =>
        cases c with
        | falsum | equal | rel | all => simp only [compileExistsForall]
        | imp d e =>
          cases e with
          | falsum =>
            exfalso
            cases hu with
            | of_isQF hqf =>
              cases hqf with
              | of_isAtomic hat => cases hat
              | imp ha _ => cases ha with | @of_isAtomic _ hat => cases hat
          | equal | rel | imp | all => simp only [compileExistsForall]
      | equal | rel | imp | all => simp only [compileExistsForall]

private lemma isSigma_two_compileExistsForall {k : ℕ}
    {φ : Language.buchi.BoundedFormula Empty k} (hef : φ.IsExistsForall) :
    (compileExistsForall φ).IsSigma 2 := by
  induction hef with
  | of_isUniversal hu =>
    rw [compileExistsForall_of_isUniversal hu]
    exact .of_pi (isPi_one_compileUniversal hu)
  | ex _ ih => exact .ex ih

private lemma realize_compileExistsForall (p : ℕ) {k : ℕ}
    {φ : Language.buchi.BoundedFormula Empty k} (hef : φ.IsExistsForall) (xs : Fin k → ℕ) :
    (compileExistsForall φ).Realize p xs ↔
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k φ Empty.elim xs := by
  let _ := buchiStructureNat p
  induction hef with
  | of_isUniversal hu =>
    rw [compileExistsForall_of_isUniversal hu]
    exact realize_compileUniversal p hu xs
  | @ex _ ψ _ ih =>
    change (compileExistsForall ψ).ex.Realize p xs ↔
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty _ ψ.ex Empty.elim xs
    simp only [BuchiRelFormula.realize_ex, BoundedFormula.realize_ex]
    exact exists_congr fun z ↦ ih (Fin.snoc xs z)

/-- Translates an arbitrary first-order Büchi bounded formula `φ` into a relational Büchi formula
preserving realization in `buchiStructureNat p`. -/
def buchiFormulaToRel : ∀ {k : ℕ}, Language.buchi.BoundedFormula Empty k → BuchiRelFormula k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => (compileQF (.equal t₁ t₂)).toFormula
  | _, .rel r _ => r.elim
  | _, .imp φ ψ => .imp (buchiFormulaToRel φ) (buchiFormulaToRel ψ)
  | _, .all φ => .all (buchiFormulaToRel φ)

/-- `buchiFormulaToRel` preserves satisfaction in `buchiStructureNat p` for every `p`. -/
theorem realize_buchiFormulaToRel (p : ℕ) {k : ℕ}
    (φ : Language.buchi.BoundedFormula Empty k) (xs : Fin k → ℕ) :
    (buchiFormulaToRel φ).Realize p xs ↔
      @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k φ Empty.elim xs := by
  let _ := buchiStructureNat p
  induction φ with
  | falsum => rfl
  | equal t₁ t₂ =>
    exact realize_compileQF_toFormula p (BoundedFormula.IsAtomic.equal t₁ t₂).isQF xs
  | rel r _ => exact r.elim
  | imp φ ψ ih₁ ih₂ => exact imp_congr (ih₁ xs) (ih₂ xs)
  | all φ ih => exact forall_congr' fun z ↦ ih (Fin.snoc xs z)

/-- Auxiliary sum term $\sum_{i < n} c_i \cdot x_i$ in `Language.buchi.Term (Empty ⊕ Fin n)`. -/
def sumCoeffTerm : ∀ {n : ℕ}, (Fin n → ℕ) → Language.buchi.Term (Empty ⊕ Fin n)
  | 0, _ => 0
  | n + 1, c =>
    (sumCoeffTerm (Fin.init c)).relabel (Sum.map id Fin.castSucc) + c (Fin.last n) • &(Fin.last n)

private lemma realize_sumCoeffTerm (p : ℕ) :
    ∀ {n : ℕ} (c : Fin n → ℕ) (xs : Fin n → ℕ),
      @Term.realize Language.buchi ℕ (buchiStructureNat p) _
          (Sum.elim Empty.elim xs) (sumCoeffTerm c) =
        ∑ i : Fin n, c i * xs i
  | 0, _, _ => rfl
  | n + 1, c, xs => by
    let _ := buchiStructureNat p
    simp only [sumCoeffTerm, realize_add, buchiAdd_buchiStructureNat, Term.realize_relabel,
      realize_nsmul_buchiStructureNat, Function.comp_apply, Term.realize_var, Sum.elim_inr,
      Fin.sum_univ_castSucc]
    have hcomp : (Sum.elim Empty.elim xs) ∘ (Sum.map id Fin.castSucc) =
        Sum.elim Empty.elim (Fin.init xs) := by
      ext a
      rcases a with e | i
      · exact e.elim
      · rfl
    rw [hcomp, realize_sumCoeffTerm p (Fin.init c) (Fin.init xs)]
    rfl

/-- Translates a linear term `t : LinTerm k` into a `Language.buchi.Term (Empty ⊕ Fin k)`. -/
def linTermToBuchiTerm {k : ℕ} (t : LinTerm k) : Language.buchi.Term (Empty ⊕ Fin k) :=
  (t.const : Language.buchi.Term (Empty ⊕ Fin k)) + sumCoeffTerm t.coeff

/-- `linTermToBuchiTerm t` evaluates to `t.eval xs` in `buchiStructureNat p`. -/
theorem realize_linTermToBuchiTerm (p : ℕ) {k : ℕ} (t : LinTerm k) (xs : Fin k → ℕ) :
    @Term.realize Language.buchi ℕ (buchiStructureNat p) _
        (Sum.elim Empty.elim xs) (linTermToBuchiTerm t) =
      t.eval xs := by
  let _ := buchiStructureNat p
  change @Term.realize Language.buchi ℕ (buchiStructureNat p) _
      (Sum.elim Empty.elim xs) (linTermToBuchiTerm t) =
    t.const + ∑ i : Fin k, t.coeff i * xs i
  simp only [linTermToBuchiTerm, realize_add, buchiAdd_buchiStructureNat,
    realize_natCast_buchiStructureNat, realize_sumCoeffTerm]

/-- Translates a relational Büchi formula `φ : BuchiRelFormula k` into a first-order Büchi
bounded formula `Language.buchi.BoundedFormula Empty k`. -/
def relToBuchiFormula : ∀ {k : ℕ}, BuchiRelFormula k → Language.buchi.BoundedFormula Empty k
  | _, .falsum => ⊥
  | _, .verum => ⊤
  | _, .eq t₁ t₂ => linTermToBuchiTerm t₁ =' linTermToBuchiTerm t₂
  | _, .vpRel t₁ t₂ =>
    (∼(linTermToBuchiTerm t₂ =' 0)) ⊓
      (linTermToBuchiTerm t₁ =' vpTerm (linTermToBuchiTerm t₂))
  | _, .not φ => ∼(relToBuchiFormula φ)
  | _, .and φ ψ => relToBuchiFormula φ ⊓ relToBuchiFormula ψ
  | _, .or φ ψ => relToBuchiFormula φ ⊔ relToBuchiFormula ψ
  | _, .imp φ ψ => (relToBuchiFormula φ).imp (relToBuchiFormula ψ)
  | _, .ex φ => ∃' (relToBuchiFormula φ)
  | _, .all φ => ∀' (relToBuchiFormula φ)

/-- `relToBuchiFormula` preserves satisfaction in `buchiStructureNat p` for every `p`. -/
theorem realize_relToBuchiFormula (p : ℕ) {k : ℕ} (φ : BuchiRelFormula k) (xs : Fin k → ℕ) :
    @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty k
        (relToBuchiFormula φ) Empty.elim xs ↔
      φ.Realize p xs := by
  let _ := buchiStructureNat p
  induction φ with
  | falsum => rfl
  | verum => simp [relToBuchiFormula]
  | eq t₁ t₂ =>
    simp only [relToBuchiFormula, BoundedFormula.realize_bdEqual, realize_linTermToBuchiTerm,
      BuchiRelFormula.realize_eq]
  | vpRel t₁ t₂ =>
    simp only [relToBuchiFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
      BoundedFormula.realize_bdEqual, realize_zero, buchiZero_buchiStructureNat,
      realize_vpTerm, buchiVp_buchiStructureNat, realize_linTermToBuchiTerm,
      BuchiRelFormula.realize_vpRel, Nat.pos_iff_ne_zero]
  | not φ ih => exact not_congr (ih xs)
  | and φ ψ ih₁ ih₂ =>
    simp only [relToBuchiFormula, BoundedFormula.realize_inf, BuchiRelFormula.realize_and]
    exact and_congr (ih₁ xs) (ih₂ xs)
  | or φ ψ ih₁ ih₂ =>
    simp only [relToBuchiFormula, BoundedFormula.realize_sup, BuchiRelFormula.realize_or]
    exact or_congr (ih₁ xs) (ih₂ xs)
  | imp φ ψ ih₁ ih₂ =>
    simp only [relToBuchiFormula, BoundedFormula.realize_imp, BuchiRelFormula.realize_imp]
    exact imp_congr (ih₁ xs) (ih₂ xs)
  | ex φ ih =>
    simp only [relToBuchiFormula, BoundedFormula.realize_ex, BuchiRelFormula.realize_ex]
    exact exists_congr fun z ↦ ih (Fin.snoc xs z)
  | all φ ih =>
    simp only [relToBuchiFormula, BoundedFormula.realize_all, BuchiRelFormula.realize_all]
    exact forall_congr' fun z ↦ ih (Fin.snoc xs z)

/-! ### 4. Expressive Completeness of $\Sigma_2$-$\mathbf{BA}_p$ -/

private lemma definableSigmaTwo_of_isPRecognizable {p : ℕ} (hp : 2 ≤ p) {M : Set ℕ}
    (hrec : Nat.IsPRecognizable p {v : Fin 1 → ℕ | v 0 ∈ M}) :
    M ∈ definableSigmaBA p 2 := by
  rw [Nat.isPRecognizable_def] at hrec
  obtain ⟨σ, _, A, hA⟩ := hrec
  let ψ := FirstOrder.Buchi.dfaExistsForallFormula p 1 A
  refine ⟨compileExistsForall ψ,
    isSigma_two_compileExistsForall (FirstOrder.Buchi.isExistsForall_dfaExistsForallFormula p 1 A),
    fun x ↦ ?_⟩
  rw [realize_compileExistsForall p (FirstOrder.Buchi.isExistsForall_dfaExistsForallFormula p 1 A),
    ← FirstOrder.Buchi.mem_iff_realize_dfaExistsForallFormula hp A
      {v : Fin 1 → ℕ | v 0 ∈ M} hA ![x] ]
  exact Iff.rfl

/-- Characterization of sets of natural numbers definable in base-`p` Büchi arithmetic (`2 ≤ p`):
$M \in \mathbf{BA}_p$ if and only if $M$ (viewed as a unary relation) is $p$-recognizable. -/
theorem mem_definableBA_iff_isPRecognizable {p : ℕ} (hp : 2 ≤ p) (M : Set ℕ) :
    M ∈ definableBA p ↔ Nat.IsPRecognizable p {v : Fin 1 → ℕ | v 0 ∈ M} := by
  constructor
  · intro hM
    change M ∈ ⋃ i ≥ 1, {N : Set ℕ |
      ∃ φ : BuchiRelFormula 1, φ.IsSigma i ∧ ∀ x : ℕ, x ∈ N ↔ φ.Realize p ![x]} at hM
    simp only [Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq] at hM
    obtain ⟨i, _, φ, _, hφ⟩ := hM
    let ψ := relToBuchiFormula φ
    have hset : {v : Fin 1 → ℕ | v 0 ∈ M} =
        {v : Fin 1 → ℕ |
          @BoundedFormula.Realize Language.buchi ℕ (buchiStructureNat p) Empty 1
            ψ Empty.elim v} := by
      ext v
      have hv : v = ![v 0] := by ext j; fin_cases j; rfl
      simp only [ψ, realize_relToBuchiFormula]
      conv_lhs => rw [hv]
      conv_rhs => rw [hv]
      exact hφ (v 0)
    rw [hset]
    exact FirstOrder.Buchi.isPRecognizable_realize hp 1 ψ
  · intro hrec
    exact Set.mem_iUnion₂.mpr ⟨2, by decide, definableSigmaTwo_of_isPRecognizable hp hrec⟩

/-- **Theorem 2** (Section 4, lines 879–881 of `main.tex`, `2 ≤ p`):
the $\Sigma_2$-fragment of base-$p$ Büchi arithmetic is expressively complete:
$\Sigma_2\text{-}\mathbf{BA}_p = \mathbf{BA}_p$. -/
theorem sigmaTwoBA_eq_BA {p : ℕ} (hp : 2 ≤ p) :
    definableSigmaBA p 2 = definableBA p := by
  ext M
  refine ⟨fun hM ↦ Set.mem_iUnion₂.mpr ⟨2, by decide, hM⟩, fun hM ↦ ?_⟩
  exact definableSigmaTwo_of_isPRecognizable hp ((mem_definableBA_iff_isPRecognizable hp M).mp hM)

end Papers.arxiv_2010_12892
