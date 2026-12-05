module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Neha Elizabeth Thomas, K
   Vishnu Namboothiri, "A Menon-type Identity concerning Dirichlet characters and a
   generalization of the gcd function", arXiv:2005.12509, https://arxiv.org/abs/2005.12509.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2005_12509.Lemmas

/-!
# Generalized Menon-Type Dirichlet Character Identities

This module proves the Chinese Remainder multiplicativity of `menonCharSum`, the main generalized
Menon-type Dirichlet character identities (Theorems `\ref{theo1}` and `\ref{theo2}`), and their
$s = 1$ Zhao--Cao specializations from Sections 1 and 3 of `main.tex`
(`arXiv:2005.12509`):

1. **CRT multiplicativity**: `menonCharSum_chineseRemainderProd` proves that
   `menonCharSum s (r * t) (chineseRemainderProd hrt χ₁ χ₂)` factors as
   `menonCharSum s r χ₁ * menonCharSum s t χ₂` for coprime moduli $r, t \in \mathbb{N}$ and
   $1 \le s$.
2. **Primitive $s$-th power identity**: `theorem_1` evaluates `menonCharSum s n χ = Φ_s(n)` for a
   primitive Dirichlet character $\chi$ modulo an $s$-th power $n = r^s$, together with the $s = 1$
   Zhao--Cao corollary `theorem_1_zhao_cao`.
3. **General $s$-th power conductor identity**: `theorem_2` evaluates
   `menonCharSum s n χ = Φ_s(n) τ_s(n / d)` when $n = m^{qs}$ and $\chi$ has conductor $d = m^{ts}$
   ($1 \le t \le q$), together with the $s = 1$ Zhao--Cao power specialization
   `theorem_2_zhao_cao_pow`.

## Main declarations

- `Papers.arxiv_2005_12509.menonCharSum_chineseRemainderProd`: Chinese Remainder multiplicativity
  of `menonCharSum`.
- `Papers.arxiv_2005_12509.theorem_1`: generalized Menon identity for primitive Dirichlet
  characters modulo an $s$-th power $n = r^s$.
- `Papers.arxiv_2005_12509.theorem_1_zhao_cao`: specialization of `theorem_1` at $s = 1$
  recovering the Zhao--Cao identity for primitive characters.
- `Papers.arxiv_2005_12509.theorem_2`: generalized Menon identity for Dirichlet characters modulo
  $n = m^{qs}$ with conductor $d = m^{ts}$ ($1 \le t \le q$).
- `Papers.arxiv_2005_12509.theorem_2_zhao_cao_pow`: specialization of `theorem_2` at $s = 1$
  recovering the Zhao--Cao identity for $n = m^q$ and conductor $d = m^t$.

## Source correspondence

- `main.tex`, Section 1 & Section 3 (`arXiv:2005.12509`):
  - CRT multiplicativity of the Menon sum (`main.tex` lines 170--183):
    `menonCharSum_chineseRemainderProd`.
  - Theorem `\ref{theo1}` (`main.tex` lines 85--91, 169--207): `theorem_1`.
  - Zhao--Cao Theorem 1.1 specialization ($s = 1$, `main.tex` line 209 & eq. `\ref{zhao}`):
    `theorem_1_zhao_cao`.
  - Theorem `\ref{theo2}` (`main.tex` lines 92--97, 285--294): `theorem_2`.
  - Zhao--Cao Theorem 1.2 specialization ($s = 1$, `main.tex` line 283):
    `theorem_2_zhao_cao_pow`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2005_12509

open PaperLib

/-! ### Helper Lemmas -/

section Helpers

private lemma chineseRemainder_symm_val_mod {r t : ℕ} [NeZero r] [NeZero t] (hrt : r.Coprime t)
    (a : ZMod r) (b : ZMod t) :
    ((ZMod.chineseRemainder hrt).symm (a, b)).val % r = a.val ∧
      ((ZMod.chineseRemainder hrt).symm (a, b)).val % t = b.val := by
  let e := ZMod.chineseRemainder hrt
  set x := e.symm (a, b)
  have hex : e (x.val : ZMod (r * t)) = (a, b) := by
    rw [ZMod.natCast_zmod_val, e.apply_symm_apply]
  have ha : (x.val : ZMod r) = a := by
    have h1 : (e (x.val : ZMod (r * t))).1 = a := congrArg Prod.fst hex
    have h2 : (e (x.val : ZMod (r * t))).1 = (x.val : ZMod r) := by
      simpa only [Prod.fst_natCast] using congrArg Prod.fst (map_natCast e x.val)
    exact h2.symm.trans h1
  have hb : (x.val : ZMod t) = b := by
    have h1 : (e (x.val : ZMod (r * t))).2 = b := congrArg Prod.snd hex
    have h2 : (e (x.val : ZMod (r * t))).2 = (x.val : ZMod t) := by
      simpa only [Prod.snd_natCast] using congrArg Prod.snd (map_natCast e x.val)
    exact h2.symm.trans h1
  exact ⟨by rw [← ZMod.val_natCast, ha], by rw [← ZMod.val_natCast, hb]⟩

private lemma exists_primePow_split {m : ℕ} (hm : 1 < m) :
    ∃ p k m₂ : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m₂ ∧ m₂ < m ∧ p ^ k * m₂ = m ∧ (p ^ k).Coprime m₂ := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : m ≠ 1 := by omega
  set p := m.minFac
  have hp : p.Prime := Nat.minFac_prime hm1
  set k := m.factorization p
  set m₂ := m / p ^ k
  have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd hm0 (Nat.minFac_dvd m)
  have hsplit : p ^ k * m₂ = m := Nat.ordProj_mul_ordCompl_eq_self m p
  have hcop : (p ^ k).Coprime m₂ := (Nat.coprime_ordCompl hp hm0).pow_left k
  have hm₂_pos : 1 ≤ m₂ := Nat.ordCompl_pos p hm0
  have hpk_gt : 1 < p ^ k := Nat.one_lt_pow (by omega) hp.one_lt
  have hm₂_lt : m₂ < m := by
    calc
      m₂ = 1 * m₂ := (one_mul m₂).symm
      _ < p ^ k * m₂ := Nat.mul_lt_mul_of_pos_right hpk_gt hm₂_pos
      _ = m := hsplit
  exact ⟨p, k, m₂, hp, hk1, hm₂_pos, hm₂_lt, hsplit, hcop⟩

private lemma menonCharSum_cast {s n₁ n₂ : ℕ} (h : n₁ = n₂) (χ : DirichletCharacter ℂ n₁) :
    menonCharSum s n₂ (h ▸ χ) = menonCharSum s n₁ χ := by
  subst h
  rfl

private lemma isPrimitive_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (χ : DirichletCharacter ℂ n₁)
    (hχ : χ.IsPrimitive) :
    (h ▸ χ).IsPrimitive := by
  subst h
  exact hχ

private lemma conductor_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (χ : DirichletCharacter ℂ n₁) :
    (h ▸ χ).conductor = χ.conductor := by
  subst h
  rfl

private lemma menonCharSum_one_left {n : ℕ} (χ : DirichletCharacter ℂ n) :
    menonCharSum 1 n χ = ∑ k ∈ Finset.Icc 1 n, (Nat.gcd (k - 1) n : ℂ) * χ k := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hcongr :
      ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.genGcd 1 k n = 1),
          (Nat.genGcd 1 (k - 1) n : ℂ) * χ k =
        ∑ k ∈ (Finset.Icc 1 n).filter (fun k ↦ Nat.gcd k n = 1),
          (Nat.gcd (k - 1) n : ℂ) * χ k := by
    refine Finset.sum_congr ?_ fun k _ ↦ ?_
    · ext k
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [Nat.genGcd_one_left (Or.inr hn0)]
    · rw [Nat.genGcd_one_left (Or.inr hn0)]
  rw [menonCharSum_def, hcongr]
  refine Finset.sum_filter_of_ne fun k _ hne ↦ ?_
  have hχk : χ (k : ZMod n) ≠ 0 := right_ne_zero_of_mul hne
  have hunit : IsUnit (k : ZMod n) := (MulChar.apply_ne_zero_iff (χ := χ)).mp hχk
  exact ((ZMod.isUnit_iff_coprime k n).mp hunit).gcd_eq_one

end Helpers

/-! ### Main Theorems and Specializations -/

section MainTheorems

/-- Chinese Remainder multiplicativity of `menonCharSum`: for $1 \le s$, coprime moduli
$r, t \in \mathbb{N}$, and Dirichlet characters $\chi_1$ modulo $r$ and $\chi_2$ modulo $t$,
`menonCharSum s (r * t) (chineseRemainderProd hrt χ₁ χ₂)` equals
`menonCharSum s r χ₁ * menonCharSum s t χ₂`. -/
theorem menonCharSum_chineseRemainderProd {s r t : ℕ} (hs : 1 ≤ s) (hrt : r.Coprime t)
    (χ₁ : DirichletCharacter ℂ r) (χ₂ : DirichletCharacter ℂ t) :
    menonCharSum s (r * t) (DirichletCharacter.chineseRemainderProd hrt χ₁ χ₂) =
      menonCharSum s r χ₁ * menonCharSum s t χ₂ := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [← menonCharSum_cast (zero_mul t) _, menonCharSum_zero_right, menonCharSum_zero_right,
      zero_mul]
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [← menonCharSum_cast (mul_zero r) _, menonCharSum_zero_right, menonCharSum_zero_right,
      mul_zero]
  let hne_r : NeZero r := ⟨hr0⟩
  let hne_t : NeZero t := ⟨ht0⟩
  let hne_rt : NeZero (r * t) := ⟨mul_ne_zero hr0 ht0⟩
  let e := ZMod.chineseRemainder hrt
  let F : ZMod (r * t) → ℂ := fun x ↦
    if Nat.genGcd s x.val (r * t) = 1 then
      (Nat.genGcd s (x - 1).val (r * t) : ℂ) *
        DirichletCharacter.chineseRemainderProd hrt χ₁ χ₂ x
    else 0
  rw [menonCharSum_eq_sum_zmod hs, menonCharSum_eq_sum_zmod hs, menonCharSum_eq_sum_zmod hs]
  change ∑ x : ZMod (r * t), F x = _
  rw [← Equiv.sum_comp e.symm.toEquiv F]
  change ∑ p : ZMod r × ZMod t, F (e.symm p) = _
  have hcongr :
      ∑ p : ZMod r × ZMod t, F (e.symm p) =
        ∑ p : ZMod r × ZMod t,
          (if Nat.genGcd s p.1.val r = 1 then
            (Nat.genGcd s (p.1 - 1).val r : ℂ) * χ₁ p.1
          else 0) *
            (if Nat.genGcd s p.2.val t = 1 then
              (Nat.genGcd s (p.2 - 1).val t : ℂ) * χ₂ p.2
            else 0) := by
    refine Finset.sum_congr rfl fun ⟨a, b⟩ _ ↦ ?_
    dsimp only [F]
    have hval := chineseRemainder_symm_val_mod hrt a b
    have hsub_eq : e.symm (a, b) - 1 = e.symm (a - 1, b - 1) := by
      have h1 : ((a, b) - (1 : ZMod r × ZMod t)) = (a - 1, b - 1) := rfl
      rw [← map_one e.symm, ← map_sub, h1]
    have hval_sub := chineseRemainder_symm_val_mod hrt (a - 1) (b - 1)
    have hcond :
        Nat.genGcd s (e.symm (a, b)).val (r * t) = 1 ↔
          Nat.genGcd s a.val r = 1 ∧ Nat.genGcd s b.val t = 1 := by
      rw [Nat.genGcd_mul_eq_one_iff_of_coprime hs hrt, ← Nat.genGcd_mod_left hs hr0,
        ← Nat.genGcd_mod_left hs ht0, hval.1, hval.2]
    have hgcd_sub :
        Nat.genGcd s (e.symm (a, b) - 1).val (r * t) =
          Nat.genGcd s (a - 1).val r * Nat.genGcd s (b - 1).val t := by
      rw [hsub_eq, genGcd_mul_right_of_coprime hrt, ← Nat.genGcd_mod_left hs hr0,
        ← Nat.genGcd_mod_left hs ht0, hval_sub.1, hval_sub.2]
    have hchi :
        DirichletCharacter.chineseRemainderProd hrt χ₁ χ₂ (e.symm (a, b)) = χ₁ a * χ₂ b :=
      DirichletCharacter.chineseRemainderProd_chineseRemainder_symm hrt χ₁ χ₂ a b
    by_cases ha : Nat.genGcd s a.val r = 1
    · by_cases hb : Nat.genGcd s b.val t = 1
      · rw [ite_eq_left (hcond.mpr ⟨ha, hb⟩), ite_eq_left ha, ite_eq_left hb, hgcd_sub, hchi]
        push_cast
        ring
      · rw [ite_eq_right (mt hcond.mp fun h ↦ hb h.2), ite_eq_right hb, mul_zero]
    · rw [ite_eq_right (mt hcond.mp fun h ↦ ha h.1), ite_eq_right ha, zero_mul]
  rw [hcongr, Fintype.sum_prod_type]
  symm
  exact Finset.sum_mul_sum _ _ _ _

/-- Generalized Menon identity for primitive Dirichlet characters: for $s, n \in \mathbb{N}$ where
$n = r^s$ for some $r \in \mathbb{N}$ and $\chi$ is a primitive Dirichlet character modulo $n$,
$\sum_{1 \le k \le n,\, (k, n)_s = 1} (k - 1, n)_s\,\chi(k) = \Phi_s(n)$. -/
theorem theorem_1 {s n : ℕ} (hpow : ∃ r : ℕ, n = r ^ s) (χ : DirichletCharacter ℂ n)
    (hχ : χ.IsPrimitive) :
    menonCharSum s n χ = ArithmeticFunction.kleeTotient s n := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp [ArithmeticFunction.kleeTotient_zero_left]
  have hs : 1 ≤ s := Nat.pos_of_ne_zero hs0
  rcases hpow with ⟨r, rfl⟩
  have hmain : ∀ m : ℕ, ∀ (ψ : DirichletCharacter ℂ (m ^ s)), ψ.IsPrimitive →
      menonCharSum s (m ^ s) ψ = ArithmeticFunction.kleeTotient s (m ^ s) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro ψ hψ
      rcases eq_or_ne m 0 with rfl | hm0
      · have h0 : (0 : ℕ) ^ s = 0 := Nat.zero_pow hs
        rw [← menonCharSum_cast h0 ψ, menonCharSum_zero_right, h0, ArithmeticFunction.map_zero,
          Nat.cast_zero]
      rcases eq_or_ne m 1 with rfl | hm1
      · have h1 : (1 : ℕ) ^ s = 1 := one_pow s
        rw [← menonCharSum_cast h1 ψ, menonCharSum_one_right hs, h1,
          ArithmeticFunction.kleeTotient_one_right hs, Nat.cast_one]
      have hm_gt : 1 < m := by omega
      obtain ⟨p, k, m₂, hp, hk1, _, hm₂_lt, hsplit_m, hcop_m⟩ := exists_primePow_split hm_gt
      have hmod : m ^ s = p ^ (k * s) * m₂ ^ s := by
        rw [← hsplit_m, mul_pow, ← pow_mul]
      have hcop : (p ^ (k * s)).Coprime (m₂ ^ s) := by
        rw [pow_mul]
        exact hcop_m.pow s s
      have hψ' : (hmod ▸ ψ).IsPrimitive := isPrimitive_cast hmod ψ hψ
      let pair := (DirichletCharacter.chineseRemainderMulEquiv hcop).symm (hmod ▸ ψ)
      have hprod : DirichletCharacter.chineseRemainderProd hcop pair.1 pair.2 = hmod ▸ ψ := by
        rw [← DirichletCharacter.chineseRemainderMulEquiv_apply hcop pair]
        exact (DirichletCharacter.chineseRemainderMulEquiv hcop).apply_symm_apply (hmod ▸ ψ)
      have hprim_pair : pair.1.IsPrimitive ∧ pair.2.IsPrimitive := by
        rw [← DirichletCharacter.isPrimitive_chineseRemainderProd_iff hcop pair.1 pair.2, hprod]
        exact hψ'
      have h1 := theorem_1_primePow hp hs hk1 rfl pair.1 hprim_pair.1
      have h2 := ih m₂ hm₂_lt pair.2 hprim_pair.2
      rw [← menonCharSum_cast hmod ψ, ← hprod, menonCharSum_chineseRemainderProd hs hcop, h1, h2,
        hmod, ← Nat.cast_mul,
        ← (ArithmeticFunction.isMultiplicative_kleeTotient hs).map_mul_of_coprime hcop]
  exact hmain r χ hχ

/-- Specialization of the generalized Menon identity at $s = 1$ recovering the Zhao--Cao identity
for a primitive Dirichlet character $\chi$ modulo $n$:
$\sum_{k = 1}^{n} \gcd(k - 1, n)\,\chi(k) = \varphi(n)$. -/
theorem theorem_1_zhao_cao {n : ℕ} (χ : DirichletCharacter ℂ n) (hχ : χ.IsPrimitive) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.gcd (k - 1) n : ℂ) * χ k = Nat.totient n := by
  rw [← menonCharSum_one_left χ, theorem_1 ⟨n, (pow_one n).symm⟩ χ hχ,
    ArithmeticFunction.kleeTotient_one_left, ArithmeticFunction.totient_apply]

/-- Generalized Menon identity for Dirichlet characters modulo $n = m^{qs}$ with conductor
$d = m^{ts}$ ($1 \le t \le q$):
$\sum_{1 \le k \le n,\, (k, n)_s = 1} (k - 1, n)_s\,\chi(k) = \Phi_s(n)\,\tau_s(n / d)$. -/
theorem theorem_2 {s n m q d t : ℕ} (hs : 1 ≤ s) (hm : 1 ≤ m) (hn : n = m ^ (q * s))
    (hd : d = m ^ (t * s)) (ht1 : 1 ≤ t) (htq : t ≤ q) (χ : DirichletCharacter ℂ n)
    (hcond : χ.conductor = d) :
    menonCharSum s n χ =
      (ArithmeticFunction.kleeTotient s n : ℂ) * ArithmeticFunction.powDivisorCount s (n / d) := by
  have hmain : ∀ u : ℕ, 1 ≤ u → ∀ {N D : ℕ}, N = u ^ (q * s) → D = u ^ (t * s) →
      ∀ (ψ : DirichletCharacter ℂ N), ψ.conductor = D →
        menonCharSum s N ψ =
          (ArithmeticFunction.kleeTotient s N : ℂ) *
            ArithmeticFunction.powDivisorCount s (N / D) := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu N D hN hD ψ hψ_cond
      rcases eq_or_ne u 1 with rfl | hu1
      · have hN1 : N = 1 := by rw [hN, one_pow]
        have hD1 : D = 1 := by rw [hD, one_pow]
        subst hN1 hD1
        rw [Nat.div_one, menonCharSum_one_right hs, ArithmeticFunction.kleeTotient_one_right hs,
          ArithmeticFunction.powDivisorCount_one_right hs, Nat.cast_one, mul_one]
      have hu_gt : 1 < u := by omega
      obtain ⟨p, k, u₂, hp, hk1, hu₂_pos, hu₂_lt, hsplit_u, hcop_u⟩ :=
        exists_primePow_split hu_gt
      let N₁ := p ^ (k * q * s)
      let N₂ := u₂ ^ (q * s)
      let D₁ := p ^ (k * t * s)
      let D₂ := u₂ ^ (t * s)
      have hN_split : N = N₁ * N₂ := by
        rw [hN, ← hsplit_u, mul_pow, ← pow_mul, ← mul_assoc k q s]
      have hD_split : D = D₁ * D₂ := by
        rw [hD, ← hsplit_u, mul_pow, ← pow_mul, ← mul_assoc k t s]
      have hcop_N : N₁.Coprime N₂ := by
        rw [show N₁ = (p ^ k) ^ (q * s) by dsimp only [N₁]; rw [← pow_mul, mul_assoc]]
        exact hcop_u.pow (q * s) (q * s)
      have hψ'_cond : (hN_split ▸ ψ).conductor = D₁ * D₂ := by
        rw [conductor_cast hN_split ψ, hψ_cond, hD_split]
      let pair := (DirichletCharacter.chineseRemainderMulEquiv hcop_N).symm (hN_split ▸ ψ)
      have hprod : DirichletCharacter.chineseRemainderProd hcop_N pair.1 pair.2 = hN_split ▸ ψ := by
        rw [← DirichletCharacter.chineseRemainderMulEquiv_apply hcop_N pair]
        exact (DirichletCharacter.chineseRemainderMulEquiv hcop_N).apply_symm_apply (hN_split ▸ ψ)
      have hcond_mul : pair.1.conductor * pair.2.conductor = D₁ * D₂ := by
        rw [← DirichletCharacter.conductor_chineseRemainderProd hcop_N pair.1 pair.2, hprod,
          hψ'_cond]
      have hd₁_dvd_n₁ : D₁ ∣ N₁ :=
        Nat.pow_dvd_pow p (Nat.mul_le_mul_right s (Nat.mul_le_mul_left k htq))
      have hd₂_dvd_n₂ : D₂ ∣ N₂ := Nat.pow_dvd_pow u₂ (Nat.mul_le_mul_right s htq)
      have hcop_cond₁_d₂ : pair.1.conductor.Coprime D₂ :=
        (hcop_N.coprime_dvd_left pair.1.conductor_dvd_level).coprime_dvd_right hd₂_dvd_n₂
      have hcop_d₁_cond₂ : D₁.Coprime pair.2.conductor :=
        (hcop_N.coprime_dvd_left hd₁_dvd_n₁).coprime_dvd_right pair.2.conductor_dvd_level
      have hcond₁_eq : pair.1.conductor = D₁ := by
        refine Nat.dvd_antisymm ?_ ?_
        · exact hcop_cond₁_d₂.dvd_of_dvd_mul_right (hcond_mul.symm ▸ dvd_mul_right _ _)
        · exact hcop_d₁_cond₂.dvd_of_dvd_mul_right (hcond_mul ▸ dvd_mul_right _ _)
      have hcond₂_eq : pair.2.conductor = D₂ := by
        rw [hcond₁_eq] at hcond_mul
        exact Nat.mul_left_cancel (pow_pos hp.pos _) hcond_mul
      have hkt1 : 1 ≤ k * t := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero (by omega) (by omega))
      have hktq : k * t ≤ k * q := Nat.mul_le_mul_left k htq
      have hl4 := lemma_l4 hp hs (a := k * q * s) rfl hkt1 hktq pair.1 hcond₁_eq
      have hdiv₁ : N₁ / D₁ = p ^ ((k * q - k * t) * s) := by
        have hexp : k * q * s - k * t * s = (k * q - k * t) * s :=
          (Nat.sub_mul (k * q) (k * t) s).symm
        dsimp only [N₁, D₁]
        rw [Nat.pow_div (Nat.mul_le_mul_right s hktq) hp.pos, hexp]
      have htau₁ : ArithmeticFunction.powDivisorCount s (N₁ / D₁) = k * q - k * t + 1 := by
        rw [hdiv₁, powDivisorCount_primePow_mul hp hs]
      have h1 :
          menonCharSum s N₁ pair.1 =
            (ArithmeticFunction.kleeTotient s N₁ : ℂ) *
              ArithmeticFunction.powDivisorCount s (N₁ / D₁) := by
        rw [hl4, htau₁]
        ring
      have h2 := ih u₂ hu₂_lt hu₂_pos rfl rfl pair.2 hcond₂_eq
      have hcop_div : (N₁ / D₁).Coprime (N₂ / D₂) :=
        (hcop_N.coprime_dvd_left (Nat.div_dvd_of_dvd hd₁_dvd_n₁)).coprime_dvd_right
          (Nat.div_dvd_of_dvd hd₂_dvd_n₂)
      have hdiv_mul : N / D = (N₁ / D₁) * (N₂ / D₂) := by
        rw [hN_split, hD_split, Nat.mul_div_mul_comm hd₁_dvd_n₁ hd₂_dvd_n₂]
      rw [← menonCharSum_cast hN_split ψ, ← hprod, menonCharSum_chineseRemainderProd hs hcop_N,
        h1, h2, hdiv_mul, hN_split,
        (ArithmeticFunction.isMultiplicative_kleeTotient hs).map_mul_of_coprime hcop_N,
        (ArithmeticFunction.isMultiplicative_powDivisorCount hs).map_mul_of_coprime hcop_div]
      push_cast
      ring
  exact hmain m hm hn hd χ hcond

/-- Specialization of the generalized Menon identity at $s = 1$ recovering the Zhao--Cao identity
for $n = m^q$ and conductor $d = m^t$ ($1 \le t \le q$):
$\sum_{k = 1}^{n} \gcd(k - 1, n)\,\chi(k) = \varphi(n)\,\sigma_0(n / d)$. -/
theorem theorem_2_zhao_cao_pow {n m q d t : ℕ} (hm : 1 ≤ m) (hn : n = m ^ q) (hd : d = m ^ t)
    (ht1 : 1 ≤ t) (htq : t ≤ q) (χ : DirichletCharacter ℂ n) (hcond : χ.conductor = d) :
    ∑ k ∈ Finset.Icc 1 n, (Nat.gcd (k - 1) n : ℂ) * χ k =
      (Nat.totient n : ℂ) * ArithmeticFunction.sigma 0 (n / d) := by
  have hn' : n = m ^ (q * 1) := by simpa only [mul_one] using hn
  have hd' : d = m ^ (t * 1) := by simpa only [mul_one] using hd
  have h2 := theorem_2 le_rfl hm hn' hd' ht1 htq χ hcond
  rwa [menonCharSum_one_left χ, ArithmeticFunction.kleeTotient_one_left,
    ArithmeticFunction.totient_apply, ArithmeticFunction.powDivisorCount_one_left] at h2

end MainTheorems

end Papers.arxiv_2005_12509
