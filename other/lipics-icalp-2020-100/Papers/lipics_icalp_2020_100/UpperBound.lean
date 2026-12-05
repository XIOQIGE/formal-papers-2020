module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Sun, Yuan Sun, Jiaheng Wang, Kewen
   Wu, Zhiyu Xia, and Yufan Zheng, "On the Degree of Boolean Functions as Polynomials over
   $\mathbb{Z}_{m}$", lipics-icalp-2020-100, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2020.100.
   Original paper copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2020_100.Mahler
public import Mathlib.Algebra.Squarefree.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Section 4.3: Upper Bound Construction for Square-Free Composite Moduli

This module formalizes Section 4.3 of `lipics-icalp-2020-100`:

- **Lemma 4.6** (`kronecker_fract_gt_one_sub`): Kronecker's simultaneous approximation corollary
  (via `TauCeti.kronecker_approximation_nat`).
- **Theorem 1.6** (`theorem_1_6`): For every square-free composite integer `m`, every `ε > 0`,
  and every `N₀ : ℕ`, there exist `n ≥ N₀` and a non-trivial symmetric Boolean function
  `f : BooleanFunction n` with `deg_m(f) ≤ (1 / 2 + ε) * n`, proved unconditionally via
  Dirichlet's simultaneous approximation theorem (`Real.exists_pi_nat_abs_mul_sub_lt`).
-/

open Cslib Cslib.BitString Finset

public section

namespace Papers.lipics_icalp_2020_100

/-- **Lemma 4.6**: If `1, a₁, …, a_k` are linearly independent over `ℚ`, then for every `ε > 0`
there exist infinitely many positive integers `ℓ` such that `Int.fract (ℓ * a i) ∈ (1 - ε, 1)`
for all `i`. -/
theorem kronecker_fract_gt_one_sub {k : ℕ} {a : Fin k → ℝ}
    (hind : ∀ x : ℤ × (Fin k → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * a i = 0 → x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    {ℓ : ℕ | 0 < ℓ ∧ ∀ i : Fin k, 1 - ε < Int.fract ((ℓ : ℝ) * a i)}.Infinite := by
  set δ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  have hinf := TauCeti.kronecker_approximation_nat hind (fun _ => 1 - 2 * δ) hδ
  refine (hinf.sdiff (Set.finite_singleton 0)).mono ?_
  rintro ℓ ⟨⟨x, hx⟩, hℓ0⟩
  have hℓpos : 0 < ℓ := Nat.pos_of_ne_zero (Set.notMem_singleton_iff.mp hℓ0)
  refine ⟨hℓpos, fun i => ?_⟩
  have hi := abs_le.mp (hx i)
  have hval : (x i : ℝ) + (1 - 3 * δ) ≤ (ℓ : ℝ) * a i ∧ (ℓ : ℝ) * a i ≤ (x i : ℝ) + (1 - δ) := by
    constructor <;> linarith
  have hfloor : ⌊(ℓ : ℝ) * a i⌋ = x i := by
    rw [Int.floor_eq_iff]
    constructor <;> linarith
  rw [Int.fract, hfloor]
  linarith

private lemma log_ratio_no_int_rel {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (a b : ℤ) (h : (a : ℝ) * Real.log p = (b : ℝ) * Real.log q) : a = 0 ∧ b = 0 := by
  have hlogp : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
  have hlogq : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.one_lt)
  suffices ha0 : a = 0 by
    refine ⟨ha0, ?_⟩
    rw [ha0, Int.cast_zero, zero_mul] at h
    have hb0 : (b : ℝ) = 0 := (mul_eq_zero.mp h.symm).resolve_right hlogq.ne'
    exact_mod_cast hb0
  by_contra hane
  have hex : ∃ a' b' : ℕ, 0 < a' ∧ (a' : ℝ) * Real.log p = (b' : ℝ) * Real.log q := by
    rcases lt_or_gt_of_ne hane with ha_neg | ha_pos
    · have haR : (a : ℝ) < 0 := by exact_mod_cast ha_neg
      have hb_neg : b < 0 := by
        have : (b : ℝ) * Real.log q < 0 := by rw [← h]; nlinarith
        have : (b : ℝ) < 0 := by nlinarith
        exact_mod_cast this
      refine ⟨(-a).toNat, (-b).toNat, by omega, ?_⟩
      have ha' : ((-a).toNat : ℝ) = -(a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hb' : ((-b).toNat : ℝ) = -(b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [ha', hb']; linarith
    · have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have hb_pos : 0 < b := by
        have : 0 < (b : ℝ) * Real.log q := by rw [← h]; nlinarith
        have : (0 : ℝ) < (b : ℝ) := by nlinarith
        exact_mod_cast this
      refine ⟨a.toNat, b.toNat, by omega, ?_⟩
      have ha' : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      have hb' : (b.toNat : ℝ) = (b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
      rw [ha', hb']; exact h
  obtain ⟨a', b', ha'pos, heq⟩ := hex
  have hexp : Real.exp ((a' : ℝ) * Real.log p) = Real.exp ((b' : ℝ) * Real.log q) :=
    congrArg Real.exp heq
  rw [← Real.log_pow, ← Real.log_pow,
    Real.exp_log (pow_pos (by exact_mod_cast hp.pos) a'),
    Real.exp_log (pow_pos (by exact_mod_cast hq.pos) b')] at hexp
  have hnat : p ^ a' = q ^ b' := by exact_mod_cast hexp
  have hdvd : p ∣ q ^ b' := hnat ▸ dvd_pow_self p ha'pos.ne'
  have hpq_dvd : p ∣ q := hp.dvd_of_dvd_pow hdvd
  exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq_dvd)

private lemma modDegree_le_of_prod_finset {n D : ℕ} {f : BooleanFunction n}
    (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime)
    (hdeg : ∀ p ∈ s, modDegree p f ≤ D) :
    modDegree (∏ p ∈ s, p) f ≤ D := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have h0 : modDegree 1 f = 0 := by
      refine Nat.eq_zero_of_le_zero ?_
      rw [modDegree_le_iff_mobiusCoeff]
      intro S _; exact Subsingleton.elim _ _
    omega
  | insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hprime p (Finset.mem_insert_self p s)
    have hs_prime : ∀ q ∈ s, q.Prime := fun q hq => hprime q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      suffices ∀ t : Finset ℕ, (∀ q ∈ t, Nat.Coprime p q) → Nat.Coprime p (∏ q ∈ t, q) by
        exact this s fun q hq =>
          (Nat.coprime_primes hp (hs_prime q hq)).mpr (fun heq => hps (heq ▸ hq))
      intro t
      induction t using Finset.induction_on with
      | empty => intro _; simp
      | insert q t' hqt' ih' =>
        intro ht
        rw [Finset.prod_insert hqt']
        exact (ht q (Finset.mem_insert_self q t')).mul_right
          (ih' fun r hr => ht r (Finset.mem_insert_of_mem hr))
    rw [modDegree_mul_of_coprime hcop f]
    exact max_le (hdeg p (Finset.mem_insert_self p s))
      (ih hs_prime (fun q hq => hdeg q (Finset.mem_insert_of_mem hq)))

/-- **Theorem 1.6**: For any square-free composite integer `m`, any `ε > 0`, and any `N₀ : ℕ`,
there exist `n ≥ N₀` and a non-trivial symmetric Boolean function `f : BooleanFunction n`
such that `deg_m(f) ≤ (1 / 2 + ε) * n`.

Proved unconditionally via Dirichlet's simultaneous approximation theorem applied to
`log p₁ / log pᵢ` (`i = 2, …, k`). -/
theorem theorem_1_6 {m : ℕ} (hm_sq : Squarefree m) (hm_ge : 2 ≤ m) (hm_comp : ¬ m.Prime)
    {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ n ≥ N₀, ∃ f : BooleanFunction n,
      IsSymmetric f ∧ IsNonTrivial f ∧ (modDegree m f : ℝ) ≤ (1 / 2 + ε) * (n : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hprod_m : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm_sq
  have hcard_ge2 : 2 ≤ m.primeFactors.card := by
    by_contra hlt
    have hle1 : m.primeFactors.card ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · have hempty : m.primeFactors = ∅ := Finset.card_eq_zero.mp h0
      rw [hempty, Finset.prod_empty] at hprod_m
      omega
    · obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp h1
      have hp_mem : p ∈ m.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      rw [hp_eq, Finset.prod_singleton] at hprod_m
      exact hm_comp (hprod_m ▸ hp_prime)
  set k := m.primeFactors.card - 1
  have hk1 : k + 1 = m.primeFactors.card := by omega
  have hk_pos : 1 ≤ k := by omega
  let e : Fin (k + 1) ≃ m.primeFactors := (Fintype.equivFinOfCardEq (by simp [hk1])).symm
  let P : Fin (k + 1) → ℕ := fun i => (e i).1
  have hP_prime : ∀ i, (P i).Prime := fun i => Nat.prime_of_mem_primeFactors (e i).2
  have hP_inj : Function.Injective P := fun i j h => e.injective (Subtype.ext h)
  have hP_log_pos : ∀ i, 0 < Real.log (P i) := fun i =>
    Real.log_pos (by exact_mod_cast (hP_prime i).one_lt)
  let ξ : Fin k → ℝ := fun i => Real.log (P 0) / Real.log (P i.succ)
  have hξ_pos : ∀ i : Fin k, 0 < ξ i := fun i => div_pos (hP_log_pos 0) (hP_log_pos i.succ)
  let Pmax : ℕ := Finset.univ.sup P
  have hPmax_ge2 : 2 ≤ Pmax := le_trans (hP_prime 0).two_le (Finset.le_sup (Finset.mem_univ 0))
  have hlogPmax_pos : 0 < Real.log Pmax := Real.log_pos (by exact_mod_cast hPmax_ge2)
  have hP_le_Pmax : ∀ i, P i ≤ Pmax := fun i => Finset.le_sup (Finset.mem_univ i)
  have hlogP_le : ∀ i, Real.log (P i) ≤ Real.log Pmax := fun i =>
    Real.log_le_log (by exact_mod_cast (hP_prime i).pos) (by exact_mod_cast hP_le_Pmax i)
  obtain ⟨Nε, hNε⟩ := exists_nat_gt ((1 + ε) / ε)
  set L₀ := max (N₀ + 2) (Nε + 2)
  let minξ : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk_pos⟩⟩) ξ
  have hminξ_pos : 0 < minξ := by
    rw [Finset.lt_inf'_iff]
    intro i _; exact hξ_pos i
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (max ((L₀ : ℝ) + 2) (((L₀ : ℝ) + 2) / minξ))
  let idx0 : Fin k := ⟨0, hk_pos⟩
  have hdist_pos : ∀ r ∈ Finset.Icc 1 (R₀ + 1),
      0 < |(r : ℝ) * ξ idx0 - (round ((r : ℝ) * ξ idx0) : ℝ)| := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    refine abs_pos.mpr ?_
    intro h0
    have heq : (r : ℝ) * ξ idx0 = (round ((r : ℝ) * ξ idx0) : ℝ) := sub_eq_zero.mp h0
    have hmul : ((r : ℤ) : ℝ) * Real.log (P 0) =
        (round ((r : ℝ) * ξ idx0) : ℝ) * Real.log (P idx0.succ) := by
      have hne : Real.log (P idx0.succ) ≠ 0 := (hP_log_pos idx0.succ).ne'
      dsimp [ξ] at heq
      have h1 := congrArg (· * Real.log (P idx0.succ)) heq
      rw [mul_assoc, div_mul_cancel₀ _ hne] at h1
      simpa using h1
    have h0' := (log_ratio_no_int_rel (hP_prime 0) (hP_prime idx0.succ)
      (fun h => Fin.succ_ne_zero idx0 (hP_inj h.symm)) r _ hmul).1
    omega
  have hIcc_ne : (Finset.Icc 1 (R₀ + 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  set δ := (Finset.Icc 1 (R₀ + 1)).inf' hIcc_ne
    (fun r => |(r : ℝ) * ξ idx0 - (round ((r : ℝ) * ξ idx0) : ℝ)|)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr hdist_pos
  have hlog1eps : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_gt
    (max (max (1 / δ) 2) ((2 * Real.log Pmax) / Real.log (1 + ε)))
  have hM_pos : 0 < M := by
    have h2 : (2 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    exact_mod_cast (show (0 : ℝ) < (M : ℝ) by linarith)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have h1M_lt_δ : 1 / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_posR]
    have h1 : 1 / δ < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM
    have := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  have h1M_lt_half : 1 / (M : ℝ) < 1 / 2 := by
    have h2 : (2 : ℝ) < (M : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  have h2M_log : (2 / (M : ℝ)) * Real.log Pmax < Real.log (1 + ε) := by
    have h3 : (2 * Real.log Pmax) / Real.log (1 + ε) < (M : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hM
    have h3' := (div_lt_iff₀ hlog1eps).mp h3
    rw [div_mul_eq_mul_div, div_lt_iff₀ hM_posR]
    linarith
  obtain ⟨rtail, r0, hr0_pos, _, hdir⟩ := Real.exists_pi_nat_abs_mul_sub_lt ξ hM_pos
  have hr0_gt : R₀ + 1 < r0 := by
    by_contra hle
    have hmem : r0 ∈ Finset.Icc 1 (R₀ + 1) := Finset.mem_Icc.mpr ⟨hr0_pos, by omega⟩
    have hle_dist : δ ≤ |(r0 : ℝ) * ξ idx0 - (round ((r0 : ℝ) * ξ idx0) : ℝ)| :=
      Finset.inf'_le _ hmem
    have hround_le : |(r0 : ℝ) * ξ idx0 - (round ((r0 : ℝ) * ξ idx0) : ℝ)| ≤
        |(r0 : ℝ) * ξ idx0 - (rtail idx0 : ℝ)| := by
      have h1 := abs_sub_round ((r0 : ℝ) * ξ idx0)
      by_cases heq : round ((r0 : ℝ) * ξ idx0) = rtail idx0
      · rw [heq]
      · have hne : (1 : ℝ) ≤ |(round ((r0 : ℝ) * ξ idx0) : ℝ) - (rtail idx0 : ℝ)| := by
          have : 1 ≤ |(round ((r0 : ℝ) * ξ idx0) - rtail idx0 : ℤ)| :=
            Int.one_le_abs (sub_ne_zero.mpr heq)
          exact_mod_cast this
        have htri := abs_sub_le (round ((r0 : ℝ) * ξ idx0) : ℝ) ((r0 : ℝ) * ξ idx0) (rtail idx0 : ℝ)
        rw [abs_sub_comm (round ((r0 : ℝ) * ξ idx0) : ℝ) ((r0 : ℝ) * ξ idx0)] at htri
        linarith
    linarith [hdir idx0]
  have hr0_big : (L₀ : ℝ) + 2 < (r0 : ℝ) := by
    have h1 : (L₀ : ℝ) + 2 < (R₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hR₀
    have h2 : (R₀ : ℝ) < (r0 : ℝ) := by exact_mod_cast (show R₀ < r0 by omega)
    linarith
  have hrtail_big : ∀ i : Fin k, (L₀ : ℝ) + 1 < (rtail i : ℝ) := by
    intro i
    have hmin_le : minξ ≤ ξ i := Finset.inf'_le _ (Finset.mem_univ i)
    have h1 : ((L₀ : ℝ) + 2) / minξ < (R₀ : ℝ) := lt_of_le_of_lt (le_max_right _ _) hR₀
    have h2 : (R₀ : ℝ) < (r0 : ℝ) := by exact_mod_cast (show R₀ < r0 by omega)
    have h3 : (L₀ : ℝ) + 2 < (r0 : ℝ) * minξ := by
      have := (div_lt_iff₀ hminξ_pos).mp (h1.trans h2)
      linarith
    have h4 : (r0 : ℝ) * minξ ≤ (r0 : ℝ) * ξ i :=
      mul_le_mul_of_nonneg_left hmin_le (Nat.cast_nonneg r0)
    have h5 := (abs_lt.mp (hdir i)).2
    linarith
  let r : Fin (k + 1) → ℕ := Fin.cases r0 (fun i => (rtail i).toNat)
  have hr_ge : ∀ a : Fin (k + 1), L₀ + 1 ≤ r a := by
    intro a
    refine Fin.cases ?_ ?_ a
    · dsimp [r]
      have : (L₀ + 1 : ℕ) < r0 := by
        have : ((L₀ + 1 : ℕ) : ℝ) < (r0 : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · intro i
      dsimp [r]
      have hi := hrtail_big i
      have hpos : 0 ≤ rtail i := by
        have : (0 : ℝ) ≤ (rtail i : ℝ) := by linarith [show (0 : ℝ) ≤ (L₀ : ℝ) by positivity]
        exact_mod_cast this
      have hcast : ((rtail i).toNat : ℝ) = (rtail i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos
      have : ((L₀ + 1 : ℕ) : ℝ) < ((rtail i).toNat : ℝ) := by push_cast; linarith
      have hnat : L₀ + 1 < (rtail i).toNat := by exact_mod_cast this
      omega
  have hr_pos : ∀ a : Fin (k + 1), 1 ≤ r a := fun a => le_trans (by omega) (hr_ge a)
  have hlog_close : ∀ a : Fin (k + 1),
      |(r 0 : ℝ) * Real.log (P 0) - (r a : ℝ) * Real.log (P a)| ≤
        (1 / (M : ℝ)) * Real.log Pmax := by
    intro a
    refine Fin.cases ?_ ?_ a
    · simp only [sub_self, abs_zero]
      positivity
    · intro i
      dsimp [r]
      have hi := hrtail_big i
      have hpos : 0 ≤ rtail i := by
        have : (0 : ℝ) ≤ (rtail i : ℝ) := by linarith [show (0 : ℝ) ≤ (L₀ : ℝ) by positivity]
        exact_mod_cast this
      have hcast : ((rtail i).toNat : ℝ) = (rtail i : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hpos
      rw [hcast]
      have hfactor : (r0 : ℝ) * Real.log (P 0) - (rtail i : ℝ) * Real.log (P i.succ) =
          ((r0 : ℝ) * ξ i - (rtail i : ℝ)) * Real.log (P i.succ) := by
        dsimp [ξ]
        have hne : Real.log (P i.succ) ≠ 0 := (hP_log_pos i.succ).ne'
        field_simp
      rw [hfactor, abs_mul, abs_of_pos (hP_log_pos i.succ)]
      calc |(r0 : ℝ) * ξ i - (rtail i : ℝ)| * Real.log (P i.succ)
          ≤ (1 / (M : ℝ)) * Real.log (P i.succ) :=
            mul_le_mul_of_nonneg_right (le_of_lt (hdir i)) (hP_log_pos i.succ).le
        _ ≤ (1 / (M : ℝ)) * Real.log Pmax :=
            mul_le_mul_of_nonneg_left (hlogP_le i.succ) (by positivity)
  have hpow_ratio : ∀ a b : Fin (k + 1),
      ((P a ^ r a : ℕ) : ℝ) ≤ (1 + ε) * ((P b ^ r b : ℕ) : ℝ) := by
    intro a b
    have hdiff : (r a : ℝ) * Real.log (P a) - (r b : ℝ) * Real.log (P b) ≤
        Real.log (1 + ε) := by
      have ha := abs_le.mp (hlog_close a)
      have hb := abs_le.mp (hlog_close b)
      have htwo : (1 / (M : ℝ)) * Real.log Pmax + (1 / (M : ℝ)) * Real.log Pmax =
          (2 / (M : ℝ)) * Real.log Pmax := by ring
      linarith
    have hle : (r a : ℝ) * Real.log (P a) ≤ Real.log (1 + ε) + (r b : ℝ) * Real.log (P b) := by
      linarith
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_add, Real.exp_log (by linarith)] at hexp
    have hPa : Real.exp ((r a : ℝ) * Real.log (P a)) = ((P a ^ r a : ℕ) : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos (by exact_mod_cast (hP_prime a).pos) _)]
      push_cast; rfl
    have hPb : Real.exp ((r b : ℝ) * Real.log (P b)) = ((P b ^ r b : ℕ) : ℝ) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos (by exact_mod_cast (hP_prime b).pos) _)]
      push_cast; rfl
    rwa [hPa, hPb] at hexp
  have huniv_ne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
  set L := Finset.univ.inf' huniv_ne (fun a => P a ^ r a)
  obtain ⟨bmin, -, hbmin_eq⟩ := Finset.exists_mem_eq_inf' huniv_ne (fun a => P a ^ r a)
  have hL_ge : L₀ + 1 ≤ L := by
    change L₀ + 1 ≤ Finset.univ.inf' huniv_ne (fun a => P a ^ r a)
    rw [hbmin_eq]
    have h2 : 2 ≤ P bmin := (hP_prime bmin).two_le
    have hpow : r bmin < 2 ^ r bmin := Nat.lt_two_pow_self
    have hpow2 : 2 ^ r bmin ≤ P bmin ^ r bmin := Nat.pow_le_pow_left h2 _
    have hrb := hr_ge bmin
    omega
  set N := L - 1
  have hN_ge : L₀ ≤ N := by omega
  set n := 2 * N
  have hn_ge : N₀ ≤ n := by omega
  let f : BooleanFunction n := fun x => decide (weight x = N)
  have hfs : IsSymmetric f := fun x y hxy => by simp [f, hxy]
  have hnt : IsNonTrivial f := by
    refine ⟨canonBitString n 0, canonBitString n N, ?_⟩
    have h0 : weight (canonBitString n 0) = 0 := weight_canonBitString (Nat.zero_le n)
    have hN : weight (canonBitString n N) = N := weight_canonBitString (by omega)
    have hN0 : N ≠ 0 := by omega
    simp [f, h0, hN, hN0.symm]
  have hdeg_each : ∀ p ∈ m.primeFactors,
      modDegree p f ≤ Finset.univ.sup (fun a => P a ^ r a) := by
    intro p hp_mem
    let a : Fin (k + 1) := e.symm ⟨p, hp_mem⟩
    have hPa : P a = p := by simp [P, a]
    have hper_a : IsPeriodic f (P a ^ r a) := by
      have hLa : L ≤ P a ^ r a := Finset.inf'_le _ (Finset.mem_univ a)
      intro x y hx hy hdvd
      have hfx : univariate f x = decide (x = N) := by
        simp [univariate_eq, f, weight_canonBitString hx]
      have hfy : univariate f y = decide (y = N) := by
        simp [univariate_eq, f, weight_canonBitString hy]
      rw [hfx, hfy]
      have hiff : x = N ↔ y = N := by
        constructor
        · rintro rfl
          by_contra hne
          have hnat_dvd : P a ^ r a ∣ ((N : ℤ) - (y : ℤ)).natAbs := Int.ofNat_dvd_left.mp hdvd
          have hnat_pos : 0 < ((N : ℤ) - (y : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
          have hle := Nat.le_of_dvd hnat_pos hnat_dvd
          omega
        · rintro rfl
          by_contra hne
          have hnat_dvd : P a ^ r a ∣ ((x : ℤ) - (N : ℤ)).natAbs := Int.ofNat_dvd_left.mp hdvd
          have hnat_pos : 0 < ((x : ℤ) - (N : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
          have hle := Nat.le_of_dvd hnat_pos hnat_dvd
          omega
      simp [hiff]
    have hdeg_a := modDegree_le_of_isPeriodic_prime_pow (hP_prime a) (hr_pos a) le_rfl hfs hper_a
    rw [pow_one, Nat.sub_self, zero_mul, zero_add, hPa] at hdeg_a
    calc modDegree p f ≤ P a ^ r a - 1 := by rwa [hPa]
      _ ≤ P a ^ r a := Nat.sub_le _ 1
      _ ≤ Finset.univ.sup (fun a => P a ^ r a) :=
          Finset.le_sup (f := fun a => P a ^ r a) (Finset.mem_univ a)
  have hdeg_m : modDegree m f ≤ Finset.univ.sup (fun a => P a ^ r a) := by
    rw [← hprod_m]
    exact modDegree_le_of_prod_finset m.primeFactors
      (fun p hp => Nat.prime_of_mem_primeFactors hp) hdeg_each
  have hsup_le : ((Finset.univ.sup (fun a => P a ^ r a) : ℕ) : ℝ) ≤ (1 + ε) * (L : ℝ) := by
    obtain ⟨amax, -, hamax⟩ := Finset.exists_mem_eq_sup Finset.univ huniv_ne (fun a => P a ^ r a)
    change ((Finset.univ.sup (fun a => P a ^ r a) : ℕ) : ℝ) ≤
      (1 + ε) * ((Finset.univ.inf' huniv_ne (fun a => P a ^ r a) : ℕ) : ℝ)
    rw [hamax, hbmin_eq]
    exact hpow_ratio amax bmin
  refine ⟨n, hn_ge, f, hfs, hnt, ?_⟩
  have hdegR : (modDegree m f : ℝ) ≤ (1 + ε) * (L : ℝ) :=
    le_trans (by exact_mod_cast hdeg_m) hsup_le
  have hL_eq : (L : ℝ) = (N : ℝ) + 1 := by
    have : L = N + 1 := by omega
    exact_mod_cast this
  have hn_eq : (n : ℝ) = 2 * (N : ℝ) := by exact_mod_cast (rfl : n = 2 * N)
  have hN_gt : (1 + ε) / ε < (N : ℝ) := by
    have : (Nε : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show Nε ≤ N by omega)
    linarith
  have h1eps_lt : 1 + ε < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN_gt]
  rw [hL_eq] at hdegR
  rw [hn_eq]
  nlinarith

end Papers.lipics_icalp_2020_100

end
