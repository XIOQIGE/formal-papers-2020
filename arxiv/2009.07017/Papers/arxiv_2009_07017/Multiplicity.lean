module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Themis Matsoukas, "The Smoluchowski
   Ensemble: Statistical Mechanics of Aggregation", arXiv:2009.07017 (v1),
   https://arxiv.org/abs/2009.07017, DOI: https://doi.org/10.3390/e22101181. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2009_07017.Ensemble

import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Multiplicities and the Unbiased Smoluchowski Ensemble

This module formalizes the multinomial multiplicity $\mathbf{n}!$, its binary-merge stoichiometric
ratio, and the stars-and-bars normalization of the unbiased partition function
$\Omega^\circ_{M,N} = \binom{M - 1}{N - 1}$ for Themis Matsoukas, *The Smoluchowski Ensemble:
Statistical Mechanics of Aggregation* (`arXiv:2009.07017v1`, *Entropy* 2020, 22(10), 1181) under
standard Lean axioms.

## Main declarations

- `multiplicity`, `multiplicity_pos`, `multiplicity_mul_prod_factorial`: combinatorial multinomial
  coefficient $N! / \prod_i n_i!$ via `Finsupp.multinomial`.
- `multiplicity_merge_ratio`: ratio $\mathbf{n}'! / \mathbf{n}!$ across a binary merge.
- `unbiasedPartitionFn`, `sum_multiplicity_eq_unbiasedPartitionFn`: exact stars-and-bars sum
  $\sum_{\mathbf{n} \in \mathcal{E}_{M,N}} \mathbf{n}! = \binom{M - 1}{N - 1}$.

## Source correspondence

All references are to `arXiv:2009.07017v1` (`arxiv.tex`):
- Chapter 3, §3.1, Eq. (19) (lines 437–441): `multiplicity`, `multiplicity_mul_prod_factorial`.
- Chapter 3, §3.3, Eq. (27) (line 526): `unbiasedPartitionFn`,
  `sum_multiplicity_eq_unbiasedPartitionFn`.
- Appendix A.2, Eq. (A11) (line 1941): `multiplicity_merge_ratio`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2009_07017

open scoped Nat

noncomputable section

/-- Combinatorial multinomial multiplicity $\mathbf{n}! = \frac{N!}{\prod_i n_i!}$ of a cluster
distribution `n : ℕ →₀ ℕ`. -/
def multiplicity (n : ℕ →₀ ℕ) : ℕ := Finsupp.multinomial n

lemma multiplicity_def (n : ℕ →₀ ℕ) : multiplicity n = Finsupp.multinomial n := by
  unfold multiplicity; rfl

/-- Every cluster multiplicity `multiplicity n` is strictly positive. -/
theorem multiplicity_pos (n : ℕ →₀ ℕ) : 0 < multiplicity n := Nat.multinomial_pos _ _

/-- Product-factorial identity `multiplicity n * ∏ i ∈ n.support, (n i)! = N!` where
$N = \sum_i n_i$. -/
theorem multiplicity_mul_prod_factorial (n : ℕ →₀ ℕ) :
    multiplicity n * (∏ i ∈ n.support, (n i)!) = (n.sum fun _ c ↦ c)! := by
  rw [multiplicity, Finsupp.multinomial_eq, Nat.mul_comm]; exact Nat.multinomial_spec n.support n

lemma multiplicity_mul_prod_factorial_of_subset {n : ℕ →₀ ℕ} {s : Finset ℕ}
    (hs : n.support ⊆ s) : multiplicity n * (∏ i ∈ s, (n i)!) = (∑ i ∈ s, n i)! := by
  rw [multiplicity, Finsupp.multinomial_eq_of_support_subset hs, Nat.mul_comm]
  exact Nat.multinomial_spec s n

lemma multiplicity_single (k m : ℕ) : multiplicity (Finsupp.single k m) = 1 := by
  have h := multiplicity_mul_prod_factorial_of_subset
    (Finsupp.support_single_subset : (Finsupp.single k m).support ⊆ {k})
  simp only [Finset.prod_singleton, Finset.sum_singleton, Finsupp.single_eq_same] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m) (h.trans (one_mul _).symm)

private lemma factorial_prod_merge_ratio {n' : ℕ →₀ ℕ} {a b : ℕ} (h : CanMerge n' a b) :
    let s := n'.support ∪ {a, b, a + b}
    let n := mergeDist n' a b
    n (a + b) * (∏ i ∈ s, (n' i)!) =
      (if a = b then n' a * (n' a - 1) else n' a * n' b) * (∏ i ∈ s, (n i)!) := by
  have h' := h; rw [canMerge_iff] at h
  rcases h with ⟨ha, hb, hab⟩
  rcases eq_or_ne a b with rfl | hne
  · set s := n'.support ∪ {a, a, a + a}; set n := mergeDist n' a a
    simp only [↓reduceIte] at hab ⊢
    have hcm : CanMerge n' a a :=
      (canMerge_iff _ _ _).mpr ⟨ha, ha, by simp only [↓reduceIte]; exact hab⟩
    have hnab : n (a + a) = n' (a + a) + 1 := by
      have hi := mergeDist_apply_int hcm (a + a); dsimp only [n]; split_ifs at hi <;> omega
    have ha_m : a ∈ s := Finset.mem_union_right _ (by simp)
    have hab_m : a + a ∈ s.erase a :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_union_right _ (by simp)⟩
    have hna : n' a = (n a + 1) + 1 := by
      have hi := mergeDist_apply_int hcm a; dsimp only [n]; split_ifs at hi <;> omega
    have h_oth : ∀ i ∈ (s.erase a).erase (a + a), (n' i)! = (n i)! := fun i hi ↦ by
      have h1 : i ≠ a + a := Finset.ne_of_mem_erase hi
      have h2 : i ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have hni := mergeDist_apply_int hcm i; dsimp only [n]; split_ifs at hni <;> (congr 1; omega)
    have hfac1 : (n (a + a))! = (n' (a + a) + 1) * (n' (a + a))! := by
      rw [hnab, Nat.factorial_succ]
    have hfac2 : (n' a)! = (n a + 2) * (n a + 1) * (n a)! := by
      rw [hna, Nat.factorial_succ, Nat.factorial_succ]; ring
    rw [← Finset.mul_prod_erase s _ ha_m, ← Finset.mul_prod_erase (s.erase a) _ hab_m,
      ← Finset.mul_prod_erase s _ ha_m, ← Finset.mul_prod_erase (s.erase a) _ hab_m,
      Finset.prod_congr rfl h_oth, hfac1, hfac2, hnab, hna,
      show n a + 1 + 1 - 1 = n a + 1 by omega]; ring
  · set s := n'.support ∪ {a, b, a + b}; set n := mergeDist n' a b
    simp only [hne, ↓reduceIte] at hab ⊢
    have hcm : CanMerge n' a b := h'
    have hnab : n (a + b) = n' (a + b) + 1 := by
      have hi := mergeDist_apply_int hcm (a + b); dsimp only [n]; split_ifs at hi <;> omega
    have ha_m : a ∈ s := Finset.mem_union_right _ (by simp)
    have hb_m : b ∈ s.erase a :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_union_right _ (by simp)⟩
    have hab_m : a + b ∈ (s.erase a).erase b := Finset.mem_erase.mpr
      ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_union_right _ (by simp)⟩⟩
    have hna : n' a = n a + 1 := by
      have hi := mergeDist_apply_int hcm a; dsimp only [n]; split_ifs at hi <;> omega
    have hnb : n' b = n b + 1 := by
      have hi := mergeDist_apply_int hcm b; dsimp only [n]; split_ifs at hi <;> omega
    have h_oth : ∀ i ∈ ((s.erase a).erase b).erase (a + b), (n' i)! = (n i)! := fun i hi ↦ by
      have h1 : i ≠ a + b := Finset.ne_of_mem_erase hi
      have h2 : i ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have h3 : i ≠ a :=
        Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
      have hni := mergeDist_apply_int hcm i; dsimp only [n]; split_ifs at hni <;> (congr 1; omega)
    have hfac1 : (n (a + b))! = (n' (a + b) + 1) * (n' (a + b))! := by
      rw [hnab, Nat.factorial_succ]
    have hfac2 : (n' a)! = (n a + 1) * (n a)! := by rw [hna, Nat.factorial_succ]
    have hfac3 : (n' b)! = (n b + 1) * (n b)! := by rw [hnb, Nat.factorial_succ]
    rw [← Finset.mul_prod_erase s _ ha_m, ← Finset.mul_prod_erase (s.erase a) _ hb_m,
      ← Finset.mul_prod_erase ((s.erase a).erase b) _ hab_m,
      ← Finset.mul_prod_erase s _ ha_m, ← Finset.mul_prod_erase (s.erase a) _ hb_m,
      ← Finset.mul_prod_erase ((s.erase a).erase b) _ hab_m,
      Finset.prod_congr rfl h_oth, hfac1, hfac2, hfac3, hnab, hna, hnb]; ring

/-- Stoichiometric multinomial ratio identity for an elementary binary merge `(a) + (b) → (a + b)`
taking $\mathbf{n}' \in \mathcal{E}_{M,N+1}$ to $\mathbf{n} \in \mathcal{E}_{M,N}$. -/
theorem multiplicity_merge_ratio {M N : ℕ} (n' : FeasibleDist M (N + 1)) {a b : ℕ}
    (h : CanMerge n'.1 a b) :
    let n := mergeDist n'.1 a b
    (multiplicity n'.1 : ℝ) / (multiplicity n : ℝ) =
      ((N + 1 : ℝ) * (n (a + b) : ℝ)) /
        ((n'.1 a : ℝ) * ((n'.1 b : ℝ) - if a = b then 1 else 0)) := by
  dsimp only; let s := n'.1.support ∪ {a, b, a + b}; let n := mergeDist n'.1 a b
  have h' := h; rw [canMerge_iff] at h'
  have hs' : n'.1.support ⊆ s := Finset.subset_union_left
  have hs : n.support ⊆ s := fun k hk ↦ by
    by_cases hka : k = a; · exact Finset.mem_union_right _ (by simp [hka])
    by_cases hkb : k = b; · exact Finset.mem_union_right _ (by simp [hkb])
    by_cases hkab : k = a + b; · exact Finset.mem_union_right _ (by simp [hkab])
    refine Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr fun hnk ↦
      Finsupp.mem_support_iff.mp hk ?_)
    have hi := mergeDist_apply_int h k; dsimp only [n]; rw [hnk] at hi; split_ifs at hi; omega
  have hsum' : ∑ i ∈ s, n'.1 i = N + 1 :=
    (Finsupp.sum_of_support_subset _ hs' (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans n'.sum_count
  have hsum : ∑ i ∈ s, n i = N :=
    (Finsupp.sum_of_support_subset _ hs (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans
      (mergeDist_mem_feasible n' h).2.1
  have hm' := multiplicity_mul_prod_factorial_of_subset hs'
  have hm := multiplicity_mul_prod_factorial_of_subset hs
  rw [hsum', Nat.factorial_succ] at hm'; rw [hsum] at hm
  set D := if a = b then n'.1 a * (n'.1 a - 1) else n'.1 a * n'.1 b
  have hnat : multiplicity n'.1 * D = (N + 1) * n (a + b) * multiplicity n :=
    Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _) <| by
      calc (multiplicity n'.1 * D) * (∏ i ∈ s, (n i)!)
          = multiplicity n'.1 * (n (a + b) * (∏ i ∈ s, (n'.1 i)!)) := by
            rw [mul_assoc, factorial_prod_merge_ratio h]
        _ = n (a + b) * (multiplicity n'.1 * (∏ i ∈ s, (n'.1 i)!)) := by ring
        _ = ((N + 1) * n (a + b) * multiplicity n) * (∏ i ∈ s, (n i)!) := by
            rw [hm', ← hm]; ring
  have hcast : (multiplicity n'.1 : ℝ) * ((n'.1 a : ℝ) * ((n'.1 b : ℝ) - if a = b then 1 else 0)) =
      ((N + 1 : ℝ) * (n (a + b) : ℝ)) * (multiplicity n : ℝ) := by
    rcases h' with ⟨_, _, hab⟩; rcases eq_or_ne a b with rfl | hne
    · simp only [D, ↓reduceIte] at hnat hab ⊢
      have hnatR : (multiplicity n'.1 : ℝ) * ((n'.1 a : ℝ) * ((n'.1 a - 1 : ℕ) : ℝ)) =
          ((N + 1 : ℝ) * (n (a + a) : ℝ)) * (multiplicity n : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (by omega : 1 ≤ n'.1 a)] at hnatR; push_cast at hnatR; exact hnatR
    · simp only [D, hne, ↓reduceIte] at hnat ⊢
      have hnatR : (multiplicity n'.1 : ℝ) * ((n'.1 a : ℝ) * (n'.1 b : ℝ)) =
          ((N + 1 : ℝ) * (n (a + b) : ℝ)) * (multiplicity n : ℝ) := by exact_mod_cast hnat
      simpa [sub_zero] using hnatR
  have hden1 : (multiplicity n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (multiplicity_pos n))
  have hden2 : (n'.1 a : ℝ) * ((n'.1 b : ℝ) - if a = b then 1 else 0) ≠ 0 := by
    rcases h' with ⟨_, _, hab⟩; rcases eq_or_ne a b with rfl | hne
    · simp only [↓reduceIte] at hab ⊢
      have ha2 : (2 : ℝ) ≤ (n'.1 a : ℝ) := by exact_mod_cast hab
      nlinarith
    · simp only [hne, ↓reduceIte, sub_zero] at hab ⊢
      have ha1 : (1 : ℝ) ≤ (n'.1 a : ℝ) := by exact_mod_cast hab.1
      have hb1 : (1 : ℝ) ≤ (n'.1 b : ℝ) := by exact_mod_cast hab.2
      nlinarith
  exact (div_eq_div_iff hden1 hden2).mpr hcast

/-- Unbiased microcanonical partition function $\Omega^\circ_{M,N} = \binom{M - 1}{N - 1}$. -/
def unbiasedPartitionFn (M N : ℕ) : ℕ := (M - 1).choose (N - 1)

lemma unbiasedPartitionFn_def (M N : ℕ) :
    unbiasedPartitionFn M N = (M - 1).choose (N - 1) := by
  unfold unbiasedPartitionFn; rfl

private lemma card_finAntidiagonal_succ (d r : ℕ) :
    (Finset.finAntidiagonal (d + 1) r).card = (d + r).choose d := by
  induction d generalizing r with
  | zero =>
    have h1 : Finset.finAntidiagonal 1 r = {fun _ ↦ r} := by
      ext f; simp only [Finset.mem_finAntidiagonal, Fintype.sum_unique, Finset.mem_singleton]
      exact ⟨fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i]; exact h, fun h ↦ by simp [h]⟩
    simp [h1]
  | succ d ih =>
    have hsum_choose : ∀ r, ∑ k ∈ Finset.range (r + 1), (d + k).choose d =
        (d + 1 + r).choose (d + 1) := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr, show d + (r + 1) = d + 1 + r by omega,
          add_comm ((d + 1 + r).choose (d + 1)), ← Nat.choose_succ_succ (d + 1 + r) d]
        congr 1
    have hcard : (Finset.finAntidiagonal (d + 2) r).card =
        ∑ x ∈ Finset.antidiagonal r, (Finset.finAntidiagonal (d + 1) x.2).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun f _ ↦ ⟨(f 0, ∑ i : Fin (d + 1), f i.succ), Fin.tail f⟩)
        (fun f hf ↦ ?_) (fun f₁ _ f₂ _ heq ↦ ?_) (fun ⟨ab, g⟩ hmem ↦ ?_)
      · rw [Finset.mem_finAntidiagonal, Fin.sum_univ_succ] at hf
        exact Finset.mem_sigma.mpr ⟨Finset.mem_antidiagonal.mpr hf,
          Finset.mem_finAntidiagonal.mpr rfl⟩
      · have h0 : f₁ 0 = f₂ 0 := congrArg (fun p ↦ p.1.1) heq
        have ht : Fin.tail f₁ = Fin.tail f₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
        ext i; refine Fin.cases h0 (fun j ↦ congrFun ht j) i
      · simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_finAntidiagonal] at hmem
        refine ⟨Fin.cons ab.1 g, Finset.mem_finAntidiagonal.mpr ?_, ?_⟩
        · simp [Fin.sum_univ_succ, hmem.1, hmem.2]
        · ext1
          · simp [hmem.2]
          · simp
    rw [hcard, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun _ b ↦ (Finset.finAntidiagonal (d + 1) b).card)]
    simp_rw [ih]
    have hflip : ∑ k ∈ Finset.range (r + 1), (d + (r - k)).choose d =
        ∑ k ∈ Finset.range (r + 1), (d + k).choose d := by
      rw [← Finset.sum_range_reflect (fun k ↦ (d + k).choose d) (r + 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
    rw [hflip, hsum_choose r]

private lemma card_fiber_eq_multinomial (s : Finset ℕ) :
    ∀ (m : ℕ → ℕ) (n : ℕ), ∑ k ∈ s, m k = n →
      ((Fintype.piFinset fun _ : Fin n ↦ s).filter
        (fun f ↦ ∀ k ∈ s, (Finset.univ.filter (fun i ↦ f i = k)).card = m k)).card =
        Nat.multinomial s m := by
  induction s using Finset.induction_on with
  | empty =>
    intro m n hn; simp only [Finset.sum_empty] at hn; subst hn
    have h1 : (Fintype.piFinset fun _ : Fin 0 ↦ (∅ : Finset ℕ)).filter
        (fun f ↦ ∀ k ∈ (∅ : Finset ℕ), (Finset.univ.filter (fun i ↦ f i = k)).card = m k) =
        {fun i ↦ Fin.elim0 i} := by
      ext f; simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ funext fun i ↦ Fin.elim0 i, fun _ ↦ ⟨fun i ↦ Fin.elim0 i, by simp⟩⟩
    rw [h1, Finset.card_singleton, Nat.multinomial_empty]
  | insert a s ha ih =>
    intro m n hn; rw [Finset.sum_insert ha] at hn; let n' := ∑ k ∈ s, m k
    let S := (Fintype.piFinset fun _ : Fin n ↦ insert a s).filter
      (fun f ↦ ∀ k ∈ insert a s, (Finset.univ.filter (fun i ↦ f i = k)).card = m k)
    let P := (Finset.univ : Finset (Fin n)).powersetCard (m a)
    let Φ : Finset (Fin n) → Finset (Fin n → ℕ) := fun A ↦
      S.filter fun f ↦ Finset.univ.filter (fun i ↦ f i = a) = A
    have hpart : S.card = ∑ A ∈ P, (Φ A).card :=
      Finset.card_eq_sum_card_fiberwise fun f hf ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2 a (Finset.mem_insert_self a s)⟩
    have hfiber : ∀ A ∈ P, (Φ A).card = Nat.multinomial s m := fun A hA ↦ by
      obtain ⟨_, hA_card⟩ := Finset.mem_powersetCard.mp hA
      let e : Fin n' ≃o (Aᶜ : Finset (Fin n)) :=
        Aᶜ.orderIsoOfFin (by rw [Finset.card_compl, Fintype.card_fin, hA_card]; omega)
      rw [← ih m n' rfl]
      refine Finset.card_bij (fun f _ j ↦ f (e j).1) ?_
        (fun f₁ hf₁ f₂ hf₂ heq ↦ ?_) ?_
      · intro f hf; simp only [Φ, S, Finset.mem_filter, Fintype.mem_piFinset] at hf ⊢
        obtain ⟨⟨hf_mem, hf_cnt⟩, hfA⟩ := hf
        refine ⟨fun j ↦ Or.resolve_left (Finset.mem_insert.mp (hf_mem (e j).1))
            fun hfa ↦ Finset.mem_compl.mp (e j).2
              ((Finset.ext_iff.mp hfA (e j).1).mp
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩)),
          fun k hk ↦ ?_⟩
        have hka : k ≠ a := fun hka ↦ ha (hka ▸ hk)
        rw [← hf_cnt k (Finset.mem_insert_of_mem hk)]
        refine Finset.card_bij (fun j _ ↦ (e j).1)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ heq ↦ e.injective (Subtype.ext heq)) (fun i hi ↦ ?_)
        have hfi : f i = k := (Finset.mem_filter.mp hi).2
        have hi_notA : i ∉ A := fun hiA ↦ by
          have hi_mem : i ∈ Finset.univ.filter (fun i ↦ f i = a) := by rw [hfA]; exact hiA
          exact hka (hfi.symm.trans (Finset.mem_filter.mp hi_mem).2)
        exact ⟨e.symm ⟨i, Finset.mem_compl.mpr hi_notA⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfi]⟩, by simp⟩
      · simp only [Φ, Finset.mem_filter] at hf₁ hf₂
        ext i; by_cases hi : i ∈ A
        · have h1 : i ∈ Finset.univ.filter (fun i ↦ f₁ i = a) := by rw [hf₁.2]; exact hi
          have h2 : i ∈ Finset.univ.filter (fun i ↦ f₂ i = a) := by rw [hf₂.2]; exact hi
          exact ((Finset.mem_filter.mp h1).2).trans ((Finset.mem_filter.mp h2).2).symm
        · let j := e.symm ⟨i, Finset.mem_compl.mpr hi⟩
          have hj : (e j).1 = i := by simp [j]
          simpa [hj] using congrFun heq j
      · intro g hg; simp only [Finset.mem_filter, Fintype.mem_piFinset] at hg
        let f : Fin n → ℕ := fun i ↦
          if hi : i ∈ A then a else g (e.symm ⟨i, Finset.mem_compl.mpr hi⟩)
        have hfA : Finset.univ.filter (fun i ↦ f i = a) = A := by
          ext i; simp only [f, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi : i ∈ A; · simp [hi]
          · simp only [hi, ↓reduceDIte, iff_false]
            exact fun hga ↦ ha (hga ▸ hg.1 _)
        have hmem_f : f ∈ Φ A := by
          simp only [Φ, S, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨⟨fun i ↦ ?_, fun k hk ↦ ?_⟩, hfA⟩
          · dsimp only [f]; split_ifs
            · exact Finset.mem_insert_self a s
            · exact Finset.mem_insert_of_mem (hg.1 _)
          · rcases Finset.mem_insert.mp hk with rfl | hks
            · rw [hfA, hA_card]
            · have hka : k ≠ a := fun hka ↦ ha (hka ▸ hks)
              rw [← hg.2 k hks]
              refine Finset.card_bij (fun i hi ↦ e.symm ⟨i, Finset.mem_compl.mpr fun hiA ↦ by
                  have hfi : f i = k := (Finset.mem_filter.mp hi).2
                  simp only [f, hiA, ↓reduceDIte] at hfi; exact hka hfi.symm⟩)
                (fun i hi ↦ ?_) (fun _ _ _ _ heq ↦ by simpa using congrArg (fun z ↦ (e z).1) heq)
                (fun j hj ↦ ?_)
              · have hfi : f i = k := (Finset.mem_filter.mp hi).2
                have hiA : i ∉ A := fun hiA ↦ by
                  simp only [f, hiA, ↓reduceDIte] at hfi; exact hka hfi.symm
                simp only [f, hiA, ↓reduceDIte] at hfi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfi⟩
              · refine ⟨(e j).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
                simp [f, Finset.mem_compl.mp (e j).2, (Finset.mem_filter.mp hj).2]
        exact ⟨f, ⟨hmem_f, funext fun j ↦ by simp [f, Finset.mem_compl.mp (e j).2]⟩⟩
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, ← hn, Nat.multinomial_insert ha]

/-- Stars-and-bars normalization of the unbiased ensemble: for $1 \le N \le M$,
$\sum_{\mathbf{n} \in \mathcal{E}_{M,N}} \mathbf{n}! = \binom{M - 1}{N - 1}$. -/
theorem sum_multiplicity_eq_unbiasedPartitionFn {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    ∑ n ∈ ensembleFinset M N, multiplicity n.1 = unbiasedPartitionFn M N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0); let r := M - (d + 1)
  let tupleDist : (Fin (d + 1) → ℕ) → ℕ →₀ ℕ := fun f ↦
    ∑ i : Fin (d + 1), Finsupp.single (f i + 1) 1
  have hsum_apply : ∀ (s : Finset (Fin (d + 1))) (g : Fin (d + 1) → ℕ →₀ ℕ) (k : ℕ),
      (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := fun s g k ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha => simp [Finset.sum_insert ha]
  have htd_apply : ∀ (f : Fin (d + 1) → ℕ) (k : ℕ),
      tupleDist f k = (Finset.univ.filter fun i : Fin (d + 1) ↦ f i + 1 = k).card := fun f k ↦ by
    dsimp only [tupleDist]; rw [hsum_apply, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Finsupp.single_apply]
  have htd_total : ∀ f : Fin (d + 1) → ℕ,
      tupleDist f 0 = 0 ∧ (tupleDist f).sum (fun _ c ↦ c) = d + 1 ∧
        (tupleDist f).sum (fun k c ↦ k * c) = ∑ i, (f i + 1) := by
    intro f
    let B := (Finset.univ.image fun i : Fin (d + 1) ↦ f i + 1)
    have hsupp : (tupleDist f).support ⊆ B := fun k hk ↦ by
      rw [Finsupp.mem_support_iff, htd_apply, Finset.card_ne_zero] at hk
      obtain ⟨i, hi⟩ := hk
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
    refine ⟨by simp [htd_apply], ?_, ?_⟩
    · rw [Finsupp.sum_of_support_subset _ hsupp (fun _ c ↦ c) (fun _ _ ↦ rfl)]; simp_rw [htd_apply]
      simpa using (Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := B)
        (f := fun i : Fin (d + 1) ↦ f i + 1)
        (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm
    · rw [Finsupp.sum_of_support_subset _ hsupp (fun k c ↦ k * c) (fun _ _ ↦ by simp)]
      simp_rw [htd_apply, Finset.card_filter, Finset.mul_sum]; rw [Finset.sum_comm]
      have hinner : ∀ i : Fin (d + 1),
          ∑ k ∈ B, k * (if f i + 1 = k then 1 else 0) = f i + 1 := fun i ↦ by
        rw [Finset.sum_eq_single (f i + 1) (fun _ _ hne ↦ by simp [Ne.symm hne])
          (fun hnot ↦ absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hnot)]; simp
      simp_rw [hinner]
  have htd_mem : ∀ f ∈ Finset.finAntidiagonal (d + 1) r,
      tupleDist f 0 = 0 ∧ (tupleDist f).sum (fun _ c ↦ c) = d + 1 ∧
        (tupleDist f).sum (fun k c ↦ k * c) = M := fun f hf ↦ by
    obtain ⟨h0, hc, hm⟩ := htd_total f
    have hsum_f : ∑ i, f i = r := Finset.mem_finAntidiagonal.mp hf
    refine ⟨h0, hc, hm.trans ?_⟩
    rw [Finset.sum_add_distrib, hsum_f, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]; omega
  let f₀ : Fin (d + 1) → ℕ := Function.update (fun _ ↦ 0) ⟨0, Nat.succ_pos d⟩ r
  have hf₀ : f₀ ∈ Finset.finAntidiagonal (d + 1) r := by
    rw [Finset.mem_finAntidiagonal,
      Finset.sum_eq_single 0 (fun i _ hi ↦ by simp [f₀, hi]) (fun h ↦ absurd (Finset.mem_univ 0) h)]
    simp [f₀]
  let defaultDist : FeasibleDist M (d + 1) := ⟨tupleDist f₀, htd_mem f₀ hf₀⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (s := Finset.finAntidiagonal (d + 1) r)
    (t := ensembleFinset M (d + 1))
    (f := fun f ↦ if hf : f ∈ Finset.finAntidiagonal (d + 1) r then
      (⟨tupleDist f, htd_mem f hf⟩ : FeasibleDist M (d + 1)) else defaultDist)
    (fun _ _ ↦ (mem_ensembleFinset_iff M (d + 1) _).mpr trivial)
  rw [card_finAntidiagonal_succ, show (d + r).choose d = unbiasedPartitionFn M (d + 1) by
    unfold unbiasedPartitionFn; congr 1; omega] at hpart
  rw [hpart]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsupp : n.1.support ⊆ Finset.Icc 1 M := n.support_subset_Icc_one_M hN hNM
  have hsum_c : ∑ k ∈ Finset.Icc 1 M, n.1 k = d + 1 :=
    (Finsupp.sum_of_support_subset _ hsupp (fun _ c ↦ c) (fun _ _ ↦ rfl)).symm.trans n.sum_count
  have hsum_m : ∑ k ∈ Finset.Icc 1 M, k * n.1 k = M :=
    (Finsupp.sum_of_support_subset _ hsupp (fun k c ↦ k * c) (fun _ _ ↦ by simp)).symm.trans
      n.sum_mass
  let m : ℕ → ℕ := fun k ↦ n.1 (k + 1)
  have himg : (Finset.range M).image (· + 1) = Finset.Icc 1 M := by
    ext x; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hx1, hxM⟩ ↦ ⟨x - 1, by omega, by omega⟩⟩
  have hsm : ∑ k ∈ Finset.range M, m k = d + 1 := by
    rw [← hsum_c, ← himg, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
  have hmult : Nat.multinomial (Finset.range M) m = multiplicity n.1 := by
    rw [multiplicity, Finsupp.multinomial_eq_of_support_subset hsupp,
      Nat.multinomial, Nat.multinomial, hsm, hsum_c, ← himg,
      Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
  rw [← hmult, ← card_fiber_eq_multinomial (Finset.range M) m (d + 1) hsm]
  refine Finset.card_bij (fun f _ ↦ f) ?_ (fun _ _ _ _ h ↦ h) ?_
  · intro f hf; simp only [Finset.mem_filter, Fintype.mem_piFinset] at hf
    obtain ⟨hfs, hcnt⟩ := hf
    have hcnt1 : ∀ j ∈ Finset.Icc 1 M,
        (Finset.univ.filter fun i : Fin (d + 1) ↦ f i + 1 = j).card = n.1 j := fun j hj ↦ by
      have hj1 := (Finset.mem_Icc.mp hj).1; have hjM := (Finset.mem_Icc.mp hj).2
      have h := hcnt (j - 1) (Finset.mem_range.mpr (by omega))
      simp only [m, Nat.sub_add_cancel hj1] at h
      have heq_set : (Finset.univ.filter fun i : Fin (d + 1) ↦ f i + 1 = j) =
          Finset.univ.filter fun i : Fin (d + 1) ↦ f i = j - 1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rwa [heq_set]
    have hsum_f : ∑ i, f i = r := by
      have h1 : ∑ i : Fin (d + 1), (f i + 1) = M := by
        have hpart2 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc 1 M)
          (g := fun i : Fin (d + 1) ↦ f i + 1) (f := fun i : Fin (d + 1) ↦ f i + 1)
          (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega,
            by have := Finset.mem_range.mp (hfs i); omega⟩)
        rw [← hpart2]; conv_rhs => rw [← hsum_m]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hinner : ∑ i ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ f i + 1 = j), (f i + 1) =
            ∑ _ ∈ Finset.univ.filter (fun i : Fin (d + 1) ↦ f i + 1 = j), j :=
          Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2
        rw [hinner, Finset.sum_const, hcnt1 j hj, smul_eq_mul, mul_comm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one] at h1; omega
    have hmem_fa : f ∈ Finset.finAntidiagonal (d + 1) r := Finset.mem_finAntidiagonal.mpr hsum_f
    have htd_eq : tupleDist f = n.1 := by
      ext k; rw [htd_apply]; rcases eq_or_ne k 0 with rfl | hk0
      · simp [n.apply_zero]
      · by_cases hkM : k ≤ M
        · exact hcnt1 k (Finset.mem_Icc.mpr ⟨by omega, hkM⟩)
        · have hnk0 : n.1 k = 0 := Finsupp.notMem_support_iff.mp fun hs ↦ by
            have := (Finset.mem_Icc.mp (hsupp hs)).2; omega
          rw [hnk0, Finset.card_eq_zero]; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          have := Finset.mem_range.mp (hfs i); omega
    exact Finset.mem_filter.mpr
      ⟨hmem_fa, by simp only [hmem_fa, ↓reduceDIte]; exact Subtype.ext htd_eq⟩
  · intro f hf; rw [Finset.mem_filter] at hf
    have hmem_fa : f ∈ Finset.finAntidiagonal (d + 1) r := hf.1
    have hsum_f : ∑ i, f i = r := Finset.mem_finAntidiagonal.mp hmem_fa
    have hfeq := hf.2; simp only [hmem_fa, ↓reduceDIte] at hfeq
    have htd : tupleDist f = n.1 := congrArg Subtype.val hfeq
    have hmem_pi : f ∈ (Fintype.piFinset fun _ : Fin (d + 1) ↦ Finset.range M).filter
        (fun f ↦ ∀ k ∈ Finset.range M,
          (Finset.univ.filter (fun i ↦ f i = k)).card = m k) := by
      simp only [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ Finset.mem_range.mpr (by
          have hle : f i ≤ r :=
            hsum_f ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          omega),
        fun k _ ↦ ?_⟩
      have hc := congrFun (congrArg DFunLike.coe htd) (k + 1)
      rw [htd_apply] at hc; simp_rw [Nat.add_right_cancel_iff] at hc; exact hc
    exact ⟨f, ⟨hmem_pi, rfl⟩⟩

end

end Papers.arxiv_2009_07017
