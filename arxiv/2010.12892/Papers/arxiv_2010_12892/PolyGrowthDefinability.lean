module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christoph Haase, Jakub Różycki, "On the Expressiveness of Büchi Arithmetic", arXiv:2010.12892
(v3), https://arxiv.org/abs/2010.12892. Original paper copyright (c) 2020 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2010_12892.PolyGrowthWords

import Mathlib.Data.Finset.Sort
import Mathlib.ModelTheory.Arithmetic.Presburger.Definability

/-!
# Existential Büchi Definability of Polynomial-Growth Regular Languages

Formalizes the star-chain induction and main theorems of Section 5 (*Existential Büchi arithmetic
defines regular languages of polynomial growth*, lines 884–907 and 1001–1062 of `main.tex`,
`arXiv:2010.12892v3`) of Haase and Różycki (2021):
- Ultimate periodicity of length sets of regular languages
  (`exists_ultimatelyPeriodicTuple_lengths_of_isRegular`).
- Inductive $\Sigma_1\text{-}\mathbf{BA}_p$ definability of plus-chains (`plusChain`,
  `definableSigma1_evalPlusChain`) and star-chains $v_0 w_1^* v_1 \cdots w_k^* v_k$
  (`definableSigma1_evalStarChain`, Proposition 2 `prop:poly-growth-re-ba`).
- Inclusion of polynomial-growth regular languages in existential Büchi arithmetic
  $\mathbf{PREG}_p \subseteq \Sigma_1\text{-}\mathbf{BA}_p$ (`preg_subset_sigmaOneBA`,
  Theorem 3 `thm:preg-ba`).
- Incomparability with Presburger arithmetic $\mathbf{PREG}_p \not\subseteq \mathbf{PA}$
  (`preg_not_subset_PA`, Section 5 remark at lines 1058–1062).

## Main declarations

- `Papers.arxiv_2010_12892.exists_ultimatelyPeriodicTuple_lengths_of_isRegular`.
- `Papers.arxiv_2010_12892.plusChain`, `Papers.arxiv_2010_12892.definableSigma1_evalPlusChain`,
  `Papers.arxiv_2010_12892.definableSigma1_evalStarChain`.
- `Papers.arxiv_2010_12892.preg_subset_sigmaOneBA`,
  `Papers.arxiv_2010_12892.preg_not_subset_PA`.

## Source correspondence

- `main.tex` (`arXiv:2010.12892v3`, Section 5, lines 884–907 and lines 1001–1062):
  Theorem 3 (`thm:preg-ba`), Proposition 2 (`prop:poly-growth-re-ba`), and the Section 5 remark
  ($\mathbf{PREG}_p \not\subseteq \mathbf{PA}$).

## Formalization notes

- Off-by-`p` exponent slips in the source formulas for $\Phi_{U, w^+}(x)$ (line 990),
  $\Psi_{k+1}(x)$ (lines 1028–1029), and $\Phi_{k+1}(x)$ (lines 1044–1045) are documented with
  witnesses and amended in `Papers/arxiv_2010_12892/PolyGrowthWords.lean` and `joinPlusFormula`.
-/

@[expose] public section

namespace Papers.arxiv_2010_12892

open scoped Computability Pointwise

/-! ### 5. Regular Length Sets, Star-Chain Definability,
$\mathbf{PREG}_p \subseteq \Sigma_1\text{-}\mathbf{BA}_p$, and
$\mathbf{PREG}_p \not\subseteq \mathbf{PA}$ -/

private lemma eventually_periodic_of_iter {β : Type*} [Finite β] (f : β → β) (x₀ : β) :
    ∃ t ℓ : ℕ, 0 < ℓ ∧ ∀ m : ℕ, f^[t + ℓ + m] x₀ = f^[t + m] x₀ := by
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ f^[n] x₀)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨a, b - a, by omega, fun m ↦ ?_⟩
    rw [Nat.add_sub_of_le hlt.le, add_comm b m, Function.iterate_add_apply, ← hab,
      ← Function.iterate_add_apply, add_comm m a]
  · refine ⟨b, a - b, by omega, fun m ↦ ?_⟩
    rw [Nat.add_sub_of_le hgt.le, add_comm a m, Function.iterate_add_apply, hab,
      ← Function.iterate_add_apply, add_comm m b]

private lemma semilinear_to_ultimatelyPeriodicTuple {S : Set ℕ} (hS : IsSemilinearSet S) :
    ∃ U : UltimatelyPeriodicTuple, U.eval = S := by
  classical
  obtain ⟨t, ℓ, hℓ, hper⟩ := Nat.isSemilinearSet_iff_ultimately_periodic.mp hS
  have hper_mul : ∀ (i r : ℕ), t + r ∈ S ↔ t + r + ℓ * i ∈ S := by
    intro i r; induction i with
    | zero => simp
    | succ i ih => rw [Nat.mul_succ, ← add_assoc, ← hper (t + r + ℓ * i) (by omega)]; exact ih
  refine ⟨⟨t, ℓ, hℓ, (Finset.range t).filter (· ∈ S),
    (Finset.range ℓ).filter (fun r ↦ t + r ∈ S)⟩, ?_⟩
  ext n; simp only [UltimatelyPeriodicTuple.mem_eval_iff, Finset.mem_filter, Finset.mem_range]
  refine ⟨?_, fun hn ↦ ?_⟩
  · rintro (⟨_, hn⟩ | ⟨r, hr, i, rfl⟩)
    · exact hn
    · exact (hper_mul i r).mp hr.2
  · by_cases hnt : n < t
    · exact Or.inl ⟨hnt, hn⟩
    · right; have hn_eq : n = t + (n - t) % ℓ + ℓ * ((n - t) / ℓ) := by
        have := Nat.mod_add_div (n - t) ℓ; omega
      refine ⟨(n - t) % ℓ, ⟨Nat.mod_lt _ hℓ, ?_⟩, (n - t) / ℓ, hn_eq⟩
      rwa [hper_mul ((n - t) / ℓ) ((n - t) % ℓ), ← hn_eq]

private lemma isSemilinearSet_ultimatelyPeriodicTuple (U : UltimatelyPeriodicTuple) :
    IsSemilinearSet U.eval := by
  have heq : U.eval = (U.base : Set ℕ) ∪
      ⋃ r ∈ U.residues, {n : ℕ | ∃ i : ℕ, n = U.threshold + r + U.period * i} := by
    ext n; simp [UltimatelyPeriodicTuple.mem_eval_iff]
  rw [heq]; refine (IsSemilinearSet.of_finite U.base.finite_toSet).union
    (IsSemilinearSet.biUnion_finset (s := U.residues) fun r _ ↦
      IsLinearSet.isSemilinearSet
        ⟨U.threshold + r, {U.period}, Set.finite_singleton U.period, ?_⟩)
  ext n; simp only [Set.mem_vadd_set, SetLike.mem_coe, AddSubmonoid.mem_closure_singleton,
    smul_eq_mul, vadd_eq_add, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i * U.period, ⟨i, rfl⟩, ?_⟩
    rw [hi, Nat.mul_comm, Nat.add_comm]
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    refine ⟨i, ?_⟩
    rw [← h, Nat.mul_comm, Nat.add_comm]

/-- The length set `{n : ℕ | ∃ w ∈ L, w.length = n}` of any regular language `L` is represented by
an `UltimatelyPeriodicTuple`. -/
theorem exists_ultimatelyPeriodicTuple_lengths_of_isRegular {α : Type*} {L : Language α}
    (hL : L.IsRegular) :
    ∃ U : UltimatelyPeriodicTuple, U.eval = {n : ℕ | ∃ w ∈ L, w.length = n} := by
  classical
  obtain ⟨σ, _, D, rfl⟩ := hL
  by_cases hα : Nonempty α
  · let stepSet : Finset σ → Finset σ := fun S ↦
      S.biUnion fun q ↦ Finset.univ.filter fun q' ↦ ∃ a : α, D.step q a = q'
    have hreach : ∀ (n : ℕ) (q : σ),
        q ∈ stepSet^[n] {D.start} ↔ ∃ w : List α, w.length = n ∧ D.eval w = q := by
      intro n; induction n with
      | zero =>
        intro q; simp only [Function.iterate_zero, id_eq, Finset.mem_singleton]
        refine ⟨by rintro rfl; exact ⟨[], rfl, rfl⟩, ?_⟩
        rintro ⟨_ | _, hlen, rfl⟩ <;> simp at hlen ⊢
      | succ n ih =>
        intro q; rw [Function.iterate_succ_apply']
        simp only [stepSet, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, ih]
        exact ⟨fun ⟨_, ⟨w, hwlen, rfl⟩, a, ha⟩ ↦
            ⟨w ++ [a], by simp [hwlen], by simp [DFA.eval_append_singleton, ha]⟩,
          fun ⟨w, hwlen, hq⟩ ↦ by
            obtain ⟨u, a, rfl⟩ : ∃ u a, w = u ++ [a] := by
              cases w using List.reverseRecOn with
              | nil => simp at hwlen | append_singleton u a => exact ⟨u, a, rfl⟩
            exact ⟨D.eval u, ⟨u, by simpa using hwlen, rfl⟩,
              a, by simp [DFA.eval_append_singleton, ← hq]⟩⟩
    obtain ⟨t, ℓ, hℓ, hper_iter⟩ := eventually_periodic_of_iter stepSet {D.start}
    have hiff : ∀ k : ℕ,
        (∃ w ∈ D.accepts, w.length = k) ↔ ∃ q ∈ stepSet^[k] {D.start}, q ∈ D.accept := fun k ↦
      ⟨fun ⟨w, hw, hk⟩ ↦ hk ▸ ⟨D.eval w, (hreach w.length (D.eval w)).mpr ⟨w, rfl, rfl⟩, hw⟩,
       fun ⟨q, hq, hacc⟩ ↦ by obtain ⟨w, hwlen, rfl⟩ := (hreach k q).mp hq; exact ⟨w, hacc, hwlen⟩⟩
    have hsemi : IsSemilinearSet {n : ℕ | ∃ w ∈ D.accepts, w.length = n} :=
      Nat.isSemilinearSet_iff_ultimately_periodic.mpr ⟨t, ℓ, hℓ, fun n hn ↦ by
        simp only [Set.mem_ofPred_eq]
        rw [hiff n, hiff (n + ℓ)]
        have heq : stepSet^[n + ℓ] {D.start} = stepSet^[n] {D.start} := by
          rw [show n + ℓ = t + ℓ + (n - t) by omega, hper_iter (n - t),
            ← show n = t + (n - t) by omega]
        rw [heq]⟩
    exact semilinear_to_ultimatelyPeriodicTuple hsemi
  · have hemp : IsEmpty α := not_nonempty_iff.mp hα
    have hsub : {n : ℕ | ∃ w ∈ D.accepts, w.length = n} ⊆ {0} := by
      rintro n ⟨_ | ⟨a, _⟩, _, rfl⟩
      · exact Set.mem_singleton 0
      · exact hemp.elim a
    exact semilinear_to_ultimatelyPeriodicTuple
      (IsSemilinearSet.of_finite ((Set.finite_singleton 0).subset hsub))

/-- Plus-chain language $v_0 w_1^+ v_1 \cdots w_k^+ v_k$ where every loop word $w_i$ is repeated
at least once. -/
def plusChain {α : Type*} (v₀ : List α) : List (List α × List α) → Language α
  | [] => {v₀}
  | (w, v) :: segs => {v₀} * ({w} : Language α)∗ * {w} * plusChain v segs

private lemma mem_plusChain_nil_iff {α : Type*} (v₀ u : List α) :
    u ∈ plusChain v₀ [] ↔ u = v₀ := Set.mem_singleton_iff

private lemma mem_plusChain_cons_iff {α : Type*} (v₀ w v : List α)
    (segs : List (List α × List α)) (u : List α) :
    u ∈ plusChain v₀ ((w, v) :: segs) ↔
      ∃ m : ℕ, ∃ z ∈ plusChain v segs, u = v₀ ++ (List.replicate (m + 1) w).flatten ++ z := by
  simp only [plusChain, Language.mem_mul, mem_kstar_singleton_iff]; constructor
  · rintro ⟨_, ⟨_, ⟨_, hv₀, _, ⟨m, rfl⟩, rfl⟩, _, hw, rfl⟩, z, hz, rfl⟩
    rw [Set.mem_singleton_iff.mp hv₀, Set.mem_singleton_iff.mp hw]; refine ⟨m, z, hz, ?_⟩
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    simp [List.append_assoc]
  · rintro ⟨m, z, hz, rfl⟩; rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact ⟨v₀ ++ (List.replicate m w).flatten ++ w,
      ⟨v₀ ++ (List.replicate m w).flatten,
        ⟨v₀, Set.mem_singleton v₀, _, ⟨m, rfl⟩, rfl⟩, w, Set.mem_singleton w, rfl⟩,
      z, hz, by simp [List.append_assoc]⟩

private lemma plusChain_nonempty {α : Type*} (v₀ : List α) :
    ∀ segs : List (List α × List α), (plusChain v₀ segs).Nonempty
  | [] => ⟨v₀, Set.mem_singleton v₀⟩
  | (w, v) :: rest => by
    obtain ⟨z, hz⟩ := plusChain_nonempty v rest; exact ⟨v₀ ++ (List.replicate 1 w).flatten ++ z,
      (mem_plusChain_cons_iff v₀ w v rest _).mpr ⟨0, z, hz, rfl⟩⟩

private lemma append_mem_plusChain {α : Type*} (x v₀ : List α)
    (segs : List (List α × List α)) {z : List α} (hz : z ∈ plusChain v₀ segs) :
    x ++ z ∈ plusChain (x ++ v₀) segs := by
  cases segs with
  | nil => rw [mem_plusChain_nil_iff] at hz ⊢; subst hz; rfl
  | cons seg rest =>
    rcases seg with ⟨w, v⟩; rw [mem_plusChain_cons_iff] at hz ⊢
    obtain ⟨m, y, hy, rfl⟩ := hz; exact ⟨m, y, hy, by simp [List.append_assoc]⟩

private lemma mem_plusChain_append_iff {α : Type*} (x v₀ : List α)
    (segs : List (List α × List α)) (u : List α) :
    u ∈ plusChain (x ++ v₀) segs ↔ ∃ z ∈ plusChain v₀ segs, u = x ++ z := by
  constructor
  · intro hu; cases segs with
    | nil => rw [mem_plusChain_nil_iff] at hu; exact ⟨v₀, Set.mem_singleton v₀, hu⟩
    | cons seg rest =>
      rcases seg with ⟨w, v⟩; rw [mem_plusChain_cons_iff] at hu
      obtain ⟨m, y, hy, rfl⟩ := hu; exact ⟨v₀ ++ (List.replicate (m + 1) w).flatten ++ y,
        (mem_plusChain_cons_iff v₀ w v rest _).mpr ⟨m, y, hy, rfl⟩, by simp [List.append_assoc]⟩
  · rintro ⟨z, hz, rfl⟩; exact append_mem_plusChain x v₀ segs hz

private def starChainToPlusChains {α : Type*} [DecidableEq α] :
    List α → List (List α × List α) → Finset (List α × List (List α × List α))
  | v₀, [] => {(v₀, [])}
  | v₀, (w, v) :: rest =>
    starChainToPlusChains (v₀ ++ v) rest ∪
      (starChainToPlusChains v rest).image fun p ↦ (v₀, (w, p.1) :: p.2)

private lemma mem_starChain_iff_exists_plusChain {α : Type*} [DecidableEq α] :
    ∀ (v₀ : List α) (segs : List (List α × List α)) (u : List α),
      u ∈ Language.starChain v₀ segs ↔
        ∃ p ∈ starChainToPlusChains v₀ segs, u ∈ plusChain p.1 p.2
  | v₀, [], u => by
    rw [Language.mem_starChain_nil_iff]
    simp [starChainToPlusChains, mem_plusChain_nil_iff]
  | v₀, (w, v) :: rest, u => by
    rw [Language.mem_starChain_cons_iff, starChainToPlusChains]; constructor
    · rintro ⟨n, z, hz, rfl⟩; cases n with
      | zero =>
        have hz' : v₀ ++ z ∈ Language.starChain (v₀ ++ v) rest := by
          rw [← Language.singleton_mul_starChain]
          exact Language.append_mem_mul (Set.mem_singleton v₀) hz
        obtain ⟨p, hp, hu⟩ := (mem_starChain_iff_exists_plusChain (v₀ ++ v) rest (v₀ ++ z)).mp hz'
        exact ⟨p, Finset.mem_union_left _ hp, by simpa using hu⟩
      | succ m =>
        obtain ⟨p, hp, hz'⟩ := (mem_starChain_iff_exists_plusChain v rest z).mp hz
        exact ⟨(v₀, (w, p.1) :: p.2), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩),
          (mem_plusChain_cons_iff v₀ w p.1 p.2 _).mpr ⟨m, z, hz', rfl⟩⟩
    · rintro ⟨p, hp, hu⟩; rcases Finset.mem_union.mp hp with hp1 | hp2
      · have hz' : u ∈ Language.starChain (v₀ ++ v) rest :=
          (mem_starChain_iff_exists_plusChain (v₀ ++ v) rest u).mpr ⟨p, hp1, hu⟩
        rw [← Language.singleton_mul_starChain, Language.mem_mul] at hz'
        obtain ⟨a, ha, z, hz, rfl⟩ := hz'; rw [Set.mem_singleton_iff.mp ha]
        exact ⟨0, z, hz, by simp⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp2
        rw [mem_plusChain_cons_iff] at hu; obtain ⟨m, z, hz', rfl⟩ := hu
        exact ⟨m + 1, z, (mem_starChain_iff_exists_plusChain v rest z).mpr ⟨q, hq, hz'⟩, rfl⟩

private lemma mem_addSubmonoid_closure_insert (a : ℕ) (t : Set ℕ) (x : ℕ) :
    x ∈ AddSubmonoid.closure (insert a t) ↔
      ∃ y ∈ AddSubmonoid.closure t, ∃ m : ℕ, y + m * a = x := by
  constructor
  · intro hx; induction hx using AddSubmonoid.closure_induction with
    | mem z hz =>
      rcases Set.mem_insert_iff.mp hz with rfl | hzt
      · exact ⟨0, zero_mem _, 1, by simp⟩
      · exact ⟨z, AddSubmonoid.subset_closure hzt, 0, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨y₁, hy₁, m₁, rfl⟩ := ih₁; obtain ⟨y₂, hy₂, m₂, rfl⟩ := ih₂
      exact ⟨y₁ + y₂, add_mem hy₁ hy₂, m₁ + m₂, by ring⟩
  · rintro ⟨y, hy, m, rfl⟩; have ha : m * a ∈ AddSubmonoid.closure (insert a t) := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul]; exact add_mem ih (AddSubmonoid.subset_closure (Set.mem_insert a t))
    exact add_mem (AddSubmonoid.closure_mono (Set.subset_insert a t) hy) ha

private lemma exists_ultimatelyPeriodicTuple_lengths_plusChain {α : Type*}
    (v₀ : List α) (segs : List (List α × List α)) :
    ∃ U : UltimatelyPeriodicTuple,
      U.eval = {n : ℕ | ∃ u ∈ plusChain v₀ segs, u.length = n} := by
  have hlin : IsLinearSet {n : ℕ | ∃ u ∈ plusChain v₀ segs, u.length = n} := by
    induction segs generalizing v₀ with
    | nil =>
      have heq : {n : ℕ | ∃ u ∈ plusChain v₀ [], u.length = n} = {v₀.length} := by
        ext n; simp [mem_plusChain_nil_iff, eq_comm]
      rw [heq]; exact IsLinearSet.singleton _
    | cons seg rest ih =>
      rcases seg with ⟨w, v⟩; obtain ⟨c, t, ht, heq_rest⟩ := ih v
      refine ⟨v₀.length + w.length + c, insert w.length t, ht.insert w.length, ?_⟩
      ext n; rw [Set.mem_ofPred_eq, Set.mem_vadd_set]
      simp only [SetLike.mem_coe, mem_addSubmonoid_closure_insert, vadd_eq_add,
        mem_plusChain_cons_iff]
      constructor
      · rintro ⟨_, ⟨m, z, hz, rfl⟩, rfl⟩
        have hz_mem : z.length ∈ c +ᵥ (AddSubmonoid.closure t : Set ℕ) := by
          rw [← heq_rest]; exact ⟨z, hz, rfl⟩
        obtain ⟨y, hy, hyz⟩ := Set.mem_vadd_set.mp hz_mem
        refine ⟨y + m * w.length, ⟨y, hy, m, rfl⟩, ?_⟩
        simp only [List.length_append, List.length_flatten, List.map_replicate,
          List.sum_replicate, smul_eq_mul, vadd_eq_add, Nat.succ_mul] at hyz ⊢; omega
      · rintro ⟨_, ⟨y, hy, m, rfl⟩, rfl⟩
        obtain ⟨z, hz, hzy⟩ : c + y ∈ {k : ℕ | ∃ z ∈ plusChain v rest, z.length = k} := by
          rw [heq_rest]; exact Set.mem_vadd_set.mpr ⟨y, hy, rfl⟩
        refine ⟨v₀ ++ (List.replicate (m + 1) w).flatten ++ z, ⟨m, z, hz, rfl⟩, ?_⟩
        simp only [List.length_append, List.length_flatten, List.map_replicate,
          List.sum_replicate, smul_eq_mul, Nat.succ_mul] at hzy ⊢; omega
  exact semilinear_to_ultimatelyPeriodicTuple hlin.isSemilinearSet

private lemma exists_replicate_zero_append_nonzero_of_not_all_zero {p : ℕ} [NeZero p] :
    ∀ (w : List (Fin p)), (¬ ∀ d ∈ w, d.val = 0) →
      ∃ (c : ℕ) (a : Fin p) (u : List (Fin p)), a.val ≠ 0 ∧ w = List.replicate c 0 ++ (a :: u)
  | [], h => absurd (by simp) h
  | d :: w, h => by
    by_cases hd : d.val = 0
    · have hw : ¬ ∀ x ∈ w, x.val = 0 := fun hw' ↦ h fun x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hd
        · exact hw' x hx'
      obtain ⟨c, a, u, ha, rfl⟩ := exists_replicate_zero_append_nonzero_of_not_all_zero w hw
      have hd0 : d = 0 := Fin.ext hd; subst hd0; exact ⟨c + 1, a, u, ha, rfl⟩
    · exact ⟨0, d, w, hd, rfl⟩

private lemma replicate_zero_append_flatten_succ {α : Type*} (z : α) (c : ℕ) (w' : List α) :
    ∀ m : ℕ, (List.replicate (m + 1) (List.replicate c z ++ w')).flatten =
        List.replicate c z ++ (List.replicate m (w' ++ List.replicate c z)).flatten ++ w'
  | 0 => by simp
  | m + 1 => by
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
      replicate_zero_append_flatten_succ z c w' m, List.replicate_succ', List.flatten_append,
      List.flatten_singleton]
    simp [List.append_assoc]

private lemma exists_nonzero_head_plusChain_of_head {p : ℕ} (a : Fin p) (u₀ : List (Fin p))
    (segs : List (List (Fin p) × List (Fin p))) {z : List (Fin p)}
    (hz : z ∈ plusChain (a :: u₀) segs) : ∃ tail : List (Fin p), z = a :: tail := by
  cases segs with
  | nil => rw [mem_plusChain_nil_iff] at hz; exact ⟨u₀, hz⟩
  | cons seg rest =>
    rcases seg with ⟨w, v⟩; rw [mem_plusChain_cons_iff] at hz
    obtain ⟨m, y, _, rfl⟩ := hz; exact ⟨u₀ ++ (List.replicate (m + 1) w).flatten ++ y, rfl⟩

private lemma exists_nonzero_head_plusChain_of_loop {p : ℕ} (a : Fin p) (u₁ v₁ : List (Fin p))
    (rest : List (List (Fin p) × List (Fin p))) {z : List (Fin p)}
    (hz : z ∈ plusChain [] ((a :: u₁, v₁) :: rest)) : ∃ tail : List (Fin p), z = a :: tail := by
  rw [mem_plusChain_cons_iff] at hz; obtain ⟨m, y, _, rfl⟩ := hz
  rw [List.replicate_succ, List.flatten_cons]
  exact ⟨u₁ ++ (List.replicate m (a :: u₁)).flatten ++ y, rfl⟩

/-- Leading-zero decomposition of `plusChain v₀ segs`: either every word in `plusChain v₀ segs`
consists solely of `0` digits, or `plusChain v₀ segs` splits into a leading-zero part with
ultimately periodic length set `V` and a list of `plusChain` pieces of length `≤ segs.length`
whose every word begins with a nonzero digit. -/
private theorem factor_plusChain {p : ℕ} [NeZero p] :
    ∀ (segs : List (List (Fin p) × List (Fin p))) (v₀ : List (Fin p)),
      (∀ u ∈ plusChain v₀ segs, ∀ d ∈ u, d.val = 0) ∨
      ∃ (V : UltimatelyPeriodicTuple)
        (pieces : List (List (Fin p) × List (List (Fin p) × List (Fin p)))),
        (∀ q ∈ pieces, q.2.length ≤ segs.length ∧
          ∀ u ∈ plusChain q.1 q.2, ∃ (a : Fin p) (tail : List (Fin p)),
            a.val ≠ 0 ∧ u = a :: tail) ∧
        (∀ u : List (Fin p), u ∈ plusChain v₀ segs ↔
          ∃ v ∈ V.eval, ∃ q ∈ pieces, ∃ u' ∈ plusChain q.1 q.2, u = List.replicate v 0 ++ u')
  | segs, v₀ => by
    by_cases hv₀ : ∀ d ∈ v₀, d.val = 0
    · cases segs with
      | nil => left; intro u hu; rw [mem_plusChain_nil_iff] at hu; subst hu; exact hv₀
      | cons seg rest =>
        rcases seg with ⟨w₁, v₁⟩
        by_cases hw₁ : ∀ d ∈ w₁, d.val = 0
        · rcases factor_plusChain rest v₁ with hall | ⟨V₁, pieces, hp_props, hp_decomp⟩
          · left; intro u hu; rw [mem_plusChain_cons_iff] at hu
            obtain ⟨m, z, hz, rfl⟩ := hu; intro d hd; simp only [List.mem_append] at hd
            rcases hd with (hd | hd) | hd
            · exact hv₀ d hd
            · obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
              rw [(List.mem_replicate.mp hl).2] at hdl; exact hw₁ d hdl
            · exact hall z hz d hd
          · right
            have hlin_shift : IsLinearSet
                {v : ℕ | ∃ m : ℕ, v = v₀.length + w₁.length + m * w₁.length} :=
              ⟨v₀.length + w₁.length, {w₁.length}, by simp, by
                ext v; simp only [Set.mem_vadd_set, SetLike.mem_coe,
                  AddSubmonoid.mem_closure_singleton, smul_eq_mul, vadd_eq_add, Set.mem_ofPred_eq]
                exact ⟨fun ⟨m, hv⟩ ↦ ⟨m * w₁.length, ⟨m, rfl⟩, by omega⟩,
                  fun ⟨_, ⟨m, rfl⟩, hv⟩ ↦ ⟨m, by omega⟩⟩⟩
            obtain ⟨V, hV⟩ := semilinear_to_ultimatelyPeriodicTuple
              (hlin_shift.isSemilinearSet.add (isSemilinearSet_ultimatelyPeriodicTuple V₁))
            have hv₀_rep : v₀ = List.replicate v₀.length 0 :=
              List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ Fin.ext (hv₀ d hd)⟩
            have hflat_rep : ∀ m : ℕ, (List.replicate (m + 1) w₁).flatten =
                List.replicate ((m + 1) * w₁.length) 0 := fun m ↦
              List.eq_replicate_iff.mpr ⟨by simp, fun d hd ↦ by
                obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
                rw [(List.mem_replicate.mp hl).2] at hdl; exact Fin.ext (hw₁ d hdl)⟩
            refine ⟨V, pieces, fun q hq ↦
              ⟨(hp_props q hq).1.trans (Nat.le_succ _), (hp_props q hq).2⟩, fun u ↦ ?_⟩
            rw [mem_plusChain_cons_iff]; constructor
            · rintro ⟨m, z, hz, rfl⟩
              obtain ⟨v₁', hv₁', q, hq, u', hu'q, rfl⟩ := (hp_decomp z).mp hz
              refine ⟨v₀.length + (m + 1) * w₁.length + v₁',
                by rw [hV]; exact ⟨v₀.length + w₁.length + m * w₁.length, ⟨m, rfl⟩,
                  v₁', hv₁', by simp only [Nat.succ_mul]; omega⟩,
                q, hq, u', hu'q, ?_⟩
              rw [hflat_rep]; conv_lhs => arg 1; arg 1; rw [hv₀_rep]
              rw [← List.append_assoc, ← List.replicate_add, ← List.replicate_add]
            · rintro ⟨v, hv, q, hq, u', hu'q, rfl⟩; rw [hV] at hv
              obtain ⟨_, ⟨m, rfl⟩, v₁', hv₁', rfl⟩ := hv
              refine ⟨m, List.replicate v₁' 0 ++ u',
                (hp_decomp _).mpr ⟨v₁', hv₁', q, hq, u', hu'q, rfl⟩, ?_⟩
              rw [hflat_rep]; conv_rhs => arg 1; arg 1; rw [hv₀_rep]
              rw [← List.append_assoc, ← List.replicate_add, ← List.replicate_add]
              congr 2; simp only [Nat.succ_mul]; omega
        · right
          obtain ⟨c₁, a, u₁, ha, hw₁_decomp⟩ :=
            exists_replicate_zero_append_nonzero_of_not_all_zero w₁ hw₁
          let w₁' := a :: u₁; let w₁_rot := w₁' ++ List.replicate c₁ 0
          let V : UltimatelyPeriodicTuple := ⟨0, 1, Nat.zero_lt_one, {v₀.length + c₁}, ∅⟩
          let pieces : List (List (Fin p) × List (List (Fin p) × List (Fin p))) :=
            [(w₁' ++ v₁, rest), ([], (w₁_rot, w₁' ++ v₁) :: rest)]
          have hv₀_rep : v₀ = List.replicate v₀.length 0 :=
            List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ Fin.ext (hv₀ d hd)⟩
          refine ⟨V, pieces, ?_, ?_⟩
          · intro q hq; simp only [pieces, List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl
            · refine ⟨Nat.le_succ _, fun u hu ↦ ?_⟩
              obtain ⟨tail, rfl⟩ := exists_nonzero_head_plusChain_of_head a (u₁ ++ v₁) rest hu
              exact ⟨a, tail, ha, rfl⟩
            · refine ⟨le_rfl, fun u hu ↦ ?_⟩
              obtain ⟨tail, rfl⟩ := exists_nonzero_head_plusChain_of_loop a
                (u₁ ++ List.replicate c₁ 0) (w₁' ++ v₁) rest hu
              exact ⟨a, tail, ha, rfl⟩
          · intro u; simp only [mem_plusChain_cons_iff, V, UltimatelyPeriodicTuple.mem_eval_iff,
              Finset.mem_singleton, Finset.notMem_empty, false_and, exists_false, or_false,
              pieces, List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
            constructor
            · rintro ⟨m, z, hz, rfl⟩
              have hflat := replicate_zero_append_flatten_succ (0 : Fin p) c₁ w₁' m
              rw [← hw₁_decomp] at hflat
              cases m with
              | zero =>
                refine ⟨(w₁' ++ v₁, rest), Or.inl rfl, w₁' ++ z,
                  append_mem_plusChain w₁' v₁ rest hz, ?_⟩
                rw [hflat]; conv_lhs => arg 1; arg 1; rw [hv₀_rep]
                rw [List.replicate_zero, List.flatten_nil, List.append_nil, ← List.append_assoc,
                  ← List.append_assoc, ← List.replicate_add]
              | succ k =>
                refine ⟨([], (w₁_rot, w₁' ++ v₁) :: rest), Or.inr rfl,
                  [] ++ (List.replicate (k + 1) w₁_rot).flatten ++ (w₁' ++ z),
                  (mem_plusChain_cons_iff [] w₁_rot (w₁' ++ v₁) rest _).mpr
                    ⟨k, w₁' ++ z, append_mem_plusChain w₁' v₁ rest hz, rfl⟩, ?_⟩
                rw [hflat]; conv_lhs => arg 1; arg 1; rw [hv₀_rep]
                dsimp only [w₁_rot]
                rw [List.nil_append, ← List.append_assoc, ← List.append_assoc, ← List.replicate_add]
                simp [List.append_assoc]
            · rintro ⟨q, rfl | rfl, u', hu', hu_eq⟩
              · subst hu_eq; obtain ⟨z, hz, rfl⟩ := (mem_plusChain_append_iff w₁' v₁ rest u').mp hu'
                have hflat := replicate_zero_append_flatten_succ (0 : Fin p) c₁ w₁' 0
                rw [← hw₁_decomp] at hflat; refine ⟨0, z, hz, ?_⟩
                rw [hflat]; conv_rhs => arg 1; arg 1; rw [hv₀_rep]
                rw [List.replicate_zero, List.flatten_nil, List.append_nil, ← List.append_assoc,
                  ← List.append_assoc, ← List.replicate_add]
              · subst hu_eq; rw [mem_plusChain_cons_iff] at hu'; obtain ⟨k, y, hy, rfl⟩ := hu'
                obtain ⟨z, hz, rfl⟩ := (mem_plusChain_append_iff w₁' v₁ rest y).mp hy
                have hflat := replicate_zero_append_flatten_succ (0 : Fin p) c₁ w₁' (k + 1)
                rw [← hw₁_decomp] at hflat; refine ⟨k + 1, z, hz, ?_⟩
                rw [hflat]; conv_rhs => arg 1; arg 1; rw [hv₀_rep]
                dsimp only [w₁_rot]
                simp only [List.nil_append, List.replicate_add, List.append_assoc]
    · right; obtain ⟨c₀, a, u₀, ha, hv₀_decomp⟩ :=
        exists_replicate_zero_append_nonzero_of_not_all_zero v₀ hv₀
      let v₀' := a :: u₀; let V : UltimatelyPeriodicTuple := ⟨0, 1, Nat.zero_lt_one, {c₀}, ∅⟩
      refine ⟨V, [(v₀', segs)], ?_, ?_⟩
      · intro q hq; rw [List.mem_singleton] at hq; subst hq; refine ⟨le_rfl, fun u hu ↦ ?_⟩
        obtain ⟨tail, rfl⟩ := exists_nonzero_head_plusChain_of_head a u₀ segs hu
        exact ⟨a, tail, ha, rfl⟩
      · intro u; simp only [V, UltimatelyPeriodicTuple.mem_eval_iff, Finset.mem_singleton,
          Finset.notMem_empty, false_and, exists_false, or_false, List.mem_singleton,
          exists_eq_left]
        exact ⟨fun hu ↦ by
            rw [hv₀_decomp] at hu
            exact (mem_plusChain_append_iff (List.replicate c₀ 0) v₀' segs u).mp hu,
          fun ⟨z, hz, hu_eq⟩ ↦ by
            subst hu_eq; rw [hv₀_decomp]
            exact append_mem_plusChain (List.replicate c₀ 0) v₀' segs hz⟩

private lemma nextPow_of_nonzero_head {p : ℕ} (hp : 2 ≤ p) {a : Fin p} (ha : a.val ≠ 0)
    (tail : List (Fin p)) (s : ℕ) :
    (∃ r : ℕ, s = p ^ r ∧ evalWordMSD p (a :: tail) < p ^ r ∧
      ∀ r' < r, p ^ r' ≤ evalWordMSD p (a :: tail)) ↔ s = p ^ (a :: tail).length := by
  have hp0 : 0 < p := by omega
  have hlo : p ^ tail.length ≤ evalWordMSD p (a :: tail) := by
    rw [evalWordMSD_cons]
    have hmul : 1 * p ^ tail.length ≤ a.val * p ^ tail.length :=
      Nat.mul_le_mul_right _ (Nat.pos_of_ne_zero ha)
    omega
  have hhi : evalWordMSD p (a :: tail) < p ^ (a :: tail).length := evalWordMSD_lt_pow hp (a :: tail)
  constructor
  · rintro ⟨r, rfl, hlt, hmin⟩
    have hr_le : r ≤ (a :: tail).length := by
      by_contra hgt; have := hmin (a :: tail).length (by omega); omega
    have hr_ge : (a :: tail).length ≤ r := by
      by_contra hlt'; have hpow : p ^ r ≤ p ^ tail.length := by
        simp only [List.length_cons] at hlt'; exact Nat.pow_le_pow_right hp0 (by omega)
      omega
    congr 1; omega
  · rintro rfl; exact ⟨(a :: tail).length, rfl, hhi, fun r' hr' ↦ by
      simp only [List.length_cons] at hr'; exact (Nat.pow_le_pow_right hp0 (by omega)).trans hlo⟩

private lemma isPrenexPosEx_prefixConcatFormula (p : ℕ) (v₀ : List (Fin p))
    (T : UltimatelyPeriodicTuple) {ψ : BuchiRelFormula 1} (hψ : IsPrenexPosEx ψ)
    {k : ℕ} (x : LinTerm k) : IsPrenexPosEx (prefixConcatFormula p v₀ T ψ x) := by
  rw [prefixConcatFormula_def, prefixConcatCore_def]
  exact .ex (.ex (.ex (isPrenexPosEx_prenexAnd (.of_qf (.eq _ _) (.eq _ _))
    (isPrenexPosEx_prenexAnd ((isPrenexPosEx_liftVarZero k hψ).weaken.weaken)
      (isPrenexPosEx_prenexAnd (isPrenexPosEx_nextPowFormula p _ _)
        (isPrenexPosEx_powerShiftUPFormula p T _ _))))))

private lemma realize_prefixConcatFormula {p : ℕ} (hp : 2 ≤ p) (v₀ : List (Fin p))
    (T : UltimatelyPeriodicTuple) (ψ : BuchiRelFormula 1) (N N' : Language (Fin p))
    (hψ : ∀ y : ℕ, y ∈ evalLangMSD p N' ↔ ψ.Realize p ![y])
    (hN_head : ∀ u ∈ N', ∃ (a : Fin p) (tail : List (Fin p)), a.val ≠ 0 ∧ u = a :: tail)
    (hN_decomp : ∀ w : List (Fin p), w ∈ N ↔
      ∃ t ∈ T.eval, ∃ u ∈ N', w = List.replicate t ⟨0, by omega⟩ ++ u)
    (x : ℕ) :
    (prefixConcatFormula p v₀ T ψ (.var 0)).Realize p ![x] ↔ x ∈ evalLangMSD p ({v₀} * N) := by
  have hp1 : 1 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have h0eq : (⟨0, by omega⟩ : Fin p) = 0 := rfl
  simp only [prefixConcatFormula_def, prefixConcatCore_def, BuchiRelFormula.realize_ex,
    realize_prenexAnd, BuchiRelFormula.realize_eq, realize_weakenFormula, realize_liftVarZero,
    realize_nextPowFormula hp, realize_powerShiftUPFormula hp, LinTerm.eval_weakenLast,
    LinTerm.eval_add, LinTerm.eval_nsmul, LinTerm.eval_var, Matrix.cons_val_zero,
    Fin.snoc_castSucc, Fin.snoc_last, mem_evalLangMSD_iff, Language.mem_mul, one_mul]
  constructor
  · rintro ⟨y, z, s, hx, hyψ, hs_next, ⟨r, t, ht, hsr, hzt⟩⟩
    obtain ⟨u, huN', rfl⟩ := (hψ y).mpr hyψ; obtain ⟨a, tail, ha, rfl⟩ := hN_head u huN'
    rw [(nextPow_of_nonzero_head hp ha tail s).mp hs_next, Nat.pow_right_inj hp1] at hsr; subst hsr
    rw [hzt, add_comm (evalWordMSD p (a :: tail)), add_comm (a :: tail).length t] at hx
    refine ⟨v₀ ++ (List.replicate t ⟨0, by omega⟩ ++ (a :: tail)),
      ⟨v₀, Set.mem_singleton v₀, List.replicate t ⟨0, by omega⟩ ++ (a :: tail),
        (hN_decomp _).mpr ⟨t, ht, a :: tail, huN', rfl⟩, rfl⟩, ?_⟩
    rw [evalWordMSD_append, h0eq, evalWordMSD_replicate_zero_append, List.length_append,
      List.length_replicate, hx]
  · rintro ⟨_, ⟨_, hv₀, w, hwN, rfl⟩, rfl⟩
    rw [Set.mem_singleton_iff.mp hv₀]
    obtain ⟨t, ht, u, huN', rfl⟩ := (hN_decomp w).mp hwN
    obtain ⟨a, tail, ha, rfl⟩ := hN_head u huN'
    refine ⟨evalWordMSD p (a :: tail), p ^ (t + (a :: tail).length), p ^ (a :: tail).length,
      ?_, (hψ _).mp ⟨a :: tail, huN', rfl⟩, (nextPow_of_nonzero_head hp ha tail _).mpr rfl,
      ⟨(a :: tail).length, t, ht, rfl, by rw [add_comm]⟩⟩
    rw [evalWordMSD_append, h0eq, evalWordMSD_replicate_zero_append, List.length_append,
      List.length_replicate, add_comm]

/-- Amended inductive step formula $\Psi_{k+1}(x)$ (lines 1026–1029 of `main.tex`, using
$p^{|w_0|} \cdot t$ in place of $p^{|w_0| + 1} \cdot t$):
$\exists y\,\exists z\colon \Phi_k(y) \wedge \Phi_{U, w^+}(z) \wedge x = y + z \wedge
\exists s\,\exists t\colon W_p(y, s) \wedge S_V(s, t) \wedge V_p(p^{|w_0|} \cdot t, z)$. -/
private def joinPlusFormula (p : ℕ) (w : List (Fin p)) (U V : UltimatelyPeriodicTuple)
    (ψ : BuchiRelFormula 1) {k : ℕ} (x : LinTerm k) : BuchiRelFormula k :=
  let c₀ := trailingZeros w; let x' := x.weakenLast.weakenLast.weakenLast.weakenLast
  let y : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last k))))
  let z : LinTerm (k + 4) := .var (Fin.castSucc (Fin.castSucc (Fin.last (k + 1))))
  let s : LinTerm (k + 4) := .var (Fin.castSucc (Fin.last (k + 2)))
  let t : LinTerm (k + 4) := .var (Fin.last (k + 3))
  let ψy : BuchiRelFormula (k + 4) :=
    weakenFormula (weakenFormula (weakenFormula (liftVarZero k ψ)))
  .ex (.ex (.ex (.ex (prenexAnd ψy (prenexAnd (wordPlusZerosUPFormula p U w z)
    (prenexAnd (.eq x' (y + z)) (prenexAnd (nextPowFormula p y s)
      (prenexAnd (powerShiftUPFormula p V s t) (.vpRel ((p ^ c₀) • t) z)))))))))

private lemma isPrenexPosEx_joinPlusFormula (p : ℕ) (w : List (Fin p))
    (U V : UltimatelyPeriodicTuple) {ψ : BuchiRelFormula 1} (hψ : IsPrenexPosEx ψ)
    {k : ℕ} (x : LinTerm k) : IsPrenexPosEx (joinPlusFormula p w U V ψ x) :=
  .ex (.ex (.ex (.ex (isPrenexPosEx_prenexAnd
    ((isPrenexPosEx_liftVarZero k hψ).weaken.weaken.weaken)
    (isPrenexPosEx_prenexAnd (isPrenexPosEx_wordPlusZerosUPFormula p U w _)
      (isPrenexPosEx_prenexAnd (.of_qf (.eq _ _) (.eq _ _))
        (isPrenexPosEx_prenexAnd (isPrenexPosEx_nextPowFormula p _ _)
          (isPrenexPosEx_prenexAnd (isPrenexPosEx_powerShiftUPFormula p V _ _)
            (.of_qf (.vpRel _ _) (.vpRel _ _))))))))))

private lemma realize_joinPlusFormula {p : ℕ} (hp : 2 ≤ p) {w : List (Fin p)}
    (hw : ¬ ∀ d ∈ w, d.val = 0) (U V : UltimatelyPeriodicTuple) (ψ : BuchiRelFormula 1)
    (M M' : Language (Fin p))
    (hψ : ∀ y : ℕ, y ∈ evalLangMSD p M' ↔ ψ.Realize p ![y])
    (hM'_head : ∀ u ∈ M', ∃ (a : Fin p) (tail : List (Fin p)), a.val ≠ 0 ∧ u = a :: tail)
    (hU : ∀ n : ℕ, n ∈ U.eval ↔ ∃ u ∈ M, u.length = n)
    (hM_decomp : ∀ u : List (Fin p), u ∈ M ↔
      ∃ v ∈ V.eval, ∃ u' ∈ M', u = List.replicate v ⟨0, by omega⟩ ++ u')
    (x : ℕ) :
    (joinPlusFormula p w U V ψ (.var 0)).Realize p ![x] ↔
      x ∈ evalLangMSD p (({w} : Language (Fin p))∗ * {w} * M) := by
  have hp0 : 0 < p := by omega
  have hp1 : 1 < p := by omega
  have : NeZero p := ⟨by omega⟩
  have h0eq : (⟨0, by omega⟩ : Fin p) = 0 := rfl
  simp only [joinPlusFormula, BuchiRelFormula.realize_ex, realize_prenexAnd,
    realize_weakenFormula, realize_liftVarZero, realize_wordPlusZerosUPFormula hp,
    BuchiRelFormula.realize_eq, realize_nextPowFormula hp, realize_powerShiftUPFormula hp,
    BuchiRelFormula.realize_vpRel, LinTerm.eval_weakenLast, LinTerm.eval_add,
    LinTerm.eval_nsmul, LinTerm.eval_var, Matrix.cons_val_zero, Fin.snoc_castSucc,
    Fin.snoc_last, mem_evalLangMSD_iff, Language.mem_mul, mem_kstar_singleton_iff]
  constructor
  · rintro ⟨y, z, s, t, hyψ, ⟨m, u, hm, huU, rfl⟩, rfl, hs_next, ⟨r, v, hvV, hsr, htv⟩, ⟨_, hvp⟩⟩
    obtain ⟨u', hu'M', rfl⟩ := (hψ y).mpr hyψ; obtain ⟨a, tail, ha, rfl⟩ := hM'_head u' hu'M'
    rw [(nextPow_of_nonzero_head hp ha tail s).mp hs_next, Nat.pow_right_inj hp1] at hsr; subst hsr
    have hvp_z : Nat.powVal p (evalWordMSD p ((List.replicate m w).flatten ++
        List.replicate u ⟨0, by omega⟩)) = p ^ (trailingZeros w + u) := by
      rw [evalWordMSD_append, List.length_replicate, h0eq, evalWordMSD_replicate_zero, add_zero,
        mul_comm, powVal_pow_mul hp, powVal_evalWordMSD_replicate_flatten hp hw hm,
        ← pow_add, add_comm]
    rw [htv, hvp_z, ← pow_add, Nat.pow_right_inj hp1] at hvp
    have hu_eq : u = v + (a :: tail).length := by omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    let m_word := List.replicate v ⟨0, by omega⟩ ++ (a :: tail)
    refine ⟨(List.replicate k w).flatten ++ w ++ m_word, ⟨(List.replicate k w).flatten ++ w,
        ⟨(List.replicate k w).flatten, ⟨k, rfl⟩, w, Set.mem_singleton w, rfl⟩,
        m_word, (hM_decomp m_word).mpr ⟨v, hvV, a :: tail, hu'M', rfl⟩, rfl⟩, ?_⟩
    dsimp only [m_word]
    conv_rhs =>
      rw [evalWordMSD_append, List.length_replicate, h0eq, evalWordMSD_replicate_zero, add_zero]
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
      evalWordMSD_append, List.length_append, List.length_replicate, h0eq,
      evalWordMSD_replicate_zero_append, ← hu_eq, add_comm]
  · rintro ⟨_, ⟨_, ⟨_, ⟨i, rfl⟩, w₂, hw₂, hw1⟩, m_word, hm_word, hw12⟩, hx_eq⟩
    rw [Set.mem_singleton_iff.mp hw₂] at hw1; subst hw1; subst hw12; subst hx_eq
    obtain ⟨v, hvV, u', hu'M', rfl⟩ := (hM_decomp m_word).mp hm_word
    obtain ⟨a, tail, ha, rfl⟩ := hM'_head u' hu'M'; let m := i + 1; let u := v + (a :: tail).length
    have huU : u ∈ U.eval :=
      (hU u).mpr ⟨List.replicate v ⟨0, by omega⟩ ++ (a :: tail), hm_word, by simp [u]⟩
    refine ⟨evalWordMSD p (a :: tail),
      evalWordMSD p ((List.replicate m w).flatten ++ List.replicate u ⟨0, by omega⟩),
      p ^ (a :: tail).length, p ^ u, (hψ _).mp ⟨a :: tail, hu'M', rfl⟩,
      ⟨m, u, Nat.le_add_left 1 i, huU, rfl⟩, ?_, (nextPow_of_nonzero_head hp ha tail _).mpr rfl,
      ⟨(a :: tail).length, v, hvV, rfl, by simp [u, add_comm]⟩, ⟨?_, ?_⟩⟩
    · conv_rhs =>
        rw [evalWordMSD_append, List.length_replicate, h0eq, evalWordMSD_replicate_zero, add_zero]
      rw [List.replicate_succ', List.flatten_append, List.flatten_singleton,
        evalWordMSD_append, List.length_append, List.length_replicate, h0eq,
        evalWordMSD_replicate_zero_append]
      simp [u, add_comm]
    · rw [evalWordMSD_append, List.length_replicate, h0eq, evalWordMSD_replicate_zero, add_zero]
      exact Nat.mul_pos (evalWordMSD_replicate_flatten_pos hp hw (Nat.le_add_left 1 i))
        (Nat.pow_pos hp0)
    · rw [evalWordMSD_append, List.length_replicate, h0eq, evalWordMSD_replicate_zero, add_zero]
      conv_rhs =>
        rw [mul_comm, powVal_pow_mul hp,
          powVal_evalWordMSD_replicate_flatten hp hw (Nat.le_add_left 1 i)]
      rw [pow_add, mul_comm]

private theorem prenexPosEx_evalPlusChain {p : ℕ} (hp : 2 ≤ p) :
    ∀ (segs : List (List (Fin p) × List (Fin p))) (v₀ : List (Fin p)),
      ∃ φ : BuchiRelFormula 1, IsPrenexPosEx φ ∧
        ∀ x : ℕ, x ∈ evalLangMSD p (plusChain v₀ segs) ↔ φ.Realize p ![x] := by
  have : NeZero p := ⟨by omega⟩
  have h0eq : (⟨0, by omega⟩ : Fin p) = 0 := rfl
  suffices hstrong : ∀ (n : ℕ) (segs : List (List (Fin p) × List (Fin p))) (v₀ : List (Fin p)),
      segs.length ≤ n → ∃ φ : BuchiRelFormula 1, IsPrenexPosEx φ ∧
        ∀ x : ℕ, x ∈ evalLangMSD p (plusChain v₀ segs) ↔ φ.Realize p ![x] from
    fun segs v₀ ↦ hstrong segs.length segs v₀ le_rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro segs v₀ hlen; cases segs with
    | nil =>
      exact ⟨.eq (.var 0) (.ofConst (evalWordMSD p v₀)), .of_qf (.eq _ _) (.eq _ _),
        fun x ↦ by simp [mem_plusChain_nil_iff, eq_comm]⟩
    | cons seg rest =>
      rcases seg with ⟨w₁, v₁⟩; simp only [List.length_cons] at hlen
      obtain ⟨φ_M, hφ_M_ex, hφ_M_real⟩ := ih rest.length (by omega) rest v₁ le_rfl
      have hN_ex : ∃ ψ_N : BuchiRelFormula 1, IsPrenexPosEx ψ_N ∧
          ∀ x : ℕ, x ∈ evalLangMSD p (plusChain [] ((w₁, v₁) :: rest)) ↔ ψ_N.Realize p ![x] := by
        by_cases hw₁ : ∀ d ∈ w₁, d.val = 0
        · refine ⟨φ_M, hφ_M_ex, fun x ↦ ?_⟩; rw [← hφ_M_real x]
          simp only [mem_evalLangMSD_iff, mem_plusChain_cons_iff, List.nil_append]
          have hflat0 : ∀ m : ℕ, ∀ d ∈ (List.replicate (m + 1) w₁).flatten, d.val = 0 :=
            fun m d hd ↦ by
              obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
              rw [(List.mem_replicate.mp hl).2] at hdl; exact hw₁ d hdl
          exact ⟨fun ⟨_, ⟨m, z, hz, rfl⟩, hx_eq⟩ ↦ ⟨z, hz, by
              rw [← hx_eq, evalWordMSD_append, evalWordMSD_all_zero _ (hflat0 m),
                zero_mul, zero_add]⟩,
            fun ⟨z, hz, hx_eq⟩ ↦ ⟨(List.replicate 1 w₁).flatten ++ z, ⟨0, z, hz, rfl⟩, by
              rw [evalWordMSD_append, evalWordMSD_all_zero _ (hflat0 0), zero_mul, zero_add,
                hx_eq]⟩⟩
        · obtain ⟨U, hU⟩ := exists_ultimatelyPeriodicTuple_lengths_plusChain v₁ rest
          rcases factor_plusChain rest v₁ with hall | ⟨V, pieces, hp_props, hp_decomp⟩
          · have hplus_eq : plusChain [] ((w₁, v₁) :: rest) =
                Mul.mul (({w₁} : Language (Fin p))∗ * ({w₁} : Language (Fin p)))
                  (Set.ofPred fun z : List (Fin p) ↦ ∃ u ∈ U.eval,
                    z = List.replicate u ⟨0, by omega⟩) := by
              ext u; rw [mem_plusChain_cons_iff]
              simp only [List.nil_append]
              constructor
              · rintro ⟨m, z, hz, rfl⟩; exact ⟨(List.replicate m w₁).flatten ++ w₁,
                  Language.mem_mul.mpr ⟨(List.replicate m w₁).flatten,
                    (mem_kstar_singleton_iff w₁ _).mpr ⟨m, rfl⟩, w₁, Set.mem_singleton w₁, rfl⟩,
                  z, ⟨z.length, by rw [hU]; exact ⟨z, hz, rfl⟩,
                    List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ Fin.ext (hall z hz d hd)⟩⟩,
                  by rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]⟩
              · rintro ⟨_, hp₁, z, ⟨u, huU, rfl⟩, rfl⟩
                obtain ⟨_, hq₁, _, hq₂, rfl⟩ := Language.mem_mul.mp hp₁
                obtain ⟨m, rfl⟩ := (mem_kstar_singleton_iff w₁ _).mp hq₁
                rw [Set.mem_singleton_iff.mp hq₂]
                rw [hU] at huU; obtain ⟨z₀, hz₀, rfl⟩ := huU
                have hz₀_rep : z₀ = List.replicate z₀.length 0 :=
                  List.eq_replicate_iff.mpr ⟨rfl, fun d hd ↦ Fin.ext (hall z₀ hz₀ d hd)⟩
                refine ⟨m, z₀, hz₀, ?_⟩
                rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, h0eq,
                  ← hz₀_rep]
            rw [hplus_eq]; refine ⟨wordPlusZerosUPFormula p U w₁ (.var 0),
              isPrenexPosEx_wordPlusZerosUPFormula p U w₁ (.var 0), fun x ↦ ?_⟩
            rw [mem_evalLangMSD_iff, realize_wordPlusZerosUPFormula hp U w₁ (.var 0) ![x]]
            simp only [LinTerm.eval_var, Matrix.cons_val_zero]; constructor
            · rintro ⟨_, ⟨p₁, hp₁, z, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
              obtain ⟨_, hq₁, _, hq₂, rfl⟩ := Language.mem_mul.mp hp₁
              obtain ⟨i, rfl⟩ := (mem_kstar_singleton_iff w₁ _).mp hq₁
              rw [Set.mem_singleton_iff.mp hq₂]
              exact ⟨i + 1, u, Nat.le_add_left 1 i, hu,
                by rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]⟩
            · rintro ⟨m, u, hm, hu, rfl⟩
              obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
              exact ⟨(List.replicate k w₁).flatten ++ w₁ ++ List.replicate u ⟨0, by omega⟩,
                ⟨(List.replicate k w₁).flatten ++ w₁,
                  Language.mem_mul.mpr ⟨(List.replicate k w₁).flatten,
                    (mem_kstar_singleton_iff w₁ _).mpr ⟨k, rfl⟩, w₁, Set.mem_singleton w₁, rfl⟩,
                  List.replicate u ⟨0, by omega⟩, ⟨u, hu, rfl⟩, rfl⟩,
                by simp [List.replicate_succ']⟩
          · let M' : Language (Fin p) := ⋃ q ∈ pieces, plusChain q.1 q.2
            choose f_piece hf_ex hf_real using fun q (hq : q ∈ pieces) ↦
              ih q.2.length (by have := (hp_props q hq).1; omega) q.2 q.1 le_rfl
            let ψ_M' := prenexDisjList (pieces.attach.map fun q ↦ f_piece q.1 q.2)
            have hψ_M'_ex : IsPrenexPosEx ψ_M' :=
              isPrenexPosEx_prenexDisjList fun _ hφ ↦ by
                obtain ⟨q, _, rfl⟩ := List.mem_map.mp hφ; exact hf_ex q.1 q.2
            have hψ_M'_real : ∀ y : ℕ, y ∈ evalLangMSD p M' ↔ ψ_M'.Realize p ![y] := by
              intro y; rw [mem_evalLangMSD_iff, realize_prenexDisjList]
              simp only [List.mem_map, List.mem_attach, true_and, Subtype.exists]; constructor
              · rintro ⟨u, huM', rfl⟩; obtain ⟨q, hq, huq⟩ := Set.mem_iUnion₂.mp huM'
                exact ⟨f_piece q hq, ⟨q, hq, rfl⟩, (hf_real q hq _).mp ⟨u, huq, rfl⟩⟩
              · rintro ⟨_, ⟨q, hq, rfl⟩, hy⟩; obtain ⟨u, huq, rfl⟩ := (hf_real q hq y).mpr hy
                exact ⟨u, Set.mem_iUnion₂.mpr ⟨q, hq, huq⟩, rfl⟩
            have hN_eq : plusChain [] ((w₁, v₁) :: rest) =
                ({w₁} : Language (Fin p))∗ * {w₁} * plusChain v₁ rest := by
              ext u; rw [mem_plusChain_cons_iff]
              simp only [List.nil_append, Language.mem_mul, mem_kstar_singleton_iff]
              exact ⟨fun ⟨m, z, hz, hu_eq⟩ ↦ ⟨(List.replicate m w₁).flatten ++ w₁,
                  ⟨(List.replicate m w₁).flatten, ⟨m, rfl⟩, w₁, Set.mem_singleton w₁, rfl⟩, z, hz,
                  by rw [hu_eq, List.replicate_succ', List.flatten_append,
                    List.flatten_singleton, List.append_assoc]⟩,
                fun ⟨_, ⟨_, ⟨m, rfl⟩, w₂, hw₂, h1⟩, z, hz, h2⟩ ↦ ⟨m, z, hz,
                  by rw [Set.mem_singleton_iff.mp hw₂] at h1; rw [← h2, ← h1,
                    List.replicate_succ', List.flatten_append, List.flatten_singleton,
                    List.append_assoc]⟩⟩
            rw [hN_eq]; refine ⟨joinPlusFormula p w₁ U V ψ_M' (.var 0),
              isPrenexPosEx_joinPlusFormula p w₁ U V hψ_M'_ex (.var 0), fun x ↦ ?_⟩
            exact (realize_joinPlusFormula hp hw₁ U V ψ_M' (plusChain v₁ rest) M' hψ_M'_real
              (fun u hu ↦ by
                obtain ⟨q, hq, huq⟩ := Set.mem_iUnion₂.mp hu; exact (hp_props q hq).2 u huq)
              (fun k ↦ by rw [hU]; rfl)
              (fun u ↦ by
                simp only [M']; exact ⟨fun hu ↦ by
                  obtain ⟨v, hvV, q, hq, u', hu'q, hu_eq⟩ := (hp_decomp u).mp hu
                  exact ⟨v, hvV, u', Set.mem_iUnion₂.mpr ⟨q, hq, hu'q⟩, hu_eq⟩,
                  fun ⟨v, hvV, u', hu'M', hu_eq⟩ ↦ by
                    obtain ⟨q, hq, hu'q⟩ := Set.mem_iUnion₂.mp hu'M'
                    exact (hp_decomp _).mpr ⟨v, hvV, q, hq, u', hu'q, hu_eq⟩⟩) x).symm
      obtain ⟨ψ_N, hψ_N_ex, hψ_N_real⟩ := hN_ex
      have hv₀N : plusChain v₀ ((w₁, v₁) :: rest) = {v₀} * plusChain [] ((w₁, v₁) :: rest) := by
        ext u; simp only [mem_plusChain_cons_iff, Language.mem_mul, List.nil_append]
        exact ⟨fun ⟨m, z, hz, hu_eq⟩ ↦ ⟨v₀, Set.mem_singleton v₀,
            (List.replicate (m + 1) w₁).flatten ++ z,
            ⟨m, z, hz, rfl⟩, by rw [hu_eq, List.append_assoc]⟩,
          fun ⟨_, ha, _, ⟨m, z, hz, rfl⟩, h2⟩ ↦ ⟨m, z, hz,
            by rw [Set.mem_singleton_iff.mp ha] at h2; rw [← h2, List.append_assoc]⟩⟩
      rw [hv₀N]; rcases factor_plusChain ((w₁, v₁) :: rest) [] with
        hallN | ⟨T, piecesN, hpN_props, hpN_decomp⟩
      · obtain ⟨U_N, hU_N⟩ := exists_ultimatelyPeriodicTuple_lengths_plusChain [] ((w₁, v₁) :: rest)
        by_cases hv₀0 : evalWordMSD p v₀ = 0
        · refine ⟨.eq (.var 0) 0, .of_qf (.eq _ _) (.eq _ _), fun x ↦ ?_⟩
          simp only [BuchiRelFormula.realize_eq, LinTerm.eval_var, Matrix.cons_val_zero,
            LinTerm.eval_zero, mem_evalLangMSD_iff, Language.mem_mul]; constructor
          · rintro ⟨_, ⟨_, ha, z, hz, rfl⟩, hx_eq⟩
            rw [Set.mem_singleton_iff.mp ha] at hx_eq
            rw [← hx_eq, evalWordMSD_append_all_zero v₀ z (hallN z hz), hv₀0, zero_mul]
          · rintro rfl; obtain ⟨z, hz⟩ := plusChain_nonempty [] ((w₁, v₁) :: rest)
            exact ⟨v₀ ++ z, ⟨v₀, Set.mem_singleton v₀, z, hz, rfl⟩,
              by rw [evalWordMSD_append_all_zero v₀ z (hallN z hz), hv₀0, zero_mul]⟩
        · let φ_shift : BuchiRelFormula 1 :=
            .ex (prenexAnd (powerShiftUPFormula p U_N (.ofConst 1) (.var 1))
              (.eq (.var 0) ((evalWordMSD p v₀) • (.var 1))))
          refine ⟨φ_shift, .ex (isPrenexPosEx_prenexAnd (isPrenexPosEx_powerShiftUPFormula _ _ _ _)
            (.of_qf (.eq _ _) (.eq _ _))), fun x ↦ ?_⟩
          simp only [φ_shift, BuchiRelFormula.realize_ex, realize_prenexAnd,
            realize_powerShiftUPFormula hp, BuchiRelFormula.realize_eq, LinTerm.eval_ofConst,
            LinTerm.eval_var, LinTerm.eval_nsmul, mem_evalLangMSD_iff, Language.mem_mul]
          constructor
          · rintro ⟨_, ⟨_, ha, z, hz, rfl⟩, hx_eq⟩
            rw [Set.mem_singleton_iff.mp ha] at hx_eq
            exact ⟨p ^ z.length, ⟨0, z.length, by rw [hU_N]; exact ⟨z, hz, rfl⟩, rfl,
              by simp⟩, by rw [← hx_eq]; exact evalWordMSD_append_all_zero v₀ z (hallN z hz)⟩
          · rintro ⟨s, ⟨r, u, huU, h1r, hs⟩, hx⟩; subst hs
            have hr0 := eq_zero_of_one_eq_pow hp h1r; subst hr0
            rw [zero_add] at hx; rw [hU_N] at huU; obtain ⟨z, hz, rfl⟩ := huU
            exact ⟨v₀ ++ z, ⟨v₀, Set.mem_singleton v₀, z, hz, rfl⟩,
              (evalWordMSD_append_all_zero v₀ z (hallN z hz)).trans hx.symm⟩
      · let N' : Language (Fin p) := ⋃ q ∈ piecesN, plusChain q.1 q.2
        obtain ⟨w₀, hw₀⟩ := plusChain_nonempty [] ((w₁, v₁) :: rest)
        obtain ⟨t₀, ht₀, _, _, _, _, _⟩ := (hpN_decomp w₀).mp hw₀
        have hψ_N' : ∀ y : ℕ, y ∈ evalLangMSD p N' ↔ ψ_N.Realize p ![y] := by
          intro y; rw [← hψ_N_real y]; simp only [mem_evalLangMSD_iff]
          exact ⟨fun ⟨u, huN', hy_eq⟩ ↦ by
              obtain ⟨q, hq, huq⟩ := Set.mem_iUnion₂.mp huN'
              exact ⟨List.replicate t₀ 0 ++ u, (hpN_decomp _).mpr ⟨t₀, ht₀, q, hq, u, huq, rfl⟩,
                by rw [evalWordMSD_replicate_zero_append, hy_eq]⟩,
            fun ⟨w, hwN, hy_eq⟩ ↦ by
              obtain ⟨t, _, q, hq, u, huq, rfl⟩ := (hpN_decomp w).mp hwN
              exact ⟨u, Set.mem_iUnion₂.mpr ⟨q, hq, huq⟩,
                by rw [← hy_eq, evalWordMSD_replicate_zero_append]⟩⟩
        have hN_decomp' : ∀ w : List (Fin p), w ∈ plusChain [] ((w₁, v₁) :: rest) ↔
            ∃ t ∈ T.eval, ∃ u ∈ N', w = List.replicate t ⟨0, by omega⟩ ++ u := fun w ↦ by
          rw [hpN_decomp w]; constructor
          · rintro ⟨t, ht, q, hq, u, huq, rfl⟩
            exact ⟨t, ht, u, Set.mem_iUnion₂.mpr ⟨q, hq, huq⟩, rfl⟩
          · rintro ⟨t, ht, u, huN', rfl⟩
            obtain ⟨q, hq, huq⟩ := Set.mem_iUnion₂.mp huN'
            exact ⟨t, ht, q, hq, u, huq, rfl⟩
        exact ⟨prefixConcatFormula p v₀ T ψ_N (.var 0),
          isPrenexPosEx_prefixConcatFormula p v₀ T hψ_N_ex (.var 0),
          fun x ↦ (realize_prefixConcatFormula hp v₀ T ψ_N (plusChain [] ((w₁, v₁) :: rest)) N'
            hψ_N' (fun u hu ↦ by
              obtain ⟨q, hq, huq⟩ := Set.mem_iUnion₂.mp hu; exact (hpN_props q hq).2 u huq)
            hN_decomp' x).symm⟩

/-- For any `v₀ : List (Fin p)`, `segs : List (List (Fin p) × List (Fin p))`, and `2 ≤ p`,
$\llbracket \text{plusChain } v_0\, \text{segs} \rrbracket_p$ is definable in
$\Sigma_1\text{-}\mathbf{BA}_p$. -/
theorem definableSigma1_evalPlusChain {p : ℕ} (hp : 2 ≤ p)
    (segs : List (List (Fin p) × List (Fin p))) (v₀ : List (Fin p)) :
    evalLangMSD p (plusChain v₀ segs) ∈ definableSigmaBA p 1 := by
  obtain ⟨φ, hφ_ex, hφ_real⟩ := prenexPosEx_evalPlusChain hp segs v₀
  exact ⟨φ, hφ_ex.isSigmaOne, hφ_real⟩

private lemma prenexPosEx_evalStarChain {p : ℕ} (hp : 2 ≤ p) (v₀ : List (Fin p))
    (segs : List (List (Fin p) × List (Fin p))) :
    ∃ ψ : BuchiRelFormula 1, IsPrenexPosEx ψ ∧
      ∀ x : ℕ, x ∈ evalLangMSD p (Language.starChain v₀ segs) ↔ ψ.Realize p ![x] := by
  let S := starChainToPlusChains v₀ segs
  choose f hf_ex hf_real using fun q : List (Fin p) × List (List (Fin p) × List (Fin p)) ↦
    prenexPosEx_evalPlusChain hp q.2 q.1
  let ψ := prenexDisjList (S.toList.map fun q ↦ f q)
  refine ⟨ψ, isPrenexPosEx_prenexDisjList fun _ hφ ↦ by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hφ; exact hf_ex q, fun x ↦ ?_⟩
  simp only [mem_evalLangMSD_iff, mem_starChain_iff_exists_plusChain]; constructor
  · rintro ⟨u, ⟨q, hq, huq⟩, rfl⟩; exact (realize_prenexDisjList p _ ![evalWordMSD p u]).mpr
      ⟨f q, List.mem_map.mpr ⟨q, Finset.mem_toList.mpr hq, rfl⟩, (hf_real q _).mp ⟨u, huq, rfl⟩⟩
  · intro hx; obtain ⟨_, hmem, hx'⟩ := (realize_prenexDisjList p _ ![x]).mp hx
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hmem; obtain ⟨u, huq, rfl⟩ := (hf_real q x).mpr hx'
    exact ⟨u, ⟨q, Finset.mem_toList.mp hq, huq⟩, rfl⟩

/-- **Proposition 2** (`prop:poly-growth-re-ba`, lines 1001–1004 of `main.tex`): for any star-chain
$v_0 w_1^* v_1 \cdots w_k^* v_k$ over $\Sigma_p$ ($2 \le p$),
$\llbracket v_0 w_1^* v_1 \cdots w_k^* v_k \rrbracket_p$ is definable in
$\Sigma_1\text{-}\mathbf{BA}_p$. -/
theorem definableSigma1_evalStarChain {p : ℕ} (hp : 2 ≤ p) (v₀ : List (Fin p))
    (segs : List (List (Fin p) × List (Fin p))) :
    evalLangMSD p (Language.starChain v₀ segs) ∈ definableSigmaBA p 1 := by
  obtain ⟨ψ, hψ_ex, hψ_real⟩ := prenexPosEx_evalStarChain hp v₀ segs
  exact ⟨ψ, hψ_ex.isSigmaOne, hψ_real⟩

/-- **Theorem 3** (`thm:preg-ba`, lines 904–907 of `main.tex`): for every $p \ge 2$, every regular
language of polynomial growth over $\Sigma_p$ has its base-`p` numerical encoding definable in
existential Büchi arithmetic: $\mathbf{PREG}_p \subseteq \Sigma_1\text{-}\mathbf{BA}_p$. -/
theorem preg_subset_sigmaOneBA {p : ℕ} (hp : 2 ≤ p) :
    pregSet p ⊆ definableSigmaBA p 1 := by
  intro M hM; obtain ⟨L, hreg, hpoly, rfl⟩ := (mem_pregSet_iff p M).mp hM
  obtain ⟨R, hR⟩ := (Language.IsRegular.hasPolyGrowth_iff_exists_finset_starChain hreg).mp hpoly
  have hmem_L : ∀ u : List (Fin p), u ∈ L ↔ ∃ q ∈ R, u ∈ Language.starChain q.1 q.2 := by
    rw [hR]; intro u
    change u ∈ (⋃ q ∈ R, (Language.starChain q.1 q.2 : Set (List (Fin p)))) ↔ _
    exact ⟨fun hu ↦ by obtain ⟨q, hq, huq⟩ := Set.mem_iUnion₂.mp hu; exact ⟨q, hq, huq⟩,
      fun ⟨q, hq, huq⟩ ↦ Set.mem_iUnion₂.mpr ⟨q, hq, huq⟩⟩
  choose f hf_ex hf_real using fun q : List (Fin p) × List (List (Fin p) × List (Fin p)) ↦
    prenexPosEx_evalStarChain hp q.1 q.2
  let ψ := prenexDisjList (R.toList.map fun q ↦ f q)
  refine ⟨ψ, (isPrenexPosEx_prenexDisjList fun _ hφ ↦ by
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp hφ; exact hf_ex q).isSigmaOne, fun x ↦ ?_⟩
  simp only [ψ, mem_evalLangMSD_iff, hmem_L, realize_prenexDisjList, List.mem_map,
    Finset.mem_toList]
  constructor
  · rintro ⟨u, ⟨q, hqR, huq⟩, rfl⟩
    exact ⟨f q, ⟨q, hqR, rfl⟩, (hf_real q _).mp ⟨u, huq, rfl⟩⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩; obtain ⟨u, huq, rfl⟩ := (hf_real q x).mpr hx
    exact ⟨u, ⟨q, hq, huq⟩, rfl⟩

private noncomputable def toPresburgerTerm {k : ℕ} (t : LinTerm (k + 1)) :
    FirstOrder.Language.presburger.Term (Fin 1 ⊕ Fin k) :=
  (t.const : FirstOrder.Language.presburger.Term (Fin 1 ⊕ Fin k)) +
    FirstOrder.Language.presburger.sum Finset.univ fun i : Fin (k + 1) ↦
      t.coeff i • FirstOrder.Language.Term.var (Fin.cases (Sum.inl 0) Sum.inr i)

private lemma realize_toPresburgerTerm {k : ℕ} (t : LinTerm (k + 1)) (x : ℕ) (xs : Fin k → ℕ) :
    (toPresburgerTerm t).realize (Sum.elim ![x] xs) = t.eval (Fin.cons x xs) := by
  simp [toPresburgerTerm, LinTerm.eval_def, FirstOrder.Language.presburger.realize_add,
    FirstOrder.Language.presburger.realize_natCast, FirstOrder.Language.presburger.realize_sum,
    FirstOrder.Language.presburger.realize_nsmul, Fin.sum_univ_succ]

private noncomputable def toPresburgerFormula :
    ∀ {k : ℕ}, BuchiRelFormula (k + 1) →
      FirstOrder.Language.presburger.BoundedFormula (Fin 1) k
  | _, .falsum => ⊥
  | _, .verum => ⊤
  | _, .eq t₁ t₂ => (toPresburgerTerm t₁).bdEqual (toPresburgerTerm t₂)
  | _, .vpRel _ _ => ⊥
  | _, .not φ => (toPresburgerFormula φ).not
  | _, .and φ ψ => toPresburgerFormula φ ⊓ toPresburgerFormula ψ
  | _, .or φ ψ => toPresburgerFormula φ ⊔ toPresburgerFormula ψ
  | _, .imp φ ψ => (toPresburgerFormula φ).imp (toPresburgerFormula ψ)
  | _, .ex φ => (toPresburgerFormula φ).ex
  | _, .all φ => (toPresburgerFormula φ).all

private lemma fin_cons_snoc {k : ℕ} (x z : ℕ) (xs : Fin k → ℕ) :
    Fin.cons x (Fin.snoc (α := fun _ ↦ ℕ) xs z) =
      Fin.snoc (α := fun _ ↦ ℕ) (Fin.cons x xs) z := by
  ext i; refine Fin.cases ?_ (fun j ↦ Fin.lastCases ?_ (fun l ↦ ?_) j) i
  · simp
  · simp
  · rw [Fin.cons_succ, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ]

private lemma realize_toPresburgerFormula_aux {n : ℕ} {φ : BuchiRelFormula n}
    (hpres : φ.IsPresburger) :
    ∀ {k : ℕ} (hk : k + 1 = n) (x : ℕ) (xs : Fin k → ℕ),
      (toPresburgerFormula (hk ▸ φ)).Realize ![x] xs ↔ (hk ▸ φ).Realize 2 (Fin.cons x xs) := by
  induction hpres with
  | falsum | verum => intro k hk _ _; subst hk; simp [toPresburgerFormula]
  | eq t₁ t₂ =>
    intro k hk x xs; subst hk
    simp [toPresburgerFormula, FirstOrder.Language.BoundedFormula.realize_bdEqual,
      realize_toPresburgerTerm]
  | not _ ih => intro k hk x xs; subst hk; simp [toPresburgerFormula, ih rfl]
  | and _ _ ih₁ ih₂ => intro k hk x xs; subst hk; simp [toPresburgerFormula, ih₁ rfl, ih₂ rfl]
  | or _ _ ih₁ ih₂ => intro k hk x xs; subst hk; simp [toPresburgerFormula, ih₁ rfl, ih₂ rfl]
  | imp _ _ ih₁ ih₂ => intro k hk x xs; subst hk; simp [toPresburgerFormula, ih₁ rfl, ih₂ rfl]
  | ex _ ih =>
    intro k hk x xs; subst hk; dsimp only
    simp only [toPresburgerFormula, FirstOrder.Language.BoundedFormula.realize_ex,
      BuchiRelFormula.realize_ex]
    exact exists_congr fun z ↦ by
      rw [ih (k := k + 1) rfl x (Fin.snoc (α := fun _ ↦ ℕ) xs z), fin_cons_snoc]
  | all _ ih =>
    intro k hk x xs; subst hk; dsimp only
    simp only [toPresburgerFormula, FirstOrder.Language.BoundedFormula.realize_all,
      BuchiRelFormula.realize_all]
    exact forall_congr' fun z ↦ by
      rw [ih (k := k + 1) rfl x (Fin.snoc (α := fun _ ↦ ℕ) xs z), fin_cons_snoc]

/-- Section 5 remark (lines 1058–1062 of `main.tex`): for every $p \ge 2$, $\mathbf{PREG}_p$ is not
contained in Presburger arithmetic $\mathbf{PA}$, as witnessed by the sparse regular language
$1 0^*$ encoding $\{p^n : n \in \mathbb{N}\}$. -/
theorem preg_not_subset_PA {p : ℕ} (hp : 2 ≤ p) :
    ¬ (pregSet p ⊆ definablePA) := by
  have hp0 : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  let d1 : Fin p := ⟨1, by omega⟩; let d0 : Fin p := ⟨0, hp0⟩
  let L₀ : Language (Fin p) := Language.starChain [d1] [([d0], [])]
  let D : DFA (Fin p) (Fin 3) := {
    step := fun q a ↦
      if q = 0 then (if a = d1 then 1 else 2) else if q = 1 then (if a = d0 then 1 else 2) else 2
    start := 0
    accept := {1}
  }
  have hD_two : ∀ w : List (Fin p), D.evalFrom 2 w = 2 := by
    intro w; induction w with | nil => rfl | cons _ _ ih => simpa [D] using ih
  have hD_one : ∀ w : List (Fin p), D.evalFrom 1 w = 1 ↔ ∃ n : ℕ, w = List.replicate n d0 := by
    intro w; induction w with
    | nil => exact ⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ rfl⟩
    | cons a w ih =>
      simp only [DFA.evalFrom_cons, D, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
      split_ifs with ha
      · subst ha; rw [ih]; exact ⟨fun ⟨n, hw⟩ ↦ ⟨n + 1, by rw [hw, List.replicate_succ]⟩,
          fun ⟨n, hw⟩ ↦ by cases n with
            | zero => simp at hw
            | succ n => rw [List.replicate_succ, List.cons.injEq] at hw; exact ⟨n, hw.2⟩⟩
      · rw [hD_two]; refine ⟨fun h ↦ by simp at h, ?_⟩
        rintro ⟨_ | n, hw⟩
        · simp at hw
        · rw [List.replicate_succ, List.cons.injEq] at hw; exact absurd hw.1 ha
  have hflat : ∀ n : ℕ, (List.replicate n [d0]).flatten = List.replicate n d0 := fun n ↦
    List.eq_replicate_iff.mpr ⟨by simp, fun d hd ↦ by
      obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
      rw [(List.mem_replicate.mp hl).2, List.mem_singleton] at hdl; exact hdl⟩
  have hD_acc : D.accepts = L₀ := by
    ext w; rw [DFA.mem_accepts, DFA.eval]
    simp only [L₀, Language.mem_starChain_cons_iff, Language.mem_starChain_nil_iff]
    cases w with
    | nil => refine ⟨fun h ↦ by simp [D] at h, ?_⟩; rintro ⟨_, _, _, h⟩; simp at h
    | cons a w =>
      simp only [DFA.evalFrom_cons, D, ↓reduceIte, Set.mem_singleton_iff]; split_ifs with ha
      · subst ha; rw [hD_one]; exact ⟨fun ⟨n, hw⟩ ↦ ⟨n, [], rfl, by simp [hflat, hw]⟩,
          fun ⟨n, _, rfl, hw⟩ ↦ ⟨n, by
            simp only [hflat, List.append_nil, List.cons_append, List.nil_append,
              List.cons.injEq, true_and] at hw
            exact hw⟩⟩
      · rw [hD_two]; refine ⟨fun h ↦ by simp at h, ?_⟩
        rintro ⟨_, _, rfl, hw⟩
        simp only [List.append_nil, List.cons_append, List.nil_append, List.cons.injEq] at hw
        exact absurd hw.1 ha
  have hM_preg : evalLangMSD p L₀ ∈ pregSet p := by
    rw [mem_pregSet_iff]; exact ⟨L₀, ⟨Fin 3, inferInstance, D, hD_acc⟩,
      Language.hasPolyGrowth_starChain [d1] [([d0], [])], rfl⟩
  have hM_pows : evalLangMSD p L₀ = {x : ℕ | ∃ n : ℕ, x = p ^ n} := by
    ext x; simp only [L₀, mem_evalLangMSD_iff, Language.mem_starChain_cons_iff,
      Language.mem_starChain_nil_iff, Set.mem_ofPred_eq]
    have hd0_eq : d0 = 0 := rfl; constructor
    · rintro ⟨_, ⟨n, _, rfl, rfl⟩, rfl⟩; refine ⟨n, ?_⟩
      rw [List.append_nil, hflat]; change evalWordMSD p (d1 :: List.replicate n d0) = p ^ n
      rw [evalWordMSD_cons, List.length_replicate, hd0_eq, evalWordMSD_replicate_zero, add_zero]
      simp [d1]
    · rintro ⟨n, rfl⟩
      refine ⟨[d1] ++ (List.replicate n [d0]).flatten ++ [], ⟨n, [], rfl, rfl⟩, ?_⟩
      rw [List.append_nil, hflat]; change evalWordMSD p (d1 :: List.replicate n d0) = p ^ n
      rw [evalWordMSD_cons, List.length_replicate, hd0_eq, evalWordMSD_replicate_zero, add_zero]
      simp [d1]
  intro hsub; obtain ⟨φ, hpres, hφ⟩ := hsub hM_preg
  have hdef0 :
      (∅ : Set ℕ).Definable₁ FirstOrder.Language.presburger (evalLangMSD p L₀) := by
    rw [Set.Definable₁, Set.empty_definable_iff]; refine ⟨toPresburgerFormula φ, ?_⟩
    ext x; simp only [Set.mem_ofPred_eq, FirstOrder.Language.Formula.Realize]
    have hx_eq : (![x 0] : Fin 1 → ℕ) = x := by ext i; fin_cases i; rfl
    have hcalc : x 0 ∈ evalLangMSD p L₀ ↔ (toPresburgerFormula φ).Realize x default :=
      calc x 0 ∈ evalLangMSD p L₀
          ↔ φ.Realize 2 ![x 0] := hφ (x 0)
        _ ↔ φ.Realize 2 (Fin.cons (x 0) Fin.elim0) := by
            have hcons : (![x 0] : Fin 1 → ℕ) = Fin.cons (x 0) Fin.elim0 := by
              ext i; fin_cases i; simp
            rw [hcons]
        _ ↔ (toPresburgerFormula φ).Realize ![x 0] Fin.elim0 :=
            (realize_toPresburgerFormula_aux hpres (rfl : 0 + 1 = 1) (x 0) Fin.elim0).symm
        _ ↔ (toPresburgerFormula φ).Realize x Fin.elim0 := by
            rw [hx_eq]
        _ ↔ (toPresburgerFormula φ).Realize x default := by
            apply iff_of_eq; congr 1; exact Subsingleton.elim (α := Fin 0 → ℕ) _ _
    exact hcalc.trans
      (iff_of_eq (congrArg ((toPresburgerFormula φ).Realize x)
        (Subsingleton.elim (α := Fin 0 → ℕ) _ _)))
  obtain ⟨t, ℓ, hℓ, hper⟩ :=
    FirstOrder.Language.presburger.definable₁_iff_ultimately_periodic.mp
      (hdef0.mono (Set.empty_subset Set.univ))
  rw [hM_pows] at hper; let n := t + ℓ
  have hpn_ge_t : p ^ n ≥ t := by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp n; omega
  obtain ⟨m, hm⟩ := (hper (p ^ n) hpn_ge_t).mp ⟨n, rfl⟩
  have hm_gt : n < m := by
    by_contra hle; rw [not_lt] at hle
    have : p ^ m ≤ p ^ n := Nat.pow_le_pow_right hp0 hle; omega
  have hm_ge : p ^ (n + 1) ≤ p ^ m := Nat.pow_le_pow_right hp0 (by omega)
  have hgap : p ^ n + ℓ < p ^ (n + 1) := by
    have hpn_gt : ℓ < p ^ n := by
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : 2 ^ n ≤ p ^ n := Nat.pow_le_pow_left hp n; omega
    have h2pn : 2 * p ^ n ≤ p * p ^ n := Nat.mul_le_mul_right _ hp; rw [pow_succ']; omega
  omega

end Papers.arxiv_2010_12892
