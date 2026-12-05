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

public import Papers.lipics_icalp_2020_100.PrimePower
public import Mathlib.Order.Filter.AtTopBot.Defs

import CslibFrontier.Computability.QueryComplexity.RelevantCoordinates
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hypergraph Ramsey Bounds and Modulo-`p ^ k` Degree of Non-Degenerate Functions

This module formalizes Section 3.2 of `lipics-icalp-2020-100`, proving Theorem 1.4:

- Definition 3.8: Two-color `k`-uniform hypergraph Ramsey numbers `hypergraphRamsey k s t`.
- Theorem 3.9 (Erdős–Rado 1952): Classical upper bounds
  `r_2(s, t) ≤ (s + t - 2).choose (t - 1)` and
  `r_k(s, t) ≤ 2 ^ ((r_{k - 1}(s - 1, t - 1)).choose (k - 1))` for `k ≥ 3` and `s, t ≥ k + 1`.
- Lemma 3.6: Embedding a non-trivial symmetric Boolean function of size `≥ r(n)` (for a monotone
  diverging function `r : ℕ → ℕ`) as a restriction of any non-degenerate Boolean function on
  `n` bits.
- Theorem 1.4: Tight lower bound `deg_{p ^ k}(f) ≥ (p - 1) * k` for every non-degenerate Boolean
  function `f` with sufficiently large input length `n`.
-/

public section

namespace Papers.lipics_icalp_2020_100

open Cslib Cslib.BitString Finset Filter

/-! ### Definition 3.8: `k`-uniform hypergraph Ramsey numbers -/

/-- A subset `U` contains a monochromatic `k`-uniform clique of color `b` and size `s`. -/
def HasMonoClique (k s : ℕ) {V : Type*} (c : Finset V → Bool) (b : Bool) (U : Finset V) : Prop :=
  ∃ S ⊆ U, S.card = s ∧ ∀ e ⊆ S, e.card = k → c e = b

/-- The Ramsey property for `2`-colorings of `k`-uniform hypergraphs on `Fin N`. -/
def IsHypergraphRamsey (k s t N : ℕ) : Prop :=
  ∀ c : Finset (Fin N) → Bool,
    HasMonoClique k s c true Finset.univ ∨ HasMonoClique k t c false Finset.univ

/-- **Definition 3.8**: The two-color `k`-uniform hypergraph Ramsey number `r_k(s, t)`. -/
noncomputable def hypergraphRamsey (k s t : ℕ) : ℕ :=
  sInf {N : ℕ | IsHypergraphRamsey k s t N}

lemma isHypergraphRamsey_transfer {k s t N : ℕ} {V : Type*}
    (hR : IsHypergraphRamsey k s t N) {U : Finset V} (hU : N ≤ U.card)
    (c : Finset V → Bool) :
    HasMonoClique k s c true U ∨ HasMonoClique k t c false U := by
  classical
  let eFin : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let emb : Fin N ↪ V :=
    ⟨fun i => (eFin ⟨i.1, lt_of_lt_of_le i.2 hU⟩).1, fun a b hab => by
      have h1 : eFin ⟨a.1, lt_of_lt_of_le a.2 hU⟩ = eFin ⟨b.1, lt_of_lt_of_le b.2 hU⟩ :=
        Subtype.ext hab
      have h2 := eFin.injective h1
      exact Fin.ext (by simpa using congrArg Fin.val h2)⟩
  have hemb_mem : ∀ i : Fin N, emb i ∈ U := fun i => (eFin ⟨i.1, lt_of_lt_of_le i.2 hU⟩).2
  let c' : Finset (Fin N) → Bool := fun e => c (e.map emb)
  rcases hR c' with ⟨S, _, hSc, hSm⟩ | ⟨T, _, hTc, hTm⟩
  · left
    refine ⟨S.map emb, ?_, by rw [Finset.card_map, hSc], ?_⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
      exact hemb_mem i
    · intro f hf hfc
      have hsub : f ⊆ Finset.univ.map emb :=
        hf.trans (Finset.map_subset_map.mpr (Finset.subset_univ S))
      let f' : Finset (Fin N) := S.filter (fun i => emb i ∈ f)
      have hf'_eq : f'.map emb = f := by
        ext v
        simp only [f', Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
        · intro hv
          obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp (hf hv)
          exact ⟨i, ⟨hiS, hv⟩, rfl⟩
      have hf'_sub : f' ⊆ S := Finset.filter_subset _ _
      have hf'_card : f'.card = k := by
        rw [← Finset.card_map emb, hf'_eq, hfc]
      have hc' := hSm f' hf'_sub hf'_card
      simpa [c', hf'_eq] using hc'
  · right
    refine ⟨T.map emb, ?_, by rw [Finset.card_map, hTc], ?_⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
      exact hemb_mem i
    · intro f hf hfc
      let f' : Finset (Fin N) := T.filter (fun i => emb i ∈ f)
      have hf'_eq : f'.map emb = f := by
        ext v
        simp only [f', Finset.mem_map, Finset.mem_filter]
        constructor
        · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
        · intro hv
          obtain ⟨i, hiT, rfl⟩ := Finset.mem_map.mp (hf hv)
          exact ⟨i, ⟨hiT, hv⟩, rfl⟩
      have hf'_sub : f' ⊆ T := Finset.filter_subset _ _
      have hf'_card : f'.card = k := by
        rw [← Finset.card_map emb, hf'_eq, hfc]
      have hc' := hTm f' hf'_sub hf'_card
      simpa [c', hf'_eq] using hc'

lemma isHypergraphRamsey_mono {k s t N N' : ℕ} (hNN' : N ≤ N')
    (h : IsHypergraphRamsey k s t N) : IsHypergraphRamsey k s t N' :=
  fun c => isHypergraphRamsey_transfer h (by simpa using hNN') c

/-! ### Theorem 3.9 (Erdős–Rado 1952) -/

/-- Base case `k = 2` of Erdős–Rado / Erdős–Szekeres: `IsHypergraphRamsey 2 s t C(s+t-2, t-1)`. -/
theorem isHypergraphRamsey_two : ∀ s t : ℕ, 1 ≤ s → 1 ≤ t →
    IsHypergraphRamsey 2 s t ((s + t - 2).choose (t - 1)) := by
  suffices h : ∀ m s t : ℕ, s + t = m → 1 ≤ s → 1 ≤ t →
      IsHypergraphRamsey 2 s t ((s + t - 2).choose (t - 1)) from
    fun s t hs ht => h (s + t) s t rfl hs ht
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s t hsum hs ht c
    by_cases hs1 : s = 1
    · subst hs1
      have hN : (1 + t - 2).choose (t - 1) = 1 := by
        have : 1 + t - 2 = t - 1 := by omega
        rw [this, Nat.choose_self]
      left
      refine ⟨{⟨0, by omega⟩}, Finset.subset_univ _, Finset.card_singleton _, ?_⟩
      intro e he hec
      have := Finset.card_le_card he
      rw [Finset.card_singleton] at this
      omega
    · by_cases ht1 : t = 1
      · subst ht1
        have hN : (s + 1 - 2).choose (1 - 1) = 1 := by simp
        right
        refine ⟨{⟨0, by omega⟩}, Finset.subset_univ _, Finset.card_singleton _, ?_⟩
        intro e he hec
        have := Finset.card_le_card he
        rw [Finset.card_singleton] at this
        omega
      · have hs2 : 2 ≤ s := by omega
        have ht2 : 2 ≤ t := by omega
        set N₁ := ((s - 1) + t - 2).choose (t - 1)
        set N₂ := (s + (t - 1) - 2).choose ((t - 1) - 1)
        have hN : (s + t - 2).choose (t - 1) = N₁ + N₂ := by
          have h1 : s + t - 2 = (s + t - 3) + 1 := by omega
          have h2 : t - 1 = (t - 2) + 1 := by omega
          have h3 : (s - 1) + t - 2 = s + t - 3 := by omega
          have h4 : s + (t - 1) - 2 = s + t - 3 := by omega
          have h5 : (t - 1) - 1 = t - 2 := by omega
          simp only [N₁, N₂, h3, h4, h5]
          rw [h1, h2, Nat.choose_succ_succ, add_comm]
        have hN_pos : 0 < (s + t - 2).choose (t - 1) :=
          Nat.choose_pos (by omega)
        let v₀ : Fin ((s + t - 2).choose (t - 1)) := ⟨0, hN_pos⟩
        let rest : Finset (Fin ((s + t - 2).choose (t - 1))) := Finset.univ.erase v₀
        let R : Finset (Fin ((s + t - 2).choose (t - 1))) :=
          rest.filter (fun u => c {v₀, u} = true)
        let B : Finset (Fin ((s + t - 2).choose (t - 1))) :=
          rest.filter (fun u => c {v₀, u} = false)
        have hRB : R.card + B.card = rest.card := by
          have hdisj : Disjoint R B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp_all
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext u; simp only [R, B, Finset.mem_union, Finset.mem_filter]
          cases c {v₀, u} <;> simp
        have hrest_card : rest.card = N₁ + N₂ - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin, hN]
        have hN1_pos : 0 < N₁ := Nat.choose_pos (by omega)
        have hN2_pos : 0 < N₂ := Nat.choose_pos (by omega)
        have hpig : N₁ ≤ R.card ∨ N₂ ≤ B.card := by omega
        rcases hpig with hR | hB
        · have hIH := ih (s - 1 + t) (by omega) (s - 1) t rfl (by omega) ht
          rcases isHypergraphRamsey_transfer hIH hR c with ⟨S, hSR, hSc, hSm⟩ | ⟨T, hTR, hTc, hTm⟩
          · left
            have hv₀S : v₀ ∉ S := fun h => by
              have := (Finset.mem_filter.mp (hSR h)).1
              exact (Finset.notMem_erase v₀ Finset.univ) this
            refine ⟨insert v₀ S, Finset.subset_univ _, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hv₀S, hSc]; omega
            · intro e he hec
              by_cases hv : v₀ ∈ e
              · have he' : (e.erase v₀).card = 1 := by
                  rw [Finset.card_erase_of_mem hv, hec]
                obtain ⟨u, hu⟩ := Finset.card_eq_one.mp he'
                have huS : u ∈ S := by
                  have h1 : u ∈ e.erase v₀ := hu ▸ Finset.mem_singleton_self u
                  have h2 := Finset.mem_erase.mp h1
                  exact (Finset.mem_insert.mp (he h2.2)).resolve_left h2.1
                have he_eq : e = {v₀, u} := by
                  rw [← Finset.insert_erase hv, hu]
                rw [he_eq]
                exact (Finset.mem_filter.mp (hSR huS)).2
              · have heS : e ⊆ S := fun x hx =>
                  (Finset.mem_insert.mp (he hx)).resolve_left (fun h => hv (h ▸ hx))
                exact hSm e heS hec
          · right
            exact ⟨T, Finset.subset_univ _, hTc, hTm⟩
        · have hIH := ih (s + (t - 1)) (by omega) s (t - 1) rfl hs (by omega)
          rcases isHypergraphRamsey_transfer hIH hB c with ⟨S, hSB, hSc, hSm⟩ | ⟨T, hTB, hTc, hTm⟩
          · left
            exact ⟨S, Finset.subset_univ _, hSc, hSm⟩
          · right
            have hv₀T : v₀ ∉ T := fun h => by
              have := (Finset.mem_filter.mp (hTB h)).1
              exact (Finset.notMem_erase v₀ Finset.univ) this
            refine ⟨insert v₀ T, Finset.subset_univ _, ?_, ?_⟩
            · rw [Finset.card_insert_of_notMem hv₀T, hTc]; omega
            · intro e he hec
              by_cases hv : v₀ ∈ e
              · have he' : (e.erase v₀).card = 1 := by
                  rw [Finset.card_erase_of_mem hv, hec]
                obtain ⟨u, hu⟩ := Finset.card_eq_one.mp he'
                have huT : u ∈ T := by
                  have h1 : u ∈ e.erase v₀ := hu ▸ Finset.mem_singleton_self u
                  have h2 := Finset.mem_erase.mp h1
                  exact (Finset.mem_insert.mp (he h2.2)).resolve_left h2.1
                have he_eq : e = {v₀, u} := by
                  rw [← Finset.insert_erase hv, hu]
                rw [he_eq]
                exact (Finset.mem_filter.mp (hTB huT)).2
              · have heT : e ⊆ T := fun x hx =>
                  (Finset.mem_insert.mp (he hx)).resolve_left (fun h => hv (h ▸ hx))
                exact hTm e heT hec

/-- Auxiliary recursion for the Erdős–Rado vertex-extraction threshold. -/
def erdosRadoThresh (k M : ℕ) : ℕ → ℕ
  | 0 => 1
  | r + 1 => 2 ^ ((M - (r + 1)).choose (k - 1)) * (erdosRadoThresh k M r - 1) + 2

lemma erdosRadoThresh_pos (k M r : ℕ) : 1 ≤ erdosRadoThresh k M r := by
  cases r with
  | zero => simp [erdosRadoThresh]
  | succ r => simp [erdosRadoThresh]

/-- Erdős–Rado vertex-extraction step: from `erdosRadoThresh k M (M - r)` vertices we can extract
`M` vertices plus a terminal witness `w₀` so that every `k`-subset of the prefix has a uniform
color with all later vertices. -/
private lemma erdosRado_extract {k M N : ℕ} (c : Finset (Fin N) → Bool) :
    ∀ d : ℕ, d ≤ M →
      ∀ (v : Fin (M - d) → Fin N) (A : Finset (Fin N)),
        Function.Injective v →
        (∀ i : Fin (M - d), v i ∉ A) →
        (∀ (e : Finset (Fin N)), e ⊆ Finset.univ.image v → e.card = k →
          ∀ x ∈ A, ∀ y ∈ A, c (insert x e) = c (insert y e)) →
        (∀ (j : Fin (M - d)) (e : Finset (Fin N)),
          e ⊆ (Finset.univ.filter (fun i : Fin (M - d) => i.1 < j.1)).image v →
          e.card = k → ∀ y ∈ A, c (insert (v j) e) = c (insert y e)) →
        erdosRadoThresh k M d ≤ A.card →
        ∃ (V : Fin M → Fin N) (w₀ : Fin N),
          Function.Injective V ∧
          (∀ i : Fin M, V i ≠ w₀) ∧
          (∀ (j : Fin M) (e : Finset (Fin N)),
            e ⊆ (Finset.univ.filter (fun i : Fin M => i.1 < j.1)).image V →
            e.card = k → c (insert (V j) e) = c (insert w₀ e)) := by
  intro d
  induction d with
  | zero =>
    intro _ v A hv hdisj _ hstab hcard
    let V : Fin M → Fin N := fun i => v ⟨i.1, by omega⟩
    have hVinj : Function.Injective V := fun a b hab =>
      Fin.ext (by simpa using congrArg Fin.val (hv hab))
    have hVdisj : ∀ i : Fin M, V i ∉ A := fun i => hdisj ⟨i.1, by omega⟩
    have hVstab : ∀ (j : Fin M) (e : Finset (Fin N)),
        e ⊆ (Finset.univ.filter (fun i : Fin M => i.1 < j.1)).image V →
        e.card = k → ∀ y ∈ A, c (insert (V j) e) = c (insert y e) := by
      intro j e he hec y hy
      refine hstab ⟨j.1, by omega⟩ e ?_ hec y hy
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (he hz)
      exact Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, by simpa using hi, rfl⟩
    have hApos : 0 < A.card := lt_of_lt_of_le (by simp [erdosRadoThresh]) hcard
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp hApos
    exact ⟨V, w₀, hVinj, fun i h => hVdisj i (h ▸ hw₀),
      fun j e he hec => hVstab j e he hec w₀ hw₀⟩
  | succ d ih =>
    intro hdM v A hv hdisj hAconst hstab hcard
    have hr_lt : M - (d + 1) < M := by omega
    have hr_succ : M - d = (M - (d + 1)) + 1 := by omega
    have hApos : 0 < A.card := lt_of_lt_of_le (erdosRadoThresh_pos k M (d + 1)) hcard
    obtain ⟨u, huA⟩ := Finset.card_pos.mp hApos
    let A' := A.erase u
    let Vset : Finset (Fin N) := Finset.univ.image v
    have hVcard : Vset.card = M - (d + 1) := by
      rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    let Eset : Finset (Finset (Fin N)) := Vset.powersetCard (k - 1)
    have hEcard : Eset.card = (M - (d + 1)).choose (k - 1) := by
      rw [Finset.card_powersetCard, hVcard]
    let sig : Fin N → ({e : Finset (Fin N) // e ∈ Eset} → Bool) :=
      fun w e => c (insert w (insert u e.1))
    let cod : Finset ({e : Finset (Fin N) // e ∈ Eset} → Bool) := Finset.univ
    have hcod_card : cod.card = 2 ^ ((M - (d + 1)).choose (k - 1)) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hEcard]
    have hcod_ne : cod.Nonempty := Finset.univ_nonempty
    have hA'_card : cod.card * (erdosRadoThresh k M d - 1) < A'.card := by
      rw [hcod_card, Finset.card_erase_of_mem huA]
      simp only [erdosRadoThresh] at hcard
      omega
    obtain ⟨f₀, _, hf₀⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun w _ => Finset.mem_univ (sig w)) hA'_card
    let A_next := A'.filter (fun w => sig w = f₀)
    have hAnext_sub_A' : A_next ⊆ A' := Finset.filter_subset _ _
    have hAnext_sub_A : A_next ⊆ A := hAnext_sub_A'.trans (Finset.erase_subset u A)
    have hAnext_card : erdosRadoThresh k M d ≤ A_next.card := by
      change erdosRadoThresh k M d ≤ (A'.filter (fun w => sig w = f₀)).card
      have hpos := erdosRadoThresh_pos k M d
      omega
    -- Extend `v` by appending `u` at position `M - (d + 1)`
    let v_next : Fin (M - d) → Fin N := fun i =>
      if hi : i.1 < M - (d + 1) then v ⟨i.1, hi⟩ else u
    have hv_next_inj : Function.Injective v_next := by
      intro i j hij
      dsimp only [v_next] at hij
      split_ifs at hij with hi hj hj
      · exact Fin.ext (by simpa using congrArg Fin.val (hv hij))
      · exact absurd (hij ▸ huA) (hdisj ⟨i.1, hi⟩)
      · exact absurd (hij.symm ▸ huA) (hdisj ⟨j.1, hj⟩)
      · exact Fin.ext (by omega)
    have hdisj_next : ∀ i : Fin (M - d), v_next i ∉ A_next := by
      intro i hi_mem
      dsimp only [v_next] at hi_mem
      split_ifs at hi_mem with hi
      · exact hdisj ⟨i.1, hi⟩ (hAnext_sub_A hi_mem)
      · exact (Finset.notMem_erase u A) (hAnext_sub_A' hi_mem)
    have hVnext_eq : Finset.univ.image v_next = insert u Vset := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Vset]
      constructor
      · rintro ⟨i, rfl⟩
        dsimp only [v_next]
        split_ifs with hi
        · right; exact ⟨⟨i.1, hi⟩, rfl⟩
        · left; rfl
      · rintro (rfl | ⟨i, rfl⟩)
        · exact ⟨⟨M - (d + 1), by omega⟩, by simp [v_next]⟩
        · exact ⟨⟨i.1, by omega⟩, by simp [v_next, i.2]⟩
    have hAconst_next : ∀ (e : Finset (Fin N)), e ⊆ Finset.univ.image v_next → e.card = k →
        ∀ x ∈ A_next, ∀ y ∈ A_next, c (insert x e) = c (insert y e) := by
      intro e he hec x hx y hy
      rw [hVnext_eq] at he
      by_cases hu : u ∈ e
      · have he_sub : e.erase u ⊆ Vset := fun z hz => by
          have hz' := Finset.mem_erase.mp hz
          exact (Finset.mem_insert.mp (he hz'.2)).resolve_left hz'.1
        have he_card : (e.erase u).card = k - 1 := by
          rw [Finset.card_erase_of_mem hu, hec]
        have he_mem : e.erase u ∈ Eset := Finset.mem_powersetCard.mpr ⟨he_sub, he_card⟩
        have hfx : sig x ⟨e.erase u, he_mem⟩ = f₀ ⟨e.erase u, he_mem⟩ :=
          congrFun (Finset.mem_filter.mp hx).2 _
        have hfy : sig y ⟨e.erase u, he_mem⟩ = f₀ ⟨e.erase u, he_mem⟩ :=
          congrFun (Finset.mem_filter.mp hy).2 _
        have heq : c (insert x (insert u (e.erase u))) = c (insert y (insert u (e.erase u))) :=
          hfx.trans hfy.symm
        rwa [Finset.insert_erase hu] at heq
      · have he_sub : e ⊆ Vset := fun z hz =>
          (Finset.mem_insert.mp (he hz)).resolve_left (fun h => hu (h ▸ hz))
        exact hAconst e he_sub hec x (hAnext_sub_A hx) y (hAnext_sub_A hy)
    have hstab_next : ∀ (j : Fin (M - d)) (e : Finset (Fin N)),
        e ⊆ (Finset.univ.filter (fun i : Fin (M - d) => i.1 < j.1)).image v_next →
        e.card = k → ∀ y ∈ A_next, c (insert (v_next j) e) = c (insert y e) := by
      intro j e he hec y hy
      by_cases hj : j.1 < M - (d + 1)
      · have hvj : v_next j = v ⟨j.1, hj⟩ := by simp [v_next, hj]
        have he_sub :
            e ⊆ (Finset.univ.filter (fun i : Fin (M - (d + 1)) => i.1 < j.1)).image v := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (he hz)
          have hij : i.1 < j.1 := (Finset.mem_filter.mp hi).2
          have hi' : i.1 < M - (d + 1) := lt_trans hij hj
          refine Finset.mem_image.mpr ⟨⟨i.1, hi'⟩, by simp [hij], ?_⟩
          simp [v_next, hi']
        rw [hvj]
        exact hstab ⟨j.1, hj⟩ e he_sub hec y (hAnext_sub_A hy)
      · have hvj : v_next j = u := by simp [v_next, hj]
        have he_sub : e ⊆ Vset := by
          intro z hz
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (he hz)
          have hij : i.1 < j.1 := (Finset.mem_filter.mp hi).2
          have hi' : i.1 < M - (d + 1) := by omega
          refine Finset.mem_image.mpr ⟨⟨i.1, hi'⟩, Finset.mem_univ _, ?_⟩
          simp [v_next, hi']
        rw [hvj]
        exact hAconst e he_sub hec u huA y (hAnext_sub_A hy)
    exact ih (by omega) v_next A_next hv_next_inj hdisj_next hAconst_next hstab_next hAnext_card

/-- Erdős–Rado inductive step: `IsHypergraphRamsey k (s - 1) (t - 1) M` implies
`IsHypergraphRamsey (k + 1) s t (erdosRadoThresh k M M)`. -/
theorem isHypergraphRamsey_succ {k s t M : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hM : IsHypergraphRamsey k (s - 1) (t - 1) M) :
    IsHypergraphRamsey (k + 1) s t (erdosRadoThresh k M M) := by
  intro c
  have hv_empty : Function.Injective (fun i : Fin (M - M) =>
      (⟨0, erdosRadoThresh_pos k M M⟩ : Fin (erdosRadoThresh k M M))) :=
    fun i => (by have := i.2; omega : False).elim
  obtain ⟨V, w₀, hVinj, hVw₀, hstab⟩ := erdosRado_extract (k := k) c M le_rfl
    (fun i : Fin (M - M) => (⟨0, erdosRadoThresh_pos k M M⟩ : Fin (erdosRadoThresh k M M)))
    Finset.univ hv_empty (fun i => (by have := i.2; omega : False).elim)
    (fun e he hec => by
      have h0 : e.card = 0 := by
        have hle := Finset.card_le_card he
        have himg : (Finset.univ.image (fun i : Fin (M - M) =>
            (⟨0, erdosRadoThresh_pos k M M⟩ : Fin (erdosRadoThresh k M M)))).card = 0 := by
          simp
        omega
      omega)
    (fun j => (by have := j.2; omega : False).elim)
    (by simp)
  let c' : Finset (Fin M) → Bool := fun e => c (insert w₀ (e.image V))
  have hmono_lift : ∀ (b : Bool) (r : ℕ) (S : Finset (Fin M)),
      S.card = r - 1 → 1 ≤ r →
      (∀ e ⊆ S, e.card = k → c' e = b) →
      HasMonoClique (k + 1) r c b Finset.univ := by
    intro b r S hSc hr hSm
    have hw₀S : w₀ ∉ S.image V := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hVw₀ i hi
    refine ⟨insert w₀ (S.image V), Finset.subset_univ _, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hw₀S, Finset.card_image_of_injective _ hVinj, hSc]
      omega
    · intro f hf hfc
      by_cases hw : w₀ ∈ f
      · have hf_sub : f.erase w₀ ⊆ S.image V := fun z hz => by
          have hz' := Finset.mem_erase.mp hz
          exact (Finset.mem_insert.mp (hf hz'.2)).resolve_left hz'.1
        let e : Finset (Fin M) := S.filter (fun i => V i ∈ f.erase w₀)
        have he_img : e.image V = f.erase w₀ := by
          ext z
          simp only [e, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
          · intro hz
            obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (hf_sub hz)
            exact ⟨i, ⟨hiS, hz⟩, rfl⟩
        have he_card : e.card = k := by
          rw [← Finset.card_image_of_injective _ hVinj, he_img,
            Finset.card_erase_of_mem hw, hfc]
          omega
        have hc' := hSm e (Finset.filter_subset _ _) he_card
        simpa [c', he_img, Finset.insert_erase hw] using hc'
      · have hf_sub : f ⊆ S.image V := fun z hz =>
          (Finset.mem_insert.mp (hf hz)).resolve_left (fun h => hw (h ▸ hz))
        let e : Finset (Fin M) := S.filter (fun i => V i ∈ f)
        have he_img : e.image V = f := by
          ext z
          simp only [e, Finset.mem_image, Finset.mem_filter]
          constructor
          · rintro ⟨i, ⟨_, hi⟩, rfl⟩; exact hi
          · intro hz
            obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp (hf_sub hz)
            exact ⟨i, ⟨hiS, hz⟩, rfl⟩
        have he_card : e.card = k + 1 := by
          rw [← Finset.card_image_of_injective _ hVinj, he_img, hfc]
        have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
        let j : Fin M := e.max' he_ne
        have hj_mem : j ∈ e := Finset.max'_mem e he_ne
        let e' : Finset (Fin M) := e.erase j
        have he'_card : e'.card = k := by
          rw [Finset.card_erase_of_mem hj_mem, he_card]; omega
        have he'_sub : e' ⊆ S := (Finset.erase_subset j e).trans (Finset.filter_subset _ _)
        have he'_lt : e'.image V ⊆ (Finset.univ.filter (fun i : Fin M => i.1 < j.1)).image V := by
          refine Finset.image_subset_image fun i hi => ?_
          have hi' := Finset.mem_erase.mp hi
          have hle : i ≤ j := Finset.le_max' e i hi'.2
          have hlt : i < j := lt_of_le_of_ne hle hi'.1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hVje : insert (V j) (e'.image V) = f := by
          rw [← Finset.image_insert, Finset.insert_erase hj_mem, he_img]
        have hst := hstab j (e'.image V) he'_lt
          (by rw [Finset.card_image_of_injective _ hVinj, he'_card])
        rw [← hVje, hst]
        exact hSm e' he'_sub he'_card
  rcases hM c' with ⟨S, _, hSc, hSm⟩ | ⟨T, _, hTc, hTm⟩
  · exact Or.inl (hmono_lift true s S hSc hs hSm)
  · exact Or.inr (hmono_lift false t T hTc ht hTm)

/-- Every two-color `k`-uniform hypergraph Ramsey number exists (`k ≥ 2`, `s, t ≥ 1`). -/
theorem exists_isHypergraphRamsey : ∀ k s t : ℕ, 2 ≤ k → 1 ≤ s → 1 ≤ t →
    ∃ N : ℕ, IsHypergraphRamsey k s t N := by
  intro k
  induction k with
  | zero => intro _ _ hk; omega
  | succ k ih =>
    intro s t hk hs ht
    by_cases hk1 : k = 1
    · subst hk1
      exact ⟨(s + t - 2).choose (t - 1), isHypergraphRamsey_two s t hs ht⟩
    · have hk2 : 2 ≤ k := by omega
      by_cases hs1 : s = 1
      · subst hs1
        refine ⟨1, fun c => Or.inl ⟨{⟨0, by omega⟩}, Finset.subset_univ _,
          Finset.card_singleton _, fun e he hec => ?_⟩⟩
        have := Finset.card_le_card he
        rw [Finset.card_singleton] at this
        omega
      · by_cases ht1 : t = 1
        · subst ht1
          refine ⟨1, fun c => Or.inr ⟨{⟨0, by omega⟩}, Finset.subset_univ _,
            Finset.card_singleton _, fun e he hec => ?_⟩⟩
          have := Finset.card_le_card he
          rw [Finset.card_singleton] at this
          omega
        · obtain ⟨M, hM⟩ := ih (s - 1) (t - 1) hk2 (by omega) (by omega)
          exact ⟨erdosRadoThresh k M M, isHypergraphRamsey_succ hk2 hs ht hM⟩

lemma isHypergraphRamsey_hypergraphRamsey {k s t : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    IsHypergraphRamsey k s t (hypergraphRamsey k s t) :=
  Nat.sInf_mem (s := {N : ℕ | IsHypergraphRamsey k s t N})
    (exists_isHypergraphRamsey k s t hk hs ht)

lemma hypergraphRamsey_le_of_isHypergraphRamsey {k s t N : ℕ}
    (h : IsHypergraphRamsey k s t N) : hypergraphRamsey k s t ≤ N :=
  Nat.sInf_le h

/-- **Theorem 3.9 (base `k = 2`)**: `r_2(s, t) ≤ (s + t - 2).choose (t - 1)`. -/
theorem hypergraphRamsey_two_le {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    hypergraphRamsey 2 s t ≤ (s + t - 2).choose (t - 1) :=
  hypergraphRamsey_le_of_isHypergraphRamsey (isHypergraphRamsey_two s t hs ht)

private lemma erdosRadoThresh_le_two_pow {k M : ℕ} (hk : 2 ≤ k) (hM : k + 1 ≤ M) :
    erdosRadoThresh k M M ≤ 2 ^ (M.choose k) := by
  have hsum_choose : ∀ r, r ≤ M →
      ∑ j ∈ range r, (M - (j + 1)).choose (k - 1) =
        M.choose k - (M - r).choose k := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega)]
      have hpas : (M - r).choose k = (M - (r + 1)).choose k + (M - (r + 1)).choose (k - 1) := by
        have h1 : M - r = (M - (r + 1)) + 1 := by omega
        have h2 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [h1, h2, Nat.choose_succ_succ, add_comm]
        simp only [Nat.succ_eq_add_one, ← h2]
      have hle : (M - r).choose k ≤ M.choose k := Nat.choose_le_choose k (Nat.sub_le M r)
      omega
  have hhead : ∀ t, t ≤ k - 1 →
      erdosRadoThresh k M (M - (k - 1) + t) = erdosRadoThresh k M (M - (k - 1)) + t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t iht =>
      intro ht
      have hzero : (M - (M - (k - 1) + t + 1)).choose (k - 1) = 0 :=
        Nat.choose_eq_zero_of_lt (by omega)
      have hth_pos := erdosRadoThresh_pos k M (M - (k - 1) + t)
      have heq : M - (k - 1) + (t + 1) = (M - (k - 1) + t) + 1 := by omega
      rw [heq, erdosRadoThresh, hzero, pow_zero, one_mul, iht (by omega)]
      have hbase_pos := erdosRadoThresh_pos k M (M - (k - 1))
      omega
  have hM_eq : M = M - (k - 1) + (k - 1) := by omega
  have hpas_M : M.choose k = (M - 1).choose k + (M - 1).choose (k - 1) := by
    have hm1 : M = (M - 1) + 1 := by omega
    have hk1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hm1, hk1, Nat.choose_succ_succ, add_comm]
    simp only [Nat.succ_eq_add_one, ← hk1]
  have hsum_sharp : ∑ j ∈ range (M - (k - 1) - 1), (M - (j + 2)).choose (k - 1) =
      (M - 1).choose k := by
    have h := hsum_choose (M - (k - 1)) (by omega)
    have h1 : M - (k - 1) = (M - (k - 1) - 1) + 1 := by omega
    conv_lhs at h => rw [h1, Finset.sum_range_succ']
    have h2 : M - (M - (k - 1)) = k - 1 := by omega
    rw [h2, Nat.choose_eq_zero_of_lt (show k - 1 < k by omega), Nat.sub_zero] at h
    have hzero : (M - (0 + 1)).choose (k - 1) = (M - 1).choose (k - 1) := by simp
    have hrem : ∑ x ∈ range (M - (k - 1) - 1), (M - (x + 1 + 1)).choose (k - 1) =
        ∑ j ∈ range (M - (k - 1) - 1), (M - (j + 2)).choose (k - 1) := rfl
    omega
  have hstep_sharp : ∀ r, 1 ≤ r → r ≤ M - (k - 1) →
      erdosRadoThresh k M r ≤
        2 ^ (1 + ∑ j ∈ range (r - 1), (M - (j + 2)).choose (k - 1)) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => intro _; simp [erdosRadoThresh]
    | succ r hr ih =>
      intro hrM
      have hih := ih (by omega)
      have hpos : 1 ≤ (M - (r + 1)).choose (k - 1) := Nat.choose_pos (by omega)
      have h2ge : 2 ≤ 2 ^ ((M - (r + 1)).choose (k - 1)) :=
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ ((M - (r + 1)).choose (k - 1)) := Nat.pow_le_pow_right (by norm_num) hpos
      have hth_pos := erdosRadoThresh_pos k M r
      have hrec : erdosRadoThresh k M (r + 1) ≤
          2 ^ ((M - (r + 1)).choose (k - 1)) * erdosRadoThresh k M r := by
        simp only [erdosRadoThresh]
        have h1 : 2 ^ ((M - (r + 1)).choose (k - 1)) * (erdosRadoThresh k M r - 1) +
            2 ^ ((M - (r + 1)).choose (k - 1)) =
            2 ^ ((M - (r + 1)).choose (k - 1)) * erdosRadoThresh k M r := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hth_pos]
        omega
      have hsum_eq : (M - (r + 1)).choose (k - 1) +
          (1 + ∑ j ∈ range (r - 1), (M - (j + 2)).choose (k - 1)) =
          1 + ∑ j ∈ range r, (M - (j + 2)).choose (k - 1) := by
        have h1 : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
        conv_rhs => rw [h1, Finset.sum_range_succ]
        have h2 : r - 1 + 2 = r + 1 := by omega
        rw [h2]
        ring
      calc erdosRadoThresh k M (r + 1)
          ≤ 2 ^ ((M - (r + 1)).choose (k - 1)) * erdosRadoThresh k M r := hrec
        _ ≤ 2 ^ ((M - (r + 1)).choose (k - 1)) *
              2 ^ (1 + ∑ j ∈ range (r - 1), (M - (j + 2)).choose (k - 1)) :=
            Nat.mul_le_mul_left _ hih
        _ = 2 ^ (1 + ∑ j ∈ range r, (M - (j + 2)).choose (k - 1)) := by
            rw [← pow_add, hsum_eq]
  have hsh := hstep_sharp (M - (k - 1)) (by omega) le_rfl
  rw [hsum_sharp] at hsh
  have hbig : k ≤ (M - 1).choose (k - 1) := by
    have hk1 : k = (k - 1) + 1 := by omega
    calc k = ((k - 1) + 1).choose (k - 1) := by
          rw [Nat.choose_succ_self_right]; omega
      _ = k.choose (k - 1) := by rw [← hk1]
      _ ≤ (M - 1).choose (k - 1) := Nat.choose_le_choose (k - 1) (by omega)
  have hpow_ge : 2 ^ (1 + (M - 1).choose k) + (k - 1) ≤ 2 ^ (M.choose k) := by
    rw [hpas_M, pow_add, pow_add, pow_one]
    have h2a : 1 ≤ 2 ^ ((M - 1).choose k) := Nat.one_le_pow _ _ (by norm_num)
    have h2b : k + 1 ≤ 2 ^ ((M - 1).choose (k - 1)) :=
      calc k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self (n := k)
        _ ≤ 2 ^ ((M - 1).choose (k - 1)) := Nat.pow_le_pow_right (by norm_num) hbig
    calc 2 * 2 ^ ((M - 1).choose k) + (k - 1)
        ≤ 2 * 2 ^ ((M - 1).choose k) + 2 ^ ((M - 1).choose k) * (k - 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_left _ h2a) _
      _ = 2 ^ ((M - 1).choose k) * (2 + (k - 1)) := by ring
      _ = 2 ^ ((M - 1).choose k) * (k + 1) := by rw [show 2 + (k - 1) = k + 1 by omega]
      _ ≤ 2 ^ ((M - 1).choose k) * 2 ^ ((M - 1).choose (k - 1)) := Nat.mul_le_mul_left _ h2b
  calc erdosRadoThresh k M M
      = erdosRadoThresh k M (M - (k - 1) + (k - 1)) := by rw [← hM_eq]
    _ = erdosRadoThresh k M (M - (k - 1)) + (k - 1) := hhead (k - 1) le_rfl
    _ ≤ 2 ^ (1 + (M - 1).choose k) + (k - 1) := Nat.add_le_add_right hsh _
    _ ≤ 2 ^ (M.choose k) := hpow_ge

private lemma le_hypergraphRamsey {k s t : ℕ} (hk : 2 ≤ k) (hs : k ≤ s) (ht : k ≤ t) :
    min s t ≤ hypergraphRamsey k s t := by
  by_contra hlt
  push Not at hlt
  set N := hypergraphRamsey k s t
  have hR := isHypergraphRamsey_hypergraphRamsey (s := s) (t := t) hk (by omega) (by omega)
  rcases hR (fun _ => true) with ⟨S, _, hSc, _⟩ | ⟨T, _, hTc, _⟩
  · have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin N)
    omega
  · have := (Finset.card_le_univ T).trans_eq (Fintype.card_fin N)
    omega

/-- **Theorem 3.9 (Erdős–Rado stepping-up bound, `k ≥ 3`)**: For `k ≥ 3` and `s, t ≥ k + 1`,
`r_k(s, t) ≤ 2 ^ ((r_{k - 1}(s - 1, t - 1)).choose (k - 1))`. -/
theorem hypergraphRamsey_le_two_pow {k s t : ℕ} (hk : 3 ≤ k) (hs : k + 1 ≤ s) (ht : k + 1 ≤ t) :
    hypergraphRamsey k s t ≤
      2 ^ ((hypergraphRamsey (k - 1) (s - 1) (t - 1)).choose (k - 1)) := by
  set k' := k - 1
  have hk' : 2 ≤ k' := by omega
  have hkk : k = k' + 1 := by omega
  set M := hypergraphRamsey k' (s - 1) (t - 1)
  have hM_ramsey : IsHypergraphRamsey k' (s - 1) (t - 1) M :=
    isHypergraphRamsey_hypergraphRamsey hk' (by omega) (by omega)
  have hM_ge : k' + 1 ≤ M := by
    have hmin := le_hypergraphRamsey (k := k') (s := s - 1) (t := t - 1) hk' (by omega) (by omega)
    omega
  have hR : IsHypergraphRamsey k s t (erdosRadoThresh k' M M) := by
    rw [hkk]
    exact isHypergraphRamsey_succ hk' (by omega) (by omega) hM_ramsey
  exact (hypergraphRamsey_le_of_isHypergraphRamsey hR).trans (erdosRadoThresh_le_two_pow hk' hM_ge)

/-! ### Lemma 3.6: Embedding a growing symmetric restriction into any non-degenerate function -/

/-- Required size of `S_t` to extract a symmetric restriction of size `m` via steps `t+1, ..., m`.
-/
noncomputable def symChainSize (m : ℕ) : ℕ → ℕ
  | 0 => m
  | d + 1 => hypergraphRamsey (m - d) (symChainSize m d) (symChainSize m d)

lemma symChainSize_pos (m d : ℕ) (hm : 1 ≤ m) (hd : d ≤ m - 1) :
    1 ≤ symChainSize m d := by
  induction d with
  | zero => exact hm
  | succ d ih =>
    have hih := ih (by omega)
    have hk : 2 ≤ m - d := by omega
    by_contra h0
    have hzero : symChainSize m (d + 1) = 0 := by omega
    have hR := isHypergraphRamsey_hypergraphRamsey hk hih hih
    change IsHypergraphRamsey (m - d) (symChainSize m d) (symChainSize m d)
      (symChainSize m (d + 1)) at hR
    rw [hzero] at hR
    rcases hR (fun _ => true) with ⟨S, _, hSc, _⟩ | ⟨T, _, hTc, _⟩
    · have := (Finset.card_le_univ S).trans_eq (Fintype.card_fin 0); omega
    · have := (Finset.card_le_univ T).trans_eq (Fintype.card_fin 0); omega

/-- Given `S₀` of size `≥ symChainSize m (m - 1)` (`m ≥ 1`), extract `T ⊆ S₀` of size `m` such
that `f` is constant on `{flipSet x̃ E | E ⊆ T, #E = k}` for every `2 ≤ k ≤ m`. -/
private lemma exists_homog_subset {n m : ℕ} (hm : 1 ≤ m) (f : BooleanFunction n)
    (x₀ : BitString n) :
    ∀ d : ℕ, d ≤ m - 1 →
      ∀ (S : Finset (Fin n)), symChainSize m d ≤ S.card →
        ∃ T ⊆ S, T.card = m ∧
          ∀ k, m - d < k → k ≤ m →
            ∃ b : Bool, ∀ E ⊆ T, E.card = k → f (flipSet x₀ E) = b := by
  intro d
  induction d with
  | zero =>
    intro _ S hS
    obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hS
    exact ⟨T, hTS, hTc, fun k hgt hle => by omega⟩
  | succ d ih =>
    intro hd S hS
    have hk : 2 ≤ m - d := by omega
    have hpos := symChainSize_pos m d hm (by omega)
    have hR := isHypergraphRamsey_hypergraphRamsey hk hpos hpos
    change IsHypergraphRamsey (m - d) (symChainSize m d) (symChainSize m d)
      (symChainSize m (d + 1)) at hR
    rcases isHypergraphRamsey_transfer hR hS (fun E => f (flipSet x₀ E)) with
      ⟨S', hS'S, hS'c, hS'm⟩ | ⟨S', hS'S, hS'c, hS'm⟩
    · obtain ⟨T, hTS', hTc, hThom⟩ := ih (by omega) S' (by omega)
      refine ⟨T, hTS'.trans hS'S, hTc, fun k hgt hle => ?_⟩
      by_cases hkeq : k = m - d
      · subst hkeq
        exact ⟨true, fun E hET hEc => hS'm E (hET.trans hTS') hEc⟩
      · exact hThom k (by omega) hle
    · obtain ⟨T, hTS', hTc, hThom⟩ := ih (by omega) S' (by omega)
      refine ⟨T, hTS'.trans hS'S, hTc, fun k hgt hle => ?_⟩
      by_cases hkeq : k = m - d
      · subst hkeq
        exact ⟨false, fun E hET hEc => hS'm E (hET.trans hTS') hEc⟩
      · exact hThom k (by omega) hle

/-- Input-size threshold guaranteeing a non-trivial symmetric restriction of size `m`. -/
noncomputable def symEmbedThresh : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | m + 2 => max (symEmbedThresh (m + 1) + 1) (2 ^ (6 * symChainSize (m + 2) (m + 1)))

lemma symEmbedThresh_strictMono : StrictMono symEmbedThresh := by
  refine strictMono_nat_of_lt_succ fun m => ?_
  cases m with
  | zero => simp [symEmbedThresh]
  | succ m =>
    simp only [symEmbedThresh]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

/-- Monotone diverging rate function `r(n)` for Lemma 3.6. -/
noncomputable def symEmbedRate (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun m => symEmbedThresh m ≤ n)).sup id

lemma symEmbedRate_mono : Monotone symEmbedRate := by
  intro a b hab
  unfold symEmbedRate
  refine Finset.sup_mono ?_
  intro m hm
  obtain ⟨hmr, hmt⟩ := Finset.mem_filter.mp hm
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hmt.trans hab⟩
  have := Finset.mem_range.mp hmr
  omega

lemma symEmbedRate_tendsto_atTop : Tendsto symEmbedRate atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨max M (symEmbedThresh M), fun n hn => ?_⟩
  have hMn : M ≤ n := (le_max_left _ _).trans hn
  have hMt : symEmbedThresh M ≤ n := (le_max_right _ _).trans hn
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hMt⟩)

lemma symEmbedThresh_symEmbedRate_le (n : ℕ) : symEmbedThresh (symEmbedRate n) ≤ n := by
  unfold symEmbedRate
  set F := (Finset.range (n + 1)).filter (fun m => symEmbedThresh m ≤ n)
  have h0 : 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n), by
    simp [symEmbedThresh]⟩
  have hne : F.Nonempty := ⟨0, h0⟩
  have hmem : F.sup id ∈ F := by
    have heq : F.sup id = F.max' hne := by
      refine le_antisymm (Finset.sup_le fun x hx => Finset.le_max' F x hx)
        (Finset.le_sup (f := id) (Finset.max'_mem F hne))
    rw [heq]
    exact Finset.max'_mem F hne
  exact (Finset.mem_filter.mp hmem).2

/-- Extracting a non-trivial symmetric restriction of size `m` whenever `n ≥ symEmbedThresh m`. -/
theorem exists_symmetric_restriction_of_thresh {n m : ℕ} (hm : 1 ≤ m)
    (hn : symEmbedThresh m ≤ n) (f : BooleanFunction n) (hf : IsNonDegenerate f) :
    ∃ (S : Finset (Fin n)) (σ : {i : Fin n // i ∉ S} → Bool),
      S.card = m ∧ IsSymmetric (restrictFun f S σ) ∧ IsNonTrivial (restrictFun f S σ) := by
  by_cases hm1 : m = 1
  · subst hm1
    have hn1 : 1 ≤ n := by simpa [symEmbedThresh] using hn
    let i₀ : Fin n := ⟨0, by omega⟩
    obtain ⟨x₀, hx₀⟩ := hf i₀
    let S : Finset (Fin n) := {i₀}
    let σ : {i : Fin n // i ∉ S} → Bool := fun i => x₀ i.1
    refine ⟨S, σ, Finset.card_singleton i₀, ?_, ?_⟩
    · intro y₁ y₂ hwt
      have hy : y₁ = y₂ := by
        funext j
        have hj0 : j = ⟨0, by simp [S]⟩ := Fin.ext (by have := j.2; simp [S] at this; omega)
        subst hj0
        have h1 : weight y₁ = (y₁ ⟨0, by simp [S]⟩).toNat := by
          rw [weight_eq_sum_toNat]
          rw [Finset.sum_eq_single ⟨0, by simp [S]⟩]
          · intro b _ hb; exact absurd (Fin.ext (by have := b.2; simp [S] at this; omega)) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : weight y₂ = (y₂ ⟨0, by simp [S]⟩).toNat := by
          rw [weight_eq_sum_toNat]
          rw [Finset.sum_eq_single ⟨0, by simp [S]⟩]
          · intro b _ hb; exact absurd (Fin.ext (by have := b.2; simp [S] at this; omega)) hb
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [h1, h2] at hwt
        cases hy1 : y₁ ⟨0, by simp [S]⟩ <;> cases hy2 : y₂ ⟨0, by simp [S]⟩ <;> simp_all
      rw [hy]
    · let y₀ : BitString S.card := fun _ => x₀ i₀
      let y₁ : BitString S.card := fun _ => !x₀ i₀
      have he0 : extendRestriction S σ y₀ = x₀ := by
        funext i
        by_cases hi : i ∈ S
        · rw [extendRestriction_of_mem S σ y₀ hi]
          have hi0 : i = i₀ := Finset.mem_singleton.mp hi
          subst hi0; rfl
        · rw [extendRestriction_of_notMem S σ y₀ hi]
      have he1 : extendRestriction S σ y₁ = Function.update x₀ i₀ (!x₀ i₀) := by
        funext i
        by_cases hi : i ∈ S
        · rw [extendRestriction_of_mem S σ y₁ hi]
          have hi0 : i = i₀ := Finset.mem_singleton.mp hi
          subst hi0; simp [y₁]
        · rw [extendRestriction_of_notMem S σ y₁ hi]
          have hne : i ≠ i₀ := fun h => hi (Finset.mem_singleton.mpr h)
          simp [σ, Function.update_of_ne hne]
      exact ⟨y₁, y₀, by simpa [restrictFun_apply, isSensitiveCoord_iff, he0, he1] using hx₀⟩
  · have hm2 : 2 ≤ m := by omega
    have hpow_le : 2 ^ (6 * symChainSize m (m - 1)) ≤ n := by
      have hm_eq : m = (m - 2) + 2 := by omega
      rw [hm_eq] at hn ⊢
      simpa [symEmbedThresh] using (le_max_right _ _).trans hn
    have hclog : 6 * symChainSize m (m - 1) ≤ Nat.clog 2 n := by
      have h1 : 6 * symChainSize m (m - 1) = Nat.clog 2 (2 ^ (6 * symChainSize m (m - 1))) := by
        rw [Nat.clog_pow _ _ (by norm_num)]
      rw [h1]
      exact Nat.clog_mono_right 2 hpow_le
    have hsens : 2 * symChainSize m (m - 1) ≤ sensitivity f := by
      have h := clog_le_three_mul_sensitivity_of_depends_on_all f hf
      omega
    -- Pick `x₀` attaining `sensitivity f`
    have hex_x : ∃ x₀ : BitString n, sensitivityAt f x₀ = sensitivity f := by
      have hne : (Finset.univ : Finset (BitString n)).Nonempty := Finset.univ_nonempty
      obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup Finset.univ hne (sensitivityAt f)
      exact ⟨x₀, hx₀.symm⟩
    obtain ⟨x₀, hx₀_sens⟩ := hex_x
    let sens := sensitiveCoords f x₀
    let S_true := sens.filter (fun i => x₀ i = true)
    let S_false := sens.filter (fun i => x₀ i = false)
    have hpart : S_true.card + S_false.card = sens.card := by
      have hdisj : Disjoint S_true S_false :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 => by simp_all
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1; ext i; simp only [S_true, S_false, Finset.mem_union, Finset.mem_filter]
      cases x₀ i <;> simp
    have hsens_card : 2 * symChainSize m (m - 1) ≤ sens.card := by
      change 2 * symChainSize m (m - 1) ≤ sensitivityAt f x₀
      omega
    have hconst_half : ∃ (S₀ : Finset (Fin n)) (b₀ : Bool),
        S₀ ⊆ sens ∧ symChainSize m (m - 1) ≤ S₀.card ∧ ∀ i ∈ S₀, x₀ i = b₀ := by
      by_cases hT : symChainSize m (m - 1) ≤ S_true.card
      · exact ⟨S_true, true, Finset.filter_subset _ _, hT, fun i hi => (Finset.mem_filter.mp hi).2⟩
      · exact ⟨S_false, false, Finset.filter_subset _ _, by omega,
          fun i hi => (Finset.mem_filter.mp hi).2⟩
    obtain ⟨S₀, b₀, hS₀_sub, hS₀_card, hS₀_val⟩ := hconst_half
    obtain ⟨T, hTS₀, hTc, hThom⟩ := exists_homog_subset hm f x₀ (m - 1) le_rfl S₀ hS₀_card
    have hT_sub : T ⊆ sens := hTS₀.trans hS₀_sub
    have hT_val : ∀ i ∈ T, x₀ i = b₀ := fun i hi => hS₀_val i (hTS₀ hi)
    -- `f` is constant on `{flipSet x₀ E | E ⊆ T, #E = k}` for ALL `0 ≤ k ≤ m`
    have hhom_all : ∀ k ≤ m, ∃ b : Bool, ∀ E ⊆ T, E.card = k → f (flipSet x₀ E) = b := by
      intro k hkm
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨f x₀, fun E _ hEc => ?_⟩
        rw [Finset.card_eq_zero.mp hEc, flipSet_empty]
      · by_cases hk1 : k = 1
        · subst hk1
          refine ⟨!f x₀, fun E hET hEc => ?_⟩
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hEc
          have hiT : i ∈ T := hET (Finset.mem_singleton_self i)
          have hsens_i : IsSensitiveCoord f x₀ i := mem_sensitiveCoords.mp (hT_sub hiT)
          rw [flipSet_singleton]
          cases hfx : f x₀ <;>
            cases hfy : f (Function.update x₀ i (!x₀ i)) <;>
            simp_all [isSensitiveCoord_iff]
        · exact hThom k (by omega) hkm
    let σ : {i : Fin n // i ∉ T} → Bool := fun i => x₀ i.1
    refine ⟨T, σ, hTc, ?_, ?_⟩
    · -- Symmetry of `restrictFun f T σ`
      intro y₁ y₂ hwt
      let E₁ : Finset (Fin n) := T.filter (fun i => extendRestriction T σ y₁ i ≠ x₀ i)
      let E₂ : Finset (Fin n) := T.filter (fun i => extendRestriction T σ y₂ i ≠ x₀ i)
      have hext_flip : ∀ (y : BitString T.card),
          extendRestriction T σ y =
            flipSet x₀ (T.filter (fun i => extendRestriction T σ y i ≠ x₀ i)) := by
        intro y
        funext i
        rw [flipSet_apply]
        by_cases hi : i ∈ T
        · by_cases hne : extendRestriction T σ y i ≠ x₀ i
          · have hmem : i ∈ T.filter (fun i => extendRestriction T σ y i ≠ x₀ i) :=
              Finset.mem_filter.mpr ⟨hi, hne⟩
            simp only [hmem, ↓reduceIte]
            cases h1 : extendRestriction T σ y i <;> cases h2 : x₀ i <;> simp_all
          · push Not at hne
            simp [hi, hne]
        · simp [extendRestriction_of_notMem T σ y hi, hi, σ]
      have hcard_E : ∀ (y : BitString T.card),
          (T.filter (fun i => extendRestriction T σ y i ≠ x₀ i)).card =
            if b₀ then T.card - weight y else weight y := by
        intro y
        let eIso : Fin T.card ≃o T := T.orderIsoOfFin rfl
        have hbij : (T.filter (fun i => extendRestriction T σ y i ≠ x₀ i)).card =
            ({j : Fin T.card | y j ≠ b₀} : Finset (Fin T.card)).card := by
          refine Finset.card_nbij (fun i => if hi : i ∈ T then eIso.symm ⟨i, hi⟩ else ⟨0, by omega⟩)
            ?_ ?_ ?_
          · intro i hi
            obtain ⟨hiT, hne⟩ := Finset.mem_filter.mp hi
            simp only [hiT, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hT_val i hiT, extendRestriction_of_mem T σ y hiT] at hne
            exact hne
          · intro a ha b hb hab
            have haT : a ∈ T := (Finset.mem_filter.mp ha).1
            have hbT : b ∈ T := (Finset.mem_filter.mp hb).1
            simp only [haT, hbT, ↓reduceDIte] at hab
            have := eIso.symm.injective hab
            exact congrArg Subtype.val this
          · intro j hj
            have hjne : y j ≠ b₀ := (Finset.mem_filter.mp hj).2
            refine ⟨(eIso j).1, ?_, ?_⟩
            · have hiT : (eIso j).1 ∈ T := (eIso j).2
              refine Finset.mem_filter.mpr ⟨hiT, ?_⟩
              rw [hT_val _ hiT, extendRestriction_of_mem T σ y hiT]
              have hback : (T.orderIsoOfFin rfl).symm ⟨(eIso j).1, hiT⟩ = j :=
                eIso.symm_apply_apply j
              rwa [hback]
            · have hiT : (eIso j).1 ∈ T := (eIso j).2
              simp [hiT]
        rw [hbij]
        cases b₀
        · simp only [Bool.false_eq_true, ↓reduceIte, weight]
          congr 1; ext j; cases y j <;> simp
        · simp only [↓reduceIte]
          have hcomp : ({j : Fin T.card | y j ≠ true} : Finset (Fin T.card)) =
              ({j : Fin T.card | y j = false} : Finset (Fin T.card)) := by
            ext j; cases y j <;> simp
          rw [hcomp, card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin]
      have hE1_card : E₁.card = E₂.card := by
        rw [hcard_E y₁, hcard_E y₂, hwt]
      have hE1_le : E₁.card ≤ m := hTc ▸ Finset.card_le_card (Finset.filter_subset _ _)
      obtain ⟨b, hb⟩ := hhom_all E₁.card hE1_le
      rw [restrictFun_apply, restrictFun_apply, hext_flip y₁, hext_flip y₂,
        hb E₁ (Finset.filter_subset _ _) rfl, hb E₂ (Finset.filter_subset _ _) hE1_card.symm]
    · -- Non-triviality of `restrictFun f T σ`
      let eIso : Fin T.card ≃o T := T.orderIsoOfFin rfl
      let j₀ : Fin T.card := ⟨0, by omega⟩
      let i₀ : Fin n := (eIso j₀).1
      have hi₀T : i₀ ∈ T := (eIso j₀).2
      let y₀ : BitString T.card := fun _ => b₀
      let y₁ : BitString T.card := Function.update y₀ j₀ (!b₀)
      have he0 : extendRestriction T σ y₀ = x₀ := by
        funext i
        by_cases hi : i ∈ T
        · rw [extendRestriction_of_mem T σ y₀ hi]
          exact (hT_val i hi).symm
        · rw [extendRestriction_of_notMem T σ y₀ hi]
      have he1 : extendRestriction T σ y₁ = Function.update x₀ i₀ (!x₀ i₀) := by
        funext i
        by_cases hi : i ∈ T
        · rw [extendRestriction_of_mem T σ y₁ hi]
          by_cases hii : i = i₀
          · subst hii
            have hsym : eIso.symm ⟨i₀, hi⟩ = j₀ := eIso.symm_apply_apply j₀
            change y₁ (eIso.symm ⟨i₀, hi⟩) = _
            rw [hsym, hT_val i₀ hi]
            simp [y₁]
          · have hne : eIso.symm ⟨i, hi⟩ ≠ j₀ := by
              intro heq
              apply hii
              have h1 := congrArg (fun j => (eIso j).1) heq
              simpa [i₀] using h1
            change y₁ (eIso.symm ⟨i, hi⟩) = _
            dsimp only [y₁]
            rw [Function.update_of_ne hii, Function.update_of_ne hne]
            exact (hT_val i hi).symm
        · rw [extendRestriction_of_notMem T σ y₁ hi]
          have hii : i ≠ i₀ := fun h => hi (h ▸ hi₀T)
          simp [σ, Function.update_of_ne hii]
      have hsens_i₀ : IsSensitiveCoord f x₀ i₀ := mem_sensitiveCoords.mp (hT_sub hi₀T)
      exact ⟨y₁, y₀, by simpa [restrictFun_apply, isSensitiveCoord_iff, he0, he1] using hsens_i₀⟩

/-- **Lemma 3.6**: There exists a monotone function `r : ℕ → ℕ` with `r(n) → ∞` such that every
non-degenerate Boolean function `f` on `n ≥ 1` bits admits a restriction `f|_σ` on `≥ r(n)` bits
that is symmetric and non-trivial. -/
theorem lemma_3_6 :
    ∃ r : ℕ → ℕ, Monotone r ∧ Tendsto r atTop atTop ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (f : BooleanFunction n), IsNonDegenerate f →
        ∃ (S : Finset (Fin n)) (σ : {i : Fin n // i ∉ S} → Bool),
          r n ≤ S.card ∧ IsSymmetric (restrictFun f S σ) ∧ IsNonTrivial (restrictFun f S σ) := by
  refine ⟨symEmbedRate, symEmbedRate_mono, symEmbedRate_tendsto_atTop, fun n hn f hf => ?_⟩
  have hr1 : 1 ≤ symEmbedRate n :=
    Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
      simpa [symEmbedThresh] using hn⟩)
  obtain ⟨S, σ, hSc, hsym, hnt⟩ :=
    exists_symmetric_restriction_of_thresh hr1 (symEmbedThresh_symEmbedRate_le n) f hf
  exact ⟨S, σ, hSc.ge, hsym, hnt⟩

/-! ### Theorem 1.4: Tight lower bound for non-degenerate Boolean functions over `ZMod (p ^ k)` -/

/-- **Theorem 1.4**: For any prime `p` and positive integer `k`, there exists `N₀` such that every
non-degenerate Boolean function `f` on `n ≥ N₀` bits satisfies `deg_{p ^ k}(f) ≥ (p - 1) * k`. -/
theorem theorem_1_4 {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n → ∀ (f : BooleanFunction n), IsNonDegenerate f →
      (p - 1) * k ≤ modDegree (p ^ k) f := by
  set M := max 1 (symPrimePowThreshold p k)
  refine ⟨symEmbedThresh M, fun n hn f hf => ?_⟩
  obtain ⟨S, σ, hSc, hsym, hnt⟩ :=
    exists_symmetric_restriction_of_thresh (le_max_left 1 _) hn f hf
  have hlow := theorem_1_3 hp hk hsym hnt (hSc ▸ le_max_right 1 _)
  exact hlow.trans (modDegree_restrictFun_le (p ^ k) f S σ)

/-- **Tightness of Theorem 1.4**: For every prime `p`, `k ≥ 1`, and `n ≥ (p - 1) * k`,
`MOD_n^{0, p}` is a non-degenerate Boolean function with `deg_{p ^ k}(MOD_n^{0, p}) =
(p - 1) * k`. -/
theorem theorem_1_4_tight {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) (hn : (p - 1) * k ≤ n) :
    IsNonDegenerate (modFun n 0 p) ∧ modDegree (p ^ k) (modFun n 0 p) = (p - 1) * k := by
  refine ⟨fun i => ?_, (theorem_1_3_tight hp hk hn).2.2⟩
  refine ⟨fun _ => false, ?_⟩
  have h0 : weight (fun _ : Fin n => false) = 0 := by simp [weight]
  have h1 : weight (Function.update (fun _ : Fin n => false) i true) = 1 := by
    rw [weight]
    have heq : ({j : Fin n | Function.update (fun _ : Fin n => false) i true j = true} :
        Finset (Fin n)) = {i} := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [heq, Finset.card_singleton]
  simp only [isSensitiveCoord_iff, modFun_apply, Bool.not_false, h0, h1, Nat.zero_mod,
    Nat.mod_eq_of_lt hp.one_lt]
  decide

end Papers.lipics_icalp_2020_100
