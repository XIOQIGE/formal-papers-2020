module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bravyi, Alexander Kliesch, Robert
   Koenig, Eugene Tang, "Hybrid quantum-classical algorithms for approximate graph coloring",
   arXiv:2011.13420, https://arxiv.org/abs/2011.13420, DOI:
   https://doi.org/10.22331/q-2022-03-30-678. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_13420.TreeUnrolling
public import Papers.arxiv_2011_13420.SwitchingBounds
public import Papers.arxiv_2011_13420.BipartiteTransfer
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Positivity

/-!
# Tree-Like $p$-Local Neighborhoods in Random $d$-Regular and Bipartite Graphs (Lemma 3.2)

Self-contained proof of Lemma 3.2 (`lem:tree`, `main.tex:553-567`) under standard Lean axioms:

- Unconditional configuration-model cycle expectation bounds
  `expect_pairingCycleCount_le` (`≤ 2 * (d - 1)^ℓ`) and
  `expect_bipPairingCycleCount_le` (`≤ 2 * (d - 1)^(2t)`), with odd-cycle vanishing in bipartite
  graphs (`rootedCycleCount_fixedBip_odd_eq_zero`).
- Explicit and asymptotic Lemma 3.2 bounds for both `\mathcal{G}_{n,d}`
  (`expect_nonTreeEdgeCount_regular_le`, `prob_not_isTTypical_regular_le`, `lem_tree_regular`) and
  `\mathcal{G}^{bi}_{2m,d}` (`expect_nonTreeEdgeCount_bipartite_le`,
  `prob_not_isTTypical_bipartite_le`, `lem_tree_bipartite`).
-/

public section

namespace Papers.arxiv_2011_13420

open SimpleGraph
open scoped BigOperators

/-! ### Configuration-Model Cycle Expectation Bounds (Regular and Bipartite) -/

private theorem prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    (∏ i ∈ s, f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s)
    have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : (∏ i ∈ s, f i) ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    calc f a * ∏ i ∈ s, f i ≤ 1 * 1 := mul_le_mul ha1 hs1 hs0 (by norm_num)
      _ = 1 := one_mul 1

/-- Cardinality of injective tuples `Fin ℓ → Fin n` equals `∏ j ∈ range ℓ, (n - j)`. -/
theorem card_inj_fin (n : ℕ) : ∀ ℓ : ℕ,
    (Finset.univ.filter fun c : Fin ℓ → Fin n ↦ Function.Injective c).card =
      ∏ j ∈ Finset.range ℓ, (n - j)
  | 0 => by
    have h1 : (Finset.univ.filter fun c : Fin 0 → Fin n ↦ Function.Injective c) = Finset.univ := by
      ext c; simp [Function.Injective]
    rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero,
      Finset.prod_range_zero]
  | ℓ + 1 => by
    classical
    have hih := card_inj_fin n ℓ
    let Inj (k : ℕ) := { c : Fin k → Fin n // Function.Injective c }
    have hsub : ∀ k, (Finset.univ.filter fun c : Fin k → Fin n ↦ Function.Injective c).card =
        Fintype.card (Inj k) := fun k ↦ (Fintype.card_subtype _).symm
    rw [hsub (ℓ + 1), Finset.prod_range_succ, ← hih, hsub ℓ]
    let e : Inj (ℓ + 1) ≃ Σ c : Inj ℓ, { y : Fin n // y ∉ Finset.univ.image c.1 } :=
      { toFun := fun ⟨c, hc⟩ ↦
          ⟨⟨fun i ↦ c i.castSucc, fun i j h ↦ Fin.castSucc_injective _ (hc h)⟩,
           ⟨c (Fin.last ℓ), fun hmem ↦ by
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
              have heq := hc hi
              have hval := congrArg Fin.val heq
              dsimp at hval; omega⟩⟩
        invFun := fun ⟨⟨c, hc⟩, ⟨y, hy⟩⟩ ↦
          ⟨Fin.snoc c y, fun i j h ↦ by
            refine Fin.lastCases (fun j h ↦ ?_) (fun i' j h ↦ ?_) i j h
            · refine Fin.lastCases (fun _ ↦ rfl) (fun j' h' ↦ ?_) j h
              simp only [Fin.snoc_last, Fin.snoc_castSucc] at h'
              exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_univ j', h'.symm⟩) hy
            · refine Fin.lastCases (fun h' ↦ ?_) (fun j' h' ↦ ?_) j h
              · simp only [Fin.snoc_last, Fin.snoc_castSucc] at h'
                exact absurd (Finset.mem_image.mpr ⟨i', Finset.mem_univ i', h'⟩) hy
              · simp only [Fin.snoc_castSucc] at h'
                exact congrArg Fin.castSucc (hc h')⟩
        left_inv := fun ⟨c, _⟩ ↦ by
          apply Subtype.ext; ext i
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp
        right_inv := fun ⟨⟨c, _⟩, ⟨y, _⟩⟩ ↦ by
          refine Sigma.ext (Subtype.ext (funext fun i ↦ by simp)) ?_
          refine (Subtype.heq_iff_coe_eq (fun z ↦ ?_)).mpr (by simp)
          simp }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfiber : ∀ c : Inj ℓ,
        Fintype.card { y : Fin n // y ∉ Finset.univ.image c.1 } = n - ℓ := by
      intro ⟨c, hc⟩
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
        Finset.card_image_of_injective _ hc, Finset.card_univ, Fintype.card_fin]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Cardinality of pairs `(a, b) : (Fin ℓ → Fin d) × (Fin ℓ → Fin d)` with
`∀ i, a i ≠ b (cycPrev i)` equals `(d * (d - 1)) ^ ℓ`. -/
private theorem card_stub_pairs_ne (d ℓ : ℕ) :
    (Finset.univ.filter fun ab : (Fin ℓ → Fin d) × (Fin ℓ → Fin d) ↦
      ∀ i : Fin ℓ, ab.1 i ≠ ab.2 (cycPrev i)).card = (d * (d - 1)) ^ ℓ := by
  classical
  let Sub := { ab : (Fin ℓ → Fin d) × (Fin ℓ → Fin d) // ∀ i : Fin ℓ, ab.1 i ≠ ab.2 (cycPrev i) }
  rw [(Fintype.card_subtype _).symm]
  let e : Sub ≃ (Fin ℓ → { p : Fin d × Fin d // p.1 ≠ p.2 }) :=
    { toFun := fun ⟨⟨a, b⟩, hab⟩ i ↦ ⟨(a i, b (cycPrev i)), hab i⟩
      invFun := fun f ↦
        ⟨(fun i ↦ (f i).1.1, fun i ↦ (f (cycNext i)).1.2), fun i ↦ by
          dsimp only; rw [cycNext_cycPrev]; exact (f i).2⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ ↦ by
        apply Subtype.ext; apply Prod.ext
        · funext i; rfl
        · funext i; dsimp only; rw [cycPrev_cycNext]
      right_inv := fun f ↦ by
        funext i; apply Subtype.ext; apply Prod.ext
        · rfl
        · dsimp only; rw [cycNext_cycPrev] }
  rw [Fintype.card_congr e, Fintype.card_pi]
  have hpair : Fintype.card { p : Fin d × Fin d // p.1 ≠ p.2 } = d * (d - 1) := by
    let e2 : { p : Fin d × Fin d // p.1 ≠ p.2 } ≃ Σ x : Fin d, { y : Fin d // y ≠ x } :=
      { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, h.symm⟩⟩
        invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨(x, y), h.symm⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    rw [Fintype.card_congr e2, Fintype.card_sigma]
    have hne : ∀ x : Fin d, Fintype.card { y : Fin d // y ≠ x } = d - 1 := by
      intro x
      rw [Fintype.card_subtype]
      have hf : (Finset.univ.filter fun y : Fin d ↦ y ≠ x) = Finset.univ.erase x := by
        ext y; simp
      rw [hf, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
    simp_rw [hne, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  simp_rw [hpair, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Number of stub-labeled rooted simple cycles of length `ℓ` in a pairing `P : RegularPairing n d`:
counts tuples `(c, a, b)` with `c` injective, `a i ≠ b (cycPrev i)`, and
`P.1 (c i, a i) = (c (cycNext i), b i)` for all `i : Fin ℓ`. -/
noncomputable def pairingCycleCount {n d : ℕ} (P : RegularPairing n d) (ℓ : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun cab :
      (Fin ℓ → Fin n) × (Fin ℓ → Fin d) × (Fin ℓ → Fin d) ↦
    Function.Injective cab.1 ∧
    (∀ i : Fin ℓ, cab.2.1 i ≠ cab.2.2 (cycPrev i)) ∧
    (∀ i : Fin ℓ, P.1 (cab.1 i, cab.2.1 i) = (cab.1 (cycNext i), cab.2.2 i))).card

/-- For every simple pairing `P` and `3 ≤ ℓ`, `rootedCycleCount (pairingGraph P hP) ℓ ≤
pairingCycleCount P ℓ`. -/
theorem rootedCycleCount_le_pairingCycleCount {n d : ℕ} (P : RegularPairing n d)
    (hP : IsSimplePairing P) {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    rootedCycleCount (pairingGraph P hP) ℓ ≤ pairingCycleCount P ℓ := by
  classical
  rw [rootedCycleCount_eq]
  unfold pairingCycleCount
  set S := Finset.univ.filter fun c : Fin ℓ → Fin n ↦ IsRootedCycle (pairingGraph P hP) ℓ c
  set T := Finset.univ.filter fun cab :
      (Fin ℓ → Fin n) × (Fin ℓ → Fin d) × (Fin ℓ → Fin d) ↦
    Function.Injective cab.1 ∧
    (∀ i : Fin ℓ, cab.2.1 i ≠ cab.2.2 (cycPrev i)) ∧
    (∀ i : Fin ℓ, P.1 (cab.1 i, cab.2.1 i) = (cab.1 (cycNext i), cab.2.2 i))
  have hf_exists : ∀ c ∈ S, ∃ ab : (Fin ℓ → Fin d) × (Fin ℓ → Fin d), (c, ab) ∈ T := by
    intro c hc
    have hrc := (isRootedCycle_iff _ _ _).mp (Finset.mem_filter.mp hc).2
    have hex : ∀ i : Fin ℓ, ∃ a : Fin d, (P.1 (c i, a)).1 = c (cycNext i) :=
      fun i ↦ (pairingGraph_adj P hP _ _).mp (hrc.2 i)
    let a : Fin ℓ → Fin d := fun i ↦ Classical.choose (hex i)
    have ha : ∀ i : Fin ℓ, (P.1 (c i, a i)).1 = c (cycNext i) :=
      fun i ↦ Classical.choose_spec (hex i)
    let b : Fin ℓ → Fin d := fun i ↦ (P.1 (c i, a i)).2
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc.1, ?_, fun i ↦ ?_⟩⟩
    · intro i heq
      dsimp only at heq
      have hpair : (c i, b (cycPrev i)) = P.1 (c (cycPrev i), a (cycPrev i)) := by
        apply Prod.ext
        · rw [ha (cycPrev i), cycNext_cycPrev]
        · rfl
      have hback : (P.1 (c i, b (cycPrev i))).1 = c (cycPrev i) := by
        rw [hpair, P.2.1]
      rw [← heq, ha i] at hback
      exact cycNext_ne_cycPrev hℓ i (hrc.1 hback)
    · exact Prod.ext (ha i) rfl
  by_cases hS_empty : S = ∅
  · rw [hS_empty, Finset.card_empty]; exact Nat.zero_le _
  obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS_empty
  let defAB := Classical.choose (hf_exists c₀ hc₀)
  let f : (Fin ℓ → Fin n) → (Fin ℓ → Fin n) × (Fin ℓ → Fin d) × (Fin ℓ → Fin d) := fun c ↦
    if hc : c ∈ S then (c, Classical.choose (hf_exists c hc)) else (c, defAB)
  refine Finset.card_le_card_of_injOn f (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_)
  · have hc' : c ∈ S := Finset.mem_coe.mp hc
    simp only [f, hc', ↓reduceDIte]
    exact Finset.mem_coe.mpr (Classical.choose_spec (hf_exists c hc'))
  · have hc₁' : c₁ ∈ S := Finset.mem_coe.mp hc₁
    have hc₂' : c₂ ∈ S := Finset.mem_coe.mp hc₂
    simp only [f, hc₁', hc₂', ↓reduceDIte] at hEq
    exact congrArg Prod.fst hEq

/-- Unconditional configuration-model bound: for `3 ≤ d`, `3 ≤ ℓ`, `2 ∣ n * d`,
`𝔼_{P ∈ RegularPairing n d}[pairingCycleCount P ℓ] ≤ 2 * (d - 1) ^ ℓ`. -/
theorem expect_pairingCycleCount_le {n d ℓ : ℕ} (hd : 3 ≤ d) (hℓ : 3 ≤ ℓ) (heven : 2 ∣ n * d) :
    uniformExpect (fun P : RegularPairing n d ↦ (pairingCycleCount P ℓ : ℝ)) ≤
      2 * ((d - 1 : ℕ) : ℝ) ^ ℓ := by
  classical
  by_cases hℓn : n < ℓ
  · have hzero : ∀ P : RegularPairing n d, pairingCycleCount P ℓ = 0 := by
      intro P
      unfold pairingCycleCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro cab _ hcab
      have hle := Fintype.card_le_of_injective cab.1 hcab.1
      rw [Fintype.card_fin, Fintype.card_fin] at hle
      omega
    simp only [hzero, Nat.cast_zero, uniformExpect_eq, Finset.sum_const_zero, zero_div]
    positivity
  have hℓ_le_n : ℓ ≤ n := Nat.le_of_not_lt hℓn
  obtain ⟨m, hm⟩ := heven
  have hcardH : Fintype.card (Fin n × Fin d) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm]
  have hℓ_le_m : ℓ ≤ m := by nlinarith
  let Good := Finset.univ.filter fun cab :
      (Fin ℓ → Fin n) × (Fin ℓ → Fin d) × (Fin ℓ → Fin d) ↦
    Function.Injective cab.1 ∧ ∀ i : Fin ℓ, cab.2.1 i ≠ cab.2.2 (cycPrev i)
  have hcard_Good : Good.card = (∏ j ∈ Finset.range ℓ, (n - j)) * (d * (d - 1)) ^ ℓ := by
    have hprod : Good =
        (Finset.univ.filter fun c : Fin ℓ → Fin n ↦ Function.Injective c) ×ˢ
        (Finset.univ.filter fun ab : (Fin ℓ → Fin d) × (Fin ℓ → Fin d) ↦
          ∀ i : Fin ℓ, ab.1 i ≠ ab.2 (cycPrev i)) := by
      ext ⟨c, a, b⟩
      simp [Good]
    rw [hprod, Finset.card_product, card_inj_fin, card_stub_pairs_ne]
  have hprob_cab : ∀ cab ∈ Good,
      uniformProb (fun P : RegularPairing n d ↦
        ∀ i : Fin ℓ, P.1 (cab.1 i, cab.2.1 i) = (cab.1 (cycNext i), cab.2.2 i)) =
      ∏ j ∈ Finset.range ℓ, (1 : ℝ) / ((n * d - 2 * j - 1 : ℕ) : ℝ) := by
    intro ⟨c, a, b⟩ hcab
    rcases (Finset.mem_filter.mp hcab).2 with ⟨hc, hab⟩
    let A : Fin ℓ → Fin n × Fin d := fun i ↦ (c i, a i)
    let B : Fin ℓ → Fin n × Fin d := fun i ↦ (c (cycNext i), b i)
    have hdisj : ∀ i j : Fin ℓ, A i ≠ B j := by
      intro i j h
      have h1 : c i = c (cycNext j) := congrArg Prod.fst h
      have h2 : a i = b j := congrArg Prod.snd h
      have hij : i = cycNext j := hc h1
      have hj : j = cycPrev i := by rw [hij, cycPrev_cycNext]
      exact hab i (h2.trans (congrArg b hj))
    have hAinj : Function.Injective A := fun i j h ↦ hc (congrArg Prod.fst h)
    have hBinj : Function.Injective B :=
      fun i j h ↦ cycNext_injective ℓ (hc (congrArg Prod.fst h))
    have hpr := uniformProb_pairing_prescribed hcardH hℓ_le_m A B hdisj hAinj hBinj
    simpa [A, B, hm] using hpr
  -- Expand expectation by swapping sums over `P` and `cab ∈ Good`.
  have hexp_eq :
      uniformExpect (fun P : RegularPairing n d ↦ (pairingCycleCount P ℓ : ℝ)) =
        (Good.card : ℝ) * ∏ j ∈ Finset.range ℓ, (1 : ℝ) / ((n * d - 2 * j - 1 : ℕ) : ℝ) := by
    rw [uniformExpect_eq]
    have hsum_P : ∀ P : RegularPairing n d,
        (pairingCycleCount P ℓ : ℝ) =
          ∑ cab ∈ Good,
            if ∀ i : Fin ℓ, P.1 (cab.1 i, cab.2.1 i) = (cab.1 (cycNext i), cab.2.2 i)
            then (1 : ℝ) else 0 := by
      intro P
      unfold pairingCycleCount
      have hf : (Finset.univ.filter fun cab :
          (Fin ℓ → Fin n) × (Fin ℓ → Fin d) × (Fin ℓ → Fin d) ↦
          Function.Injective cab.1 ∧
          (∀ i : Fin ℓ, cab.2.1 i ≠ cab.2.2 (cycPrev i)) ∧
          (∀ i : Fin ℓ, P.1 (cab.1 i, cab.2.1 i) = (cab.1 (cycNext i), cab.2.2 i))) =
        Good.filter (fun cab ↦
          ∀ i : Fin ℓ, P.1 (cab.1 i, cab.2.1 i) = (cab.1 (cycNext i), cab.2.2 i)) := by
        ext cab; simp [Good, and_assoc]
      rw [hf, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun cab _ ↦ by split_ifs <;> simp
    simp_rw [hsum_P]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ cab ∈ Good,
        (∑ P : RegularPairing n d,
          if ∀ i : Fin ℓ, P.1 (cab.1 i, cab.2.1 i) = (cab.1 (cycNext i), cab.2.2 i)
          then (1 : ℝ) else 0) / (Fintype.card (RegularPairing n d) : ℝ) =
        ∏ j ∈ Finset.range ℓ, (1 : ℝ) / ((n * d - 2 * j - 1 : ℕ) : ℝ) := by
      intro cab hcab
      rw [Finset.sum_boole (R := ℝ), ← uniformProb_eq]
      exact hprob_cab cab hcab
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hexp_eq, hcard_Good]
  push_cast
  -- Pair `((n - j) * d) / (n * d - 2 * j - 1)`: `≤ 2` at `j = 0`, `≤ 1` for `j ≥ 1` (`d ≥ 3`).
  have hprod_split :
      (∏ j ∈ Finset.range ℓ, ((n - j : ℕ) : ℝ)) * ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ ℓ *
        ∏ j ∈ Finset.range ℓ, (1 : ℝ) / ((n * d - 2 * j - 1 : ℕ) : ℝ) =
      (∏ j ∈ Finset.range ℓ, (((n - j : ℕ) : ℝ) * (d : ℝ)) / ((n * d - 2 * j - 1 : ℕ) : ℝ)) *
        ((d - 1 : ℕ) : ℝ) ^ ℓ := by
    have h1 : (∏ j ∈ Finset.range ℓ, ((n - j : ℕ) : ℝ)) * (∏ _j ∈ Finset.range ℓ, (d : ℝ)) =
        ∏ j ∈ Finset.range ℓ, (((n - j : ℕ) : ℝ) * (d : ℝ)) := by
      rw [Finset.prod_mul_distrib]
    have h2 : (∏ j ∈ Finset.range ℓ, (((n - j : ℕ) : ℝ) * (d : ℝ))) *
        (∏ j ∈ Finset.range ℓ, (1 : ℝ) / ((n * d - 2 * j - 1 : ℕ) : ℝ)) =
        ∏ j ∈ Finset.range ℓ,
          (((n - j : ℕ) : ℝ) * (d : ℝ)) / ((n * d - 2 * j - 1 : ℕ) : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun _ _ ↦ by ring
    calc (∏ j ∈ Finset.range ℓ, ((n - j : ℕ) : ℝ)) * ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ ℓ *
            ∏ j ∈ Finset.range ℓ, (1 : ℝ) / ((n * d - 2 * j - 1 : ℕ) : ℝ)
        = ((∏ j ∈ Finset.range ℓ, ((n - j : ℕ) : ℝ)) * (∏ _j ∈ Finset.range ℓ, (d : ℝ))) *
            (∏ j ∈ Finset.range ℓ, (1 : ℝ) / ((n * d - 2 * j - 1 : ℕ) : ℝ)) *
            ((d - 1 : ℕ) : ℝ) ^ ℓ := by
          rw [mul_pow, Finset.prod_const, Finset.card_range]; ring
      _ = _ := by rw [h1, h2]
  rw [hprod_split]
  have hprod_le2 :
      (∏ j ∈ Finset.range ℓ,
        (((n - j : ℕ) : ℝ) * (d : ℝ)) / ((n * d - 2 * j - 1 : ℕ) : ℝ)) ≤ 2 := by
    have hℓ_pos : 0 < ℓ := by omega
    rw [show ℓ = (ℓ - 1) + 1 by omega, Finset.prod_range_succ']
    have h0 : (((n - 0 : ℕ) : ℝ) * (d : ℝ)) / ((n * d - 2 * 0 - 1 : ℕ) : ℝ) ≤ 2 := by
      have hnd : 2 ≤ n * d := by nlinarith
      have hden_pos : (0 : ℝ) < ((n * d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [Nat.sub_zero, mul_zero]
      rw [div_le_iff₀ hden_pos]
      have hnat : n * d ≤ 2 * (n * d - 1) := by omega
      exact_mod_cast hnat
    have hrest :
        (∏ j ∈ Finset.range (ℓ - 1),
          (((n - (j + 1) : ℕ) : ℝ) * (d : ℝ)) / ((n * d - 2 * (j + 1) - 1 : ℕ) : ℝ)) ≤ 1 := by
      refine prod_le_one_of_nonneg _ _ (fun j _ ↦ by positivity) fun j hj ↦ ?_
      have hj_lt : j + 1 < ℓ := by have := Finset.mem_range.mp hj; omega
      have hden_pos : (0 : ℝ) < ((n * d - 2 * (j + 1) - 1 : ℕ) : ℝ) := by
        apply Nat.cast_pos.mpr
        have : 3 * (j + 1) ≤ n * d := by nlinarith
        omega
      rw [div_le_one hden_pos]
      have hnat : (n - (j + 1)) * d ≤ n * d - 2 * (j + 1) - 1 := by
        rw [Nat.sub_mul]
        have h3 : 2 * (j + 1) + 1 ≤ (j + 1) * d := by nlinarith
        omega
      exact_mod_cast hnat
    calc _ ≤ 1 * 2 := mul_le_mul hrest h0 (by positivity) (by norm_num)
      _ = 2 := one_mul 2
  exact mul_le_mul_of_nonneg_right hprod_le2 (by positivity)

/-- Every rooted simple cycle in a `FixedBipGraph m d` has even length (`rootedCycleCount = 0` for
odd `ℓ`). -/
theorem rootedCycleCount_fixedBip_odd_eq_zero {m d ℓ : ℕ} (G : FixedBipGraph m d)
    (hodd : ℓ % 2 = 1) :
    rootedCycleCount G.1 ℓ = 0 := by
  classical
  rw [rootedCycleCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have hrc := (isRootedCycle_iff _ _ _).mp hc
  have hℓpos : 0 < ℓ := by omega
  have halt : ∀ j : ℕ, (hj : j < ℓ) →
      ((c ⟨j, hj⟩).1 < m ↔ if j % 2 = 0 then (c ⟨0, hℓpos⟩).1 < m else ¬ (c ⟨0, hℓpos⟩).1 < m) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j' ih =>
      intro hj
      have hih := ih (by omega)
      have hadj : G.1.Adj (c ⟨j', by omega⟩) (c ⟨j' + 1, hj⟩) := by
        have h := hrc.2 ⟨j', by omega⟩
        have hnxt : cycNext ⟨j', by omega⟩ = ⟨j' + 1, hj⟩ :=
          Fin.ext (by rw [cycNext_val]; exact Nat.mod_eq_of_lt hj)
        rwa [hnxt] at h
      have hbip := G.2.2 _ _ hadj
      by_cases hp : j' % 2 = 0
      · have hp1 : (j' + 1) % 2 ≠ 0 := by omega
        simp only [hp, ↓reduceIte] at hih
        simp only [hp1, ↓reduceIte]
        exact ⟨fun h ↦ fun h0 ↦ hbip.mp (hih.mpr h0) h,
          fun hn ↦ by_contra fun h ↦ hn (hih.mp (hbip.mpr h))⟩
      · have hp1 : (j' + 1) % 2 = 0 := by omega
        simp only [hp, ↓reduceIte] at hih
        simp only [hp1, ↓reduceIte]
        exact ⟨fun h ↦ by_contra fun h0 ↦ hbip.mp (hih.mpr h0) h,
          fun h0 ↦ by_contra fun hn ↦ hih.mp (hbip.mpr hn) h0⟩
  have hlast := halt (ℓ - 1) (by omega)
  have hlast_even : (ℓ - 1) % 2 = 0 := by omega
  simp only [hlast_even, ↓reduceIte] at hlast
  have hadj_close : G.1.Adj (c ⟨ℓ - 1, by omega⟩) (c ⟨0, hℓpos⟩) := by
    have h := hrc.2 ⟨ℓ - 1, by omega⟩
    have hnxt : cycNext ⟨ℓ - 1, by omega⟩ = ⟨0, hℓpos⟩ := by
      ext; rw [cycNext_val]; rw [show ℓ - 1 + 1 = ℓ by omega, Nat.mod_self]
    rwa [hnxt] at h
  have hbip := G.2.2 _ _ hadj_close
  by_cases h0 : (c ⟨0, hℓpos⟩).1 < m
  · exact hbip.mp (hlast.mpr h0) h0
  · exact h0 (hlast.mp (hbip.mpr h0))

/-- Stub-labeled left-starting even cycles of length `2 * t` in `BipartitePairing m d`: counts
tuples `(u, v, a, a', b, b')` with `u, v : Fin t → Fin m` injective, `a j ≠ a' j`, `b j ≠ b' j`,
`σ (u j, a j) = (v j, b j)` and `σ (u j, a' j) = (v (cycPrev j), b' (cycPrev j))`. -/
noncomputable def bipPairingCycleCount {m d : ℕ} (σ : BipartitePairing m d) (t : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun tup :
      ((Fin t → Fin m) × (Fin t → Fin m)) ×
      ((Fin t → Fin d) × (Fin t → Fin d)) ×
      ((Fin t → Fin d) × (Fin t → Fin d)) ↦
    let u := tup.1.1; let v := tup.1.2
    let a := tup.2.1.1; let a' := tup.2.1.2
    let b := tup.2.2.1; let b' := tup.2.2.2
    Function.Injective u ∧ Function.Injective v ∧
    (∀ j : Fin t, a j ≠ a' j) ∧ (∀ j : Fin t, b j ≠ b' j) ∧
    (∀ j : Fin t, σ (u j, a j) = (v j, b j) ∧
      σ (u j, a' j) = (v (cycPrev j), b' (cycPrev j)))).card

/-- For every simple bipartite pairing `σ` and `2 ≤ t`,
`rootedCycleCount (bipPairingGraph σ) (2 * t) ≤ 2 * bipPairingCycleCount σ t`. -/
theorem rootedCycleCount_le_two_mul_bipPairingCycleCount {m d : ℕ} (σ : BipartitePairing m d)
    (hσ : IsSimpleBipPairing σ) {t : ℕ} (ht : 2 ≤ t) :
    rootedCycleCount (bipPairingGraph σ) (2 * t) ≤ 2 * bipPairingCycleCount σ t := by
  classical
  set G : FixedBipGraph m d := ⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hσ⟩
  rw [rootedCycleCount_eq]
  have h2t : 0 < 2 * t := by omega
  set S := Finset.univ.filter fun c : Fin (2 * t) → Fin (2 * m) ↦ IsRootedCycle G.1 (2 * t) c
  set SL := S.filter fun c ↦ (c ⟨0, h2t⟩).1 < m
  set SR := S.filter fun c ↦ ¬ (c ⟨0, h2t⟩).1 < m
  have hsplit : S.card = SL.card + SR.card := by
    have hunion : SL ∪ SR = S := by
      ext c; simp only [Finset.mem_union, SL, SR, Finset.mem_filter]
      constructor
      · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
      · intro hc; by_cases h : (c ⟨0, h2t⟩).1 < m
        · exact Or.inl ⟨hc, h⟩
        · exact Or.inr ⟨hc, h⟩
    have hdisj : Disjoint SL SR := by
      rw [Finset.disjoint_filter]; intro c _ h1 h2; exact h2 h1
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  -- Shifting by 1 bijects `SR` into `SL`, so `SR.card ≤ SL.card`.
  have hSR_le_SL : SR.card ≤ SL.card := by
    refine Finset.card_le_card_of_injOn (fun c ↦ c ∘ cycShift 1) ?_ ?_
    · intro c hc
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hc) with ⟨hcS, hcR⟩
      have hrc_raw : IsRootedCycle G.1 (2 * t) c := (Finset.mem_filter.mp hcS).2
      have hrc := (isRootedCycle_iff _ _ _).mp hrc_raw
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        isRootedCycle_comp_cycShift hrc_raw 1⟩, ?_⟩)
      have hadj : G.1.Adj (c ⟨0, h2t⟩) (c (cycShift 1 ⟨0, h2t⟩)) := by
        have h := hrc.2 ⟨0, h2t⟩
        have hEq : cycNext ⟨0, h2t⟩ = cycShift 1 ⟨0, h2t⟩ := by
          ext; rw [cycNext_val, cycShift_val]
        rwa [← hEq]
      exact (G.2.2 _ _ hadj.symm).mpr hcR
    · intro c₁ _ c₂ _ hEq
      funext i
      have h := congrFun hEq (cycPrev i)
      dsimp only [Function.comp_apply] at h
      have hback : cycShift 1 (cycPrev i) = i := by
        have h1 : cycShift 1 (cycPrev i) = cycNext (cycPrev i) := by
          ext; rw [cycShift_val, cycNext_val]
        rw [h1, cycNext_cycPrev]
      rwa [hback] at h
  -- Inject `SL` into the filter defining `bipPairingCycleCount σ t`.
  have hSL_le : SL.card ≤ bipPairingCycleCount σ t := by
    unfold bipPairingCycleCount
    let Tup := ((Fin t → Fin m) × (Fin t → Fin m)) ×
      ((Fin t → Fin d) × (Fin t → Fin d)) × ((Fin t → Fin d) × (Fin t → Fin d))
    set Target := Finset.univ.filter fun tup : Tup ↦
      let u := tup.1.1; let v := tup.1.2
      let a := tup.2.1.1; let a' := tup.2.1.2
      let b := tup.2.2.1; let b' := tup.2.2.2
      Function.Injective u ∧ Function.Injective v ∧
      (∀ j : Fin t, a j ≠ a' j) ∧ (∀ j : Fin t, b j ≠ b' j) ∧
      (∀ j : Fin t, σ (u j, a j) = (v j, b j) ∧
        σ (u j, a' j) = (v (cycPrev j), b' (cycPrev j)))
    have hex_tup : ∀ c ∈ SL, ∃ tup ∈ Target,
        (∀ j : Fin t, c ⟨2 * j.1, by omega⟩ = bipVertEquiv m (Sum.inl (tup.1.1 j))) ∧
        (∀ j : Fin t, c ⟨2 * j.1 + 1, by omega⟩ = bipVertEquiv m (Sum.inr (tup.1.2 j))) := by
      intro c hc
      rcases Finset.mem_filter.mp hc with ⟨hcS, hcL⟩
      have hrc := (isRootedCycle_iff _ _ _).mp (Finset.mem_filter.mp hcS).2
      have halt : ∀ j : ℕ, (hj : j < 2 * t) →
          ((c ⟨j, hj⟩).1 < m ↔ j % 2 = 0) := by
        intro j
        induction j with
        | zero => intro _; simp [hcL]
        | succ j' ih =>
          intro hj
          have hih := ih (by omega)
          have hadj : G.1.Adj (c ⟨j', by omega⟩) (c ⟨j' + 1, hj⟩) := by
            have h := hrc.2 ⟨j', by omega⟩
            have hnxt : cycNext ⟨j', by omega⟩ = ⟨j' + 1, hj⟩ :=
              Fin.ext (by rw [cycNext_val]; exact Nat.mod_eq_of_lt hj)
            rwa [hnxt] at h
          have hbip := G.2.2 _ _ hadj
          constructor
          · intro h1; by_contra hodd
            have hprev : j' % 2 = 0 := by omega
            exact hbip.mp (hih.mpr hprev) h1
          · intro hev
            have hprev : j' % 2 ≠ 0 := by omega
            exact by_contra fun hnot ↦ hprev (hih.mp (hbip.mpr hnot))
      let u : Fin t → Fin m := fun j ↦
        ⟨(c ⟨2 * j.1, by omega⟩).1, (halt (2 * j.1) (by omega)).mpr (by omega)⟩
      let v : Fin t → Fin m := fun j ↦
        ⟨(c ⟨2 * j.1 + 1, by omega⟩).1 - m, by
          have hlt := (c ⟨2 * j.1 + 1, by omega⟩).isLt
          have hge : ¬ (c ⟨2 * j.1 + 1, by omega⟩).1 < m := fun h ↦ by
            have := (halt (2 * j.1 + 1) (by omega)).mp h; omega
          omega⟩
      have hu_eq : ∀ j : Fin t, c ⟨2 * j.1, by omega⟩ = bipVertEquiv m (Sum.inl (u j)) := by
        intro j; ext; rw [bipVertEquiv_inl_val]
      have hv_eq : ∀ j : Fin t, c ⟨2 * j.1 + 1, by omega⟩ = bipVertEquiv m (Sum.inr (v j)) := by
        intro j
        have hge : ¬ (c ⟨2 * j.1 + 1, by omega⟩).1 < m := fun h ↦ by
          have := (halt (2 * j.1 + 1) (by omega)).mp h; omega
        ext; rw [bipVertEquiv_inr_val]; dsimp [v]; omega
      have hu_inj : Function.Injective u := fun i j hij ↦ by
        have hc_eq : c ⟨2 * i.1, by omega⟩ = c ⟨2 * j.1, by omega⟩ := by
          rw [hu_eq i, hu_eq j, hij]
        have hval := congrArg Fin.val (hrc.1 hc_eq)
        ext; dsimp at hval; omega
      have hv_inj : Function.Injective v := fun i j hij ↦ by
        have hc_eq : c ⟨2 * i.1 + 1, by omega⟩ = c ⟨2 * j.1 + 1, by omega⟩ := by
          rw [hv_eq i, hv_eq j, hij]
        have hval := congrArg Fin.val (hrc.1 hc_eq)
        ext; dsimp at hval; omega
      have hex_a : ∀ j : Fin t, ∃ a : Fin d, (σ (u j, a)).1 = v j := by
        intro j
        have hadj := hrc.2 (⟨2 * j.1, by omega⟩ : Fin (2 * t))
        have hnxt : cycNext (⟨2 * j.1, by omega⟩ : Fin (2 * t)) = ⟨2 * j.1 + 1, by omega⟩ :=
          Fin.ext (by rw [cycNext_val]; exact Nat.mod_eq_of_lt (show 2 * j.1 + 1 < 2 * t by omega))
        rw [hnxt, hu_eq j, hv_eq j] at hadj
        exact (bipPairingGraph_adj_inl_inr σ (u j) (v j)).mp hadj
      have hex_a' : ∀ j : Fin t, ∃ a' : Fin d, (σ (u j, a')).1 = v (cycPrev j) := by
        intro j
        have hadj := hrc.2 (⟨2 * (cycPrev j).1 + 1, by omega⟩ : Fin (2 * t))
        have hnxt : cycNext (⟨2 * (cycPrev j).1 + 1, by omega⟩ : Fin (2 * t)) =
            ⟨2 * j.1, by omega⟩ := by
          ext; rw [cycNext_val]; dsimp only; rw [cycPrev_val]
          by_cases hj : j.1 = 0
          · rw [hj, zero_add, Nat.mod_eq_of_lt (show t - 1 < t by omega)]
            have h1 : 2 * (t - 1) + 1 + 1 = 2 * t := by omega
            rw [h1, Nat.mod_self, mul_zero]
          · have hsub : j.1 + t - 1 = (j.1 - 1) + t := by omega
            rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show j.1 - 1 < t by omega)]
            have h1 : 2 * (j.1 - 1) + 1 + 1 = 2 * j.1 := by omega
            rw [h1, Nat.mod_eq_of_lt (show 2 * j.1 < 2 * t by omega)]
        rw [hnxt, hv_eq (cycPrev j), hu_eq j] at hadj
        exact (bipPairingGraph_adj_inl_inr σ (u j) (v (cycPrev j))).mp hadj.symm
      let a : Fin t → Fin d := fun j ↦ Classical.choose (hex_a j)
      let a' : Fin t → Fin d := fun j ↦ Classical.choose (hex_a' j)
      have ha : ∀ j : Fin t, (σ (u j, a j)).1 = v j := fun j ↦ Classical.choose_spec (hex_a j)
      have ha' : ∀ j : Fin t, (σ (u j, a' j)).1 = v (cycPrev j) :=
        fun j ↦ Classical.choose_spec (hex_a' j)
      let b : Fin t → Fin d := fun j ↦ (σ (u j, a j)).2
      let b' : Fin t → Fin d := fun j ↦ (σ (u (cycNext j), a' (cycNext j))).2
      refine ⟨((u, v), (a, a'), (b, b')), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        hu_inj, hv_inj, ?_, ?_, ?_⟩, hu_eq, hv_eq⟩
      · intro j hEq
        dsimp only at hEq
        have hv_eq' : v j = v (cycPrev j) := by rw [← ha j, hEq, ha' j]
        have hj_eq : j = cycPrev j := hv_inj hv_eq'
        have hval := congrArg Fin.val hj_eq
        rw [cycPrev_val] at hval
        by_cases hj0 : j.1 = 0
        · rw [hj0, zero_add, Nat.mod_eq_of_lt (show t - 1 < t by omega)] at hval; omega
        · have hsub : j.1 + t - 1 = (j.1 - 1) + t := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show j.1 - 1 < t by omega)] at hval; omega
      · intro j hEq
        dsimp only at hEq
        have hpair : σ (u j, a j) = σ (u (cycNext j), a' (cycNext j)) := by
          apply Prod.ext
          · rw [ha j, ha' (cycNext j), cycPrev_cycNext]
          · exact hEq
        have hu_eq' : u j = u (cycNext j) := congrArg Prod.fst (σ.injective hpair)
        have hj_eq : j = cycNext j := hu_inj hu_eq'
        have hval := congrArg Fin.val hj_eq
        rw [cycNext_val] at hval
        by_cases hj1 : j.1 + 1 < t
        · rw [Nat.mod_eq_of_lt hj1] at hval; omega
        · have h1 : j.1 + 1 = t := by omega
          rw [h1, Nat.mod_self] at hval; omega
      · intro j
        refine ⟨Prod.ext (ha j) rfl, Prod.ext (ha' j) ?_⟩
        dsimp only [b']
        rw [cycNext_cycPrev]
    by_cases hSL_empty : SL = ∅
    · rw [hSL_empty, Finset.card_empty]; exact Nat.zero_le _
    obtain ⟨c₀, hc₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSL_empty
    let defTup : Tup := Classical.choose (hex_tup c₀ hc₀)
    let f : (Fin (2 * t) → Fin (2 * m)) → Tup := fun c ↦
      if hc : c ∈ SL then Classical.choose (hex_tup c hc) else defTup
    refine Finset.card_le_card_of_injOn f (fun c hc ↦ ?_) (fun c₁ hc₁ c₂ hc₂ hEq ↦ ?_)
    · have hc' : c ∈ SL := Finset.mem_coe.mp hc
      simp only [f, hc', ↓reduceDIte]
      exact Finset.mem_coe.mpr (Classical.choose_spec (hex_tup c hc')).1
    · have hc₁' : c₁ ∈ SL := Finset.mem_coe.mp hc₁
      have hc₂' : c₂ ∈ SL := Finset.mem_coe.mp hc₂
      simp only [f, hc₁', hc₂', ↓reduceDIte] at hEq
      have h1 := (Classical.choose_spec (hex_tup c₁ hc₁')).2
      have h2 := (Classical.choose_spec (hex_tup c₂ hc₂')).2
      funext i
      by_cases hev : i.1 % 2 = 0
      · let j : Fin t := ⟨i.1 / 2, by omega⟩
        have hi : i = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hi, h1.1 j, h2.1 j, hEq]
      · let j : Fin t := ⟨i.1 / 2, by omega⟩
        have hi : i = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hi, h1.2 j, h2.2 j, hEq]
  change S.card ≤ 2 * bipPairingCycleCount σ t
  omega

/-- Unconditional bipartite configuration-model bound: for `3 ≤ d` and `2 ≤ t`,
`𝔼_{σ ∈ BipartitePairing m d}[bipPairingCycleCount σ t] ≤ 2 * (d - 1) ^ (2 * t)`. -/
theorem expect_bipPairingCycleCount_le {m d t : ℕ} (hd : 3 ≤ d) (ht : 2 ≤ t) :
    uniformExpect (fun σ : BipartitePairing m d ↦ (bipPairingCycleCount σ t : ℝ)) ≤
      2 * ((d - 1 : ℕ) : ℝ) ^ (2 * t) := by
  classical
  by_cases htm : m < t
  · have hzero : ∀ σ : BipartitePairing m d, bipPairingCycleCount σ t = 0 := by
      intro σ
      unfold bipPairingCycleCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro tup _ htup
      have hle := Fintype.card_le_of_injective tup.1.1 htup.1
      rw [Fintype.card_fin, Fintype.card_fin] at hle; omega
    simp only [hzero, Nat.cast_zero, uniformExpect_eq, Finset.sum_const_zero, zero_div]
    positivity
  have ht_le_m : t ≤ m := Nat.le_of_not_lt htm
  have h2t_le_md : 2 * t ≤ m * d := by nlinarith
  let Tup := ((Fin t → Fin m) × (Fin t → Fin m)) ×
    ((Fin t → Fin d) × (Fin t → Fin d)) × ((Fin t → Fin d) × (Fin t → Fin d))
  let Good := Finset.univ.filter fun tup : Tup ↦
    Function.Injective tup.1.1 ∧ Function.Injective tup.1.2 ∧
    (∀ j : Fin t, tup.2.1.1 j ≠ tup.2.1.2 j) ∧ (∀ j : Fin t, tup.2.2.1 j ≠ tup.2.2.2 j)
  have hcard_pair_ne : (Finset.univ.filter fun ab : (Fin t → Fin d) × (Fin t → Fin d) ↦
      ∀ j : Fin t, ab.1 j ≠ ab.2 j).card = (d * (d - 1)) ^ t := by
    have hbij : (Finset.univ.filter fun ab : (Fin t → Fin d) × (Fin t → Fin d) ↦
        ∀ j : Fin t, ab.1 j ≠ ab.2 j).card =
      (Finset.univ.filter fun ab : (Fin t → Fin d) × (Fin t → Fin d) ↦
        ∀ j : Fin t, ab.1 j ≠ ab.2 (cycPrev j)).card := by
      refine Finset.card_bij (fun ab _ ↦ (ab.1, ab.2 ∘ cycNext)) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
        intro j; dsimp only [Function.comp_apply]; rw [cycNext_cycPrev]; exact hab j
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq
        have ha : a₁ = a₂ := congrArg Prod.fst hEq
        have hb : b₁ ∘ cycNext = b₂ ∘ cycNext := congrArg Prod.snd hEq
        refine Prod.ext ha (funext fun j ↦ ?_)
        have := congrFun hb (cycPrev j)
        dsimp only [Function.comp_apply] at this
        rwa [cycNext_cycPrev] at this
      · intro ⟨a, b⟩ hab
        refine ⟨(a, b ∘ cycPrev), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
          exact hab
        · refine Prod.ext rfl (funext fun j ↦ ?_)
          dsimp only [Function.comp_apply]; rw [cycPrev_cycNext]
    rw [hbij, card_stub_pairs_ne]
  have hcard_Good : Good.card =
      ((∏ i ∈ Finset.range t, (m - i)) * (∏ i ∈ Finset.range t, (m - i))) *
      ((d * (d - 1)) ^ t * (d * (d - 1)) ^ t) := by
    let S1 := Finset.univ.filter fun u : Fin t → Fin m ↦ Function.Injective u
    let S2 := Finset.univ.filter fun ab : (Fin t → Fin d) × (Fin t → Fin d) ↦
      ∀ j : Fin t, ab.1 j ≠ ab.2 j
    have hprod : Good = (S1 ×ˢ S1) ×ˢ (S2 ×ˢ S2) := by
      ext ⟨⟨u, v⟩, ⟨a, a'⟩, ⟨b, b'⟩⟩
      simp only [Good, S1, S2, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
      simp [and_assoc]
    rw [hprod, Finset.card_product, Finset.card_product, Finset.card_product,
      card_inj_fin, hcard_pair_ne]
  have hprob_tup : ∀ tup ∈ Good,
      uniformProb (fun σ : BipartitePairing m d ↦
        ∀ j : Fin t, σ (tup.1.1 j, tup.2.1.1 j) = (tup.1.2 j, tup.2.2.1 j) ∧
          σ (tup.1.1 j, tup.2.1.2 j) = (tup.1.2 (cycPrev j), tup.2.2.2 (cycPrev j))) =
      ∏ k ∈ Finset.range (2 * t), (1 : ℝ) / ((m * d - k : ℕ) : ℝ) := by
    intro ⟨⟨u, v⟩, ⟨a, a'⟩, ⟨b, b'⟩⟩ htup
    rcases (Finset.mem_filter.mp htup).2 with ⟨hu, hv, haa', hbb'⟩
    let A : Fin (2 * t) → Fin m × Fin d := fun k ↦
      if hk : k.1 < t then (u ⟨k.1, hk⟩, a ⟨k.1, hk⟩)
      else (u ⟨k.1 - t, by omega⟩, a' ⟨k.1 - t, by omega⟩)
    let B : Fin (2 * t) → Fin m × Fin d := fun k ↦
      if hk : k.1 < t then (v ⟨k.1, hk⟩, b ⟨k.1, hk⟩)
      else (v (cycPrev ⟨k.1 - t, by omega⟩), b' (cycPrev ⟨k.1 - t, by omega⟩))
    have hAinj : Function.Injective A := by
      intro i j hEq
      dsimp only [A] at hEq
      by_cases hi : i.1 < t <;> by_cases hj : j.1 < t
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have := congrArg Fin.val (hu (congrArg Prod.fst hEq))
        ext; exact this
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hidx : (⟨i.1, hi⟩ : Fin t) = ⟨j.1 - t, by omega⟩ := hu (congrArg Prod.fst hEq)
        have h2 : a ⟨i.1, hi⟩ = a' ⟨j.1 - t, by omega⟩ := congrArg Prod.snd hEq
        rw [← hidx] at h2
        exact absurd h2 (haa' _)
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hidx : (⟨i.1 - t, by omega⟩ : Fin t) = ⟨j.1, hj⟩ := hu (congrArg Prod.fst hEq)
        have h2 : a' ⟨i.1 - t, by omega⟩ = a ⟨j.1, hj⟩ := congrArg Prod.snd hEq
        rw [hidx] at h2
        exact absurd h2.symm (haa' _)
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have := congrArg Fin.val (hu (congrArg Prod.fst hEq))
        ext; dsimp at this; omega
    have hBinj : Function.Injective B := by
      intro i j hEq
      dsimp only [B] at hEq
      by_cases hi : i.1 < t <;> by_cases hj : j.1 < t
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have := congrArg Fin.val (hv (congrArg Prod.fst hEq))
        ext; exact this
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hidx : (⟨i.1, hi⟩ : Fin t) = cycPrev ⟨j.1 - t, by omega⟩ :=
          hv (congrArg Prod.fst hEq)
        have h2 : b ⟨i.1, hi⟩ = b' (cycPrev ⟨j.1 - t, by omega⟩) := congrArg Prod.snd hEq
        rw [← hidx] at h2
        exact absurd h2 (hbb' _)
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hidx : cycPrev ⟨i.1 - t, by omega⟩ = ⟨j.1, hj⟩ := hv (congrArg Prod.fst hEq)
        have h2 : b' (cycPrev ⟨i.1 - t, by omega⟩) = b ⟨j.1, hj⟩ := congrArg Prod.snd hEq
        rw [hidx] at h2
        exact absurd h2.symm (hbb' _)
      · simp only [hi, hj, ↓reduceDIte] at hEq
        have hidx := cycPrev_injective t (hv (congrArg Prod.fst hEq))
        have := congrArg Fin.val hidx
        ext; dsimp at this; omega
    have hiff :
        (fun σ : BipartitePairing m d ↦
          ∀ j : Fin t, σ (u j, a j) = (v j, b j) ∧
            σ (u j, a' j) = (v (cycPrev j), b' (cycPrev j))) =
        (fun σ : BipartitePairing m d ↦ ∀ k : Fin (2 * t), σ (A k) = B k) := by
      ext σ
      constructor
      · intro h k
        dsimp only [A, B]
        by_cases hk : k.1 < t
        · simp only [hk, ↓reduceDIte]; exact (h ⟨k.1, hk⟩).1
        · simp only [hk, ↓reduceDIte]; exact (h ⟨k.1 - t, by omega⟩).2
      · intro h j
        constructor
        · have h1 := h ⟨j.1, by omega⟩
          simpa [A, B, j.isLt] using h1
        · have h2 := h ⟨j.1 + t, by omega⟩
          have hnot : ¬ j.1 + t < t := by omega
          have hsub : j.1 + t - t = j.1 := by omega
          simpa [A, B, hnot, hsub] using h2
    rw [hiff]
    exact uniformProb_bipPairing_prescribed h2t_le_md A B hAinj hBinj
  have hexp_eq :
      uniformExpect (fun σ : BipartitePairing m d ↦ (bipPairingCycleCount σ t : ℝ)) =
        (Good.card : ℝ) * ∏ k ∈ Finset.range (2 * t), (1 : ℝ) / ((m * d - k : ℕ) : ℝ) := by
    rw [uniformExpect_eq]
    have hsum_σ : ∀ σ : BipartitePairing m d,
        (bipPairingCycleCount σ t : ℝ) =
          ∑ tup ∈ Good,
            if ∀ j : Fin t, σ (tup.1.1 j, tup.2.1.1 j) = (tup.1.2 j, tup.2.2.1 j) ∧
                σ (tup.1.1 j, tup.2.1.2 j) = (tup.1.2 (cycPrev j), tup.2.2.2 (cycPrev j))
            then (1 : ℝ) else 0 := by
      intro σ
      unfold bipPairingCycleCount
      have hf : (Finset.univ.filter fun tup : Tup ↦
          let u := tup.1.1; let v := tup.1.2
          let a := tup.2.1.1; let a' := tup.2.1.2
          let b := tup.2.2.1; let b' := tup.2.2.2
          Function.Injective u ∧ Function.Injective v ∧
          (∀ j : Fin t, a j ≠ a' j) ∧ (∀ j : Fin t, b j ≠ b' j) ∧
          (∀ j : Fin t, σ (u j, a j) = (v j, b j) ∧
            σ (u j, a' j) = (v (cycPrev j), b' (cycPrev j)))) =
        Good.filter (fun tup ↦
          ∀ j : Fin t, σ (tup.1.1 j, tup.2.1.1 j) = (tup.1.2 j, tup.2.2.1 j) ∧
            σ (tup.1.1 j, tup.2.1.2 j) = (tup.1.2 (cycPrev j), tup.2.2.2 (cycPrev j))) := by
        ext tup; simp [Good, and_assoc]
      rw [hf, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun tup _ ↦ by split_ifs <;> simp
    simp_rw [hsum_σ]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ tup ∈ Good,
        (∑ σ : BipartitePairing m d,
          if ∀ j : Fin t, σ (tup.1.1 j, tup.2.1.1 j) = (tup.1.2 j, tup.2.2.1 j) ∧
              σ (tup.1.1 j, tup.2.1.2 j) = (tup.1.2 (cycPrev j), tup.2.2.2 (cycPrev j))
          then (1 : ℝ) else 0) / (Fintype.card (BipartitePairing m d) : ℝ) =
        ∏ k ∈ Finset.range (2 * t), (1 : ℝ) / ((m * d - k : ℕ) : ℝ) := by
      intro tup htup
      rw [Finset.sum_boole (R := ℝ), ← uniformProb_eq]
      exact hprob_tup tup htup
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  rw [hexp_eq, hcard_Good]
  push_cast
  -- Pair `2 * t` denominator factors into `t` pairs `(2i, 2i+1)`.
  have hprod_pair :
      (∏ k ∈ Finset.range (2 * t), (1 : ℝ) / ((m * d - k : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range t,
          ((1 : ℝ) / ((m * d - 2 * i : ℕ) : ℝ)) *
            ((1 : ℝ) / ((m * d - (2 * i + 1) : ℕ) : ℝ)) := by
    clear hprob_tup hexp_eq hcard_Good hcard_pair_ne h2t_le_md ht_le_m ht htm
    induction t with
    | zero => simp
    | succ t' ih =>
      have h2s : 2 * (t' + 1) = (2 * t' + 1) + 1 := by omega
      rw [h2s, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
      ring
  rw [hprod_pair]
  have hrearrange :
      ((∏ i ∈ Finset.range t, ((m - i : ℕ) : ℝ)) * (∏ i ∈ Finset.range t, ((m - i : ℕ) : ℝ))) *
        (((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ t * ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ t) *
        (∏ i ∈ Finset.range t,
          ((1 : ℝ) / ((m * d - 2 * i : ℕ) : ℝ)) *
            ((1 : ℝ) / ((m * d - (2 * i + 1) : ℕ) : ℝ))) =
      (∏ i ∈ Finset.range t,
        ((((m - i : ℕ) : ℝ) * (d : ℝ)) / ((m * d - 2 * i : ℕ) : ℝ)) *
          ((((m - i : ℕ) : ℝ) * (d : ℝ)) / ((m * d - (2 * i + 1) : ℕ) : ℝ))) *
        ((d - 1 : ℕ) : ℝ) ^ (2 * t) := by
    have hd_pow : ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ t * ((d : ℝ) * ((d - 1 : ℕ) : ℝ)) ^ t =
        ((∏ _i ∈ Finset.range t, (d : ℝ)) * (∏ _i ∈ Finset.range t, (d : ℝ))) *
          ((d - 1 : ℕ) : ℝ) ^ (2 * t) := by
      rw [Finset.prod_const, Finset.card_range, mul_pow, two_mul, pow_add]; ring
    rw [hd_pow]
    have hmerge :
        ((∏ i ∈ Finset.range t, ((m - i : ℕ) : ℝ)) * (∏ i ∈ Finset.range t, ((m - i : ℕ) : ℝ))) *
        ((∏ _i ∈ Finset.range t, (d : ℝ)) * (∏ _i ∈ Finset.range t, (d : ℝ))) *
        (∏ i ∈ Finset.range t,
          ((1 : ℝ) / ((m * d - 2 * i : ℕ) : ℝ)) *
            ((1 : ℝ) / ((m * d - (2 * i + 1) : ℕ) : ℝ))) =
        ∏ i ∈ Finset.range t,
          ((((m - i : ℕ) : ℝ) * (d : ℝ)) / ((m * d - 2 * i : ℕ) : ℝ)) *
            ((((m - i : ℕ) : ℝ) * (d : ℝ)) / ((m * d - (2 * i + 1) : ℕ) : ℝ)) := by
      simp_rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun _ _ ↦ by ring
    calc _ = ((∏ i ∈ Finset.range t, ((m - i : ℕ) : ℝ)) *
                (∏ i ∈ Finset.range t, ((m - i : ℕ) : ℝ))) *
              ((∏ _i ∈ Finset.range t, (d : ℝ)) * (∏ _i ∈ Finset.range t, (d : ℝ))) *
              (∏ i ∈ Finset.range t,
                ((1 : ℝ) / ((m * d - 2 * i : ℕ) : ℝ)) *
                  ((1 : ℝ) / ((m * d - (2 * i + 1) : ℕ) : ℝ))) *
              ((d - 1 : ℕ) : ℝ) ^ (2 * t) := by ring
      _ = _ := by rw [hmerge]
  rw [hrearrange]
  have hprod_le2 :
      (∏ i ∈ Finset.range t,
        ((((m - i : ℕ) : ℝ) * (d : ℝ)) / ((m * d - 2 * i : ℕ) : ℝ)) *
          ((((m - i : ℕ) : ℝ) * (d : ℝ)) / ((m * d - (2 * i + 1) : ℕ) : ℝ))) ≤ 2 := by
    rw [show t = (t - 1) + 1 by omega, Finset.prod_range_succ']
    have h0 :
        ((((m - 0 : ℕ) : ℝ) * (d : ℝ)) / ((m * d - 2 * 0 : ℕ) : ℝ)) *
          ((((m - 0 : ℕ) : ℝ) * (d : ℝ)) / ((m * d - (2 * 0 + 1) : ℕ) : ℝ)) ≤ 2 := by
      have hmd : 2 ≤ m * d := by nlinarith
      have hmd_pos : (0 : ℝ) < (m : ℝ) * (d : ℝ) := by exact_mod_cast (show 0 < m * d by omega)
      have hden_pos : (0 : ℝ) < ((m * d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simp only [Nat.sub_zero, mul_zero, zero_add]
      have hfirst : ((m : ℝ) * (d : ℝ)) / ((m * d : ℕ) : ℝ) = 1 := by
        push_cast; exact div_self hmd_pos.ne'
      rw [hfirst, one_mul, div_le_iff₀ hden_pos]
      have hnat : m * d ≤ 2 * (m * d - 1) := by omega
      exact_mod_cast hnat
    have hrest :
        (∏ i ∈ Finset.range (t - 1),
          ((((m - (i + 1) : ℕ) : ℝ) * (d : ℝ)) / ((m * d - 2 * (i + 1) : ℕ) : ℝ)) *
            ((((m - (i + 1) : ℕ) : ℝ) * (d : ℝ)) /
              ((m * d - (2 * (i + 1) + 1) : ℕ) : ℝ))) ≤ 1 := by
      refine prod_le_one_of_nonneg _ _ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
      have hi_lt : i + 1 < t := by have := Finset.mem_range.mp hi; omega
      have h3 : 3 * (i + 1) ≤ m * d := by nlinarith
      have h1 : (((m - (i + 1) : ℕ) : ℝ) * (d : ℝ)) / ((m * d - 2 * (i + 1) : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        have hnat : (m - (i + 1)) * d ≤ m * d - 2 * (i + 1) := by
          rw [Nat.sub_mul]
          have : 2 * (i + 1) ≤ (i + 1) * d := by nlinarith
          omega
        exact_mod_cast hnat
      have h2 : (((m - (i + 1) : ℕ) : ℝ) * (d : ℝ)) /
          ((m * d - (2 * (i + 1) + 1) : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one (Nat.cast_pos.mpr (by omega))]
        have hnat : (m - (i + 1)) * d ≤ m * d - (2 * (i + 1) + 1) := by
          rw [Nat.sub_mul]
          have : 2 * (i + 1) + 1 ≤ (i + 1) * d := by nlinarith
          omega
        exact_mod_cast hnat
      calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) (by norm_num)
        _ = 1 := one_mul 1
    calc _ ≤ 1 * 2 := mul_le_mul hrest h0 (by positivity) (by norm_num)
      _ = 2 := one_mul 2
  exact mul_le_mul_of_nonneg_right hprod_le2 (by positivity)

/-! ### Geometric-Series Summation and Lemma 3.2 (`lem:tree`) -/

/-- Geometric-series upper bound for base `b ≥ 2`: `∑ k ∈ range (M + 1), b ^ k ≤ 2 * b ^ M`. -/
private theorem sum_pow_le_two_mul_pow {b : ℝ} (hb : 2 ≤ b) :
    ∀ M : ℕ, (∑ k ∈ Finset.range (M + 1), b ^ k) ≤ 2 * b ^ M
  | 0 => by simp
  | M + 1 => by
    have hih := sum_pow_le_two_mul_pow hb M
    rw [Finset.sum_range_succ, pow_succ]
    have hb_nn : 0 ≤ b ^ M := pow_nonneg (by linarith) M
    nlinarith

/-- Sharp double-sum bound: for `d ≥ 3`,
`∑ r ∈ range (p + 1), ∑ ℓ ∈ Icc 3 (2p + 2 - 2r), (d - 1)^r * (d - 1)^ℓ ≤ 4 * (d - 1)^(2p + 2)`. -/
private theorem double_sum_pow_le {d : ℕ} (hd : 3 ≤ d) (p : ℕ) :
    (∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
      ((d - 1 : ℕ) : ℝ) ^ r * ((d - 1 : ℕ) : ℝ) ^ ℓ) ≤
      4 * ((d - 1 : ℕ) : ℝ) ^ (2 * p + 2) := by
  set b : ℝ := ((d - 1 : ℕ) : ℝ)
  have hb : (2 : ℝ) ≤ b := by
    dsimp only [b]
    exact_mod_cast (show 2 ≤ d - 1 by omega)
  have hinner : ∀ r ∈ Finset.range (p + 1),
      (∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r), b ^ r * b ^ ℓ) ≤
        2 * b ^ (2 * p + 2 - r) := by
    intro r hr
    have hrp : r ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.mul_sum]
    have hsub : Finset.Icc 3 (2 * p + 2 - 2 * r) ⊆ Finset.range (2 * p + 2 - 2 * r + 1) := by
      intro ℓ hℓ
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hℓ).2)
    have hsum_le : (∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r), b ^ ℓ) ≤
        2 * b ^ (2 * p + 2 - 2 * r) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity).trans
        (sum_pow_le_two_mul_pow hb (2 * p + 2 - 2 * r))
    calc b ^ r * ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r), b ^ ℓ
        ≤ b ^ r * (2 * b ^ (2 * p + 2 - 2 * r)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * (b ^ r * b ^ (2 * p + 2 - 2 * r)) := by ring
      _ = 2 * b ^ (2 * p + 2 - r) := by
          rw [← pow_add, show r + (2 * p + 2 - 2 * r) = 2 * p + 2 - r by omega]
  calc ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r), b ^ r * b ^ ℓ
      ≤ ∑ r ∈ Finset.range (p + 1), 2 * b ^ (2 * p + 2 - r) := Finset.sum_le_sum hinner
    _ = 2 * ∑ r ∈ Finset.range (p + 1), b ^ (2 * p + 2 - r) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * ∑ k ∈ Finset.range (2 * p + 2 + 1), b ^ k := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        let f : ℕ → ℕ := fun r ↦ 2 * p + 2 - r
        have hf_inj : Set.InjOn f (Finset.range (p + 1) : Set ℕ) := by
          intro r₁ hr₁ r₂ hr₂ hEq
          have h1 : r₁ ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₁)
          have h2 : r₂ ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr₂)
          dsimp [f] at hEq; omega
        have hf_img : (Finset.range (p + 1)).image f ⊆ Finset.range (2 * p + 2 + 1) := by
          intro k hk
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hk
          exact Finset.mem_range.mpr (by dsimp [f]; omega)
        calc ∑ r ∈ Finset.range (p + 1), b ^ (2 * p + 2 - r)
            = ∑ k ∈ (Finset.range (p + 1)).image f, b ^ k :=
              (Finset.sum_image (fun r₁ hr₁ r₂ hr₂ h ↦ hf_inj hr₁ hr₂ h)).symm
          _ ≤ ∑ k ∈ Finset.range (2 * p + 2 + 1), b ^ k :=
              Finset.sum_le_sum_of_subset_of_nonneg hf_img fun _ _ _ ↦ by positivity
    _ ≤ 2 * (2 * b ^ (2 * p + 2)) :=
        mul_le_mul_of_nonneg_left (sum_pow_le_two_mul_pow hb (2 * p + 2)) (by norm_num)
    _ = 4 * b ^ (2 * p + 2) := by ring

/-- Explicit non-asymptotic expectation bound for `nonTreeEdgeCount` over `RegularGraph n d`
(quantitative Lemma 3.2, `main.tex:560`). -/
theorem expect_nonTreeEdgeCount_regular_le {n d : ℕ} (hd : 3 ≤ d) (hn : 48 * d ≤ n)
    (heven : 2 ∣ n * d) (p : ℕ) :
    uniformExpect (fun G : RegularGraph n d ↦ (nonTreeEdgeCount G.1 p d : ℝ)) ≤
      48 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2) *
        ((d - 1 : ℕ) : ℝ) ^ (2 * p) := by
  classical
  have hd1 : 1 ≤ d := by omega
  let g : RegularPairing n d → ℝ := fun P ↦
    ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
      3 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r * (pairingCycleCount P ℓ : ℝ)
  have hagree : ∀ (P : RegularPairing n d) (hP : IsSimplePairing P),
      (nonTreeEdgeCount (pairingGraph P hP) p d : ℝ) ≤ g P := by
    intro P hP
    have hreg : (pairingGraph P hP).IsRegularOfDegree d :=
      (isDRegular_iff _ d).mp (pairingGraph_isDRegular P hP)
    have hdet : (nonTreeEdgeCount (pairingGraph P hP) p d : ℝ) ≤
        ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
          3 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r *
            (rootedCycleCount (pairingGraph P hP) ℓ : ℝ) := by
      exact_mod_cast nonTreeEdgeCount_le_sum_rootedCycleCount hd hreg p
    refine hdet.trans (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact_mod_cast rootedCycleCount_le_pairingCycleCount P hP hℓ3
  have htransf := uniformExpect_regularGraph_le (simple_pairing_prob_pos hd1 hn heven)
    (fun G : RegularGraph n d ↦ (nonTreeEdgeCount G.1 p d : ℝ)) g
    (fun P ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hagree
  have hexp_g : uniformExpect g ≤ 24 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (2 * p + 2) := by
    have hlin : uniformExpect g =
        ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
          3 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r *
            uniformExpect (fun P : RegularPairing n d ↦ (pairingCycleCount P ℓ : ℝ)) := by
      simp only [uniformExpect_eq, g]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [hlin]
    calc ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
            3 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r *
              uniformExpect (fun P : RegularPairing n d ↦ (pairingCycleCount P ℓ : ℝ))
        ≤ ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
            3 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r * (2 * ((d - 1 : ℕ) : ℝ) ^ ℓ) := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (expect_pairingCycleCount_le hd (Finset.mem_Icc.mp hℓ).1 heven) (by positivity)
      _ = 6 * (d : ℝ) *
            ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
              ((d - 1 : ℕ) : ℝ) ^ r * ((d - 1 : ℕ) : ℝ) ^ ℓ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ℓ _ ↦ by ring
      _ ≤ 6 * (d : ℝ) * (4 * ((d - 1 : ℕ) : ℝ) ^ (2 * p + 2)) :=
          mul_le_mul_of_nonneg_left (double_sum_pow_le hd p) (by positivity)
      _ = 24 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (2 * p + 2) := by ring
  have hsimp := simple_pairing_prob_ge hd1 hn heven
  have hpos_rhs : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (-(d : ℝ) - (d : ℝ) ^ 2) := by positivity
  calc uniformExpect (fun G : RegularGraph n d ↦ (nonTreeEdgeCount G.1 p d : ℝ))
      ≤ uniformExpect g / uniformProb (IsSimplePairing (n := n) (d := d)) := htransf
    _ ≤ (24 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (2 * p + 2)) /
          ((1 / 2 : ℝ) * Real.exp (-(d : ℝ) - (d : ℝ) ^ 2)) :=
        div_le_div₀ (by positivity) hexp_g hpos_rhs hsimp
    _ = 48 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2) *
          ((d - 1 : ℕ) : ℝ) ^ (2 * p) := by
        have hexp : (Real.exp (-(d : ℝ) - (d : ℝ) ^ 2))⁻¹ = Real.exp ((d : ℝ) + (d : ℝ) ^ 2) := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [pow_add, div_eq_mul_inv, mul_inv, hexp]
        ring

/-- Explicit Markov bound for `¬ IsTTypical` over `RegularGraph n d` (quantitative Eq. 20,
`main.tex:564`). -/
theorem prob_not_isTTypical_regular_le {n d : ℕ} (hd : 3 ≤ d) (hn : 48 * d ≤ n)
    (heven : 2 ∣ n * d) (p : ℕ) (B : ℝ) :
    uniformProb (fun G : RegularGraph n d ↦ ¬ IsTTypical G.1 p d B) ≤
      (48 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2) *
        ((d - 1 : ℕ) : ℝ) ^ (2 * p)) / (n : ℝ) ^ B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < (n : ℝ) ^ B := Real.rpow_pos_of_pos hn_pos B
  have hiff : (fun G : RegularGraph n d ↦ ¬ IsTTypical G.1 p d B) =
      (fun G : RegularGraph n d ↦ (n : ℝ) ^ B ≤ (nonTreeEdgeCount G.1 p d : ℝ)) := by
    ext G; simp [isTTypical_iff]
  rw [hiff]
  calc uniformProb (fun G : RegularGraph n d ↦ (n : ℝ) ^ B ≤ (nonTreeEdgeCount G.1 p d : ℝ))
      ≤ uniformExpect (fun G : RegularGraph n d ↦ (nonTreeEdgeCount G.1 p d : ℝ)) / (n : ℝ) ^ B :=
        uniformProb_ge_le_expect_div (fun _ ↦ Nat.cast_nonneg _) ht_pos
    _ ≤ _ := div_le_div_of_nonneg_right (expect_nonTreeEdgeCount_regular_le hd hn heven p) ht_pos.le

/-- Explicit non-asymptotic expectation bound for `nonTreeEdgeCount` over
`BipartiteRegularGraph (2 * m) d` (quantitative bipartite Lemma 3.2, `main.tex:566`). -/
theorem expect_nonTreeEdgeCount_bipartite_le {m d : ℕ} (hd : 3 ≤ d) (hm : 16 * d ≤ m)
    (hm_exp : 12 * Real.exp (2 * (d : ℝ) ^ 2) ≤ (m : ℝ)) (p : ℕ) :
    uniformExpect (fun G : BipartiteRegularGraph (2 * m) d ↦ (nonTreeEdgeCount G.1 p d : ℝ)) ≤
      192 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (d : ℝ) ^ 2) *
        ((d - 1 : ℕ) : ℝ) ^ (2 * p) := by
  classical
  have hd1 : 1 ≤ d := by omega
  -- Step 1: transfer from `BipartiteRegularGraph (2 * m) d` to `FixedBipGraph m d`.
  have hbip_transf := uniformExpect_bipartiteRegularGraph_le hd hm hm_exp
    (fun G : SimpleGraph (Fin (2 * m)) ↦ (nonTreeEdgeCount G p d : ℝ))
    (fun _ ↦ Nat.cast_nonneg _)
    (fun G H ⟨e⟩ ↦ by exact_mod_cast nonTreeEdgeCount_congr e p d)
  -- Step 2: transfer from `FixedBipGraph m d` to `BipartitePairing m d`.
  let g : BipartitePairing m d → ℝ := fun σ ↦
    ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
      if ℓ % 2 = 0 then
        3 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r * (2 * (bipPairingCycleCount σ (ℓ / 2) : ℝ))
      else 0
  have hagree : ∀ (σ : BipartitePairing m d) (hσ : IsSimpleBipPairing σ),
      (nonTreeEdgeCount (bipPairingGraph σ) p d : ℝ) ≤ g σ := by
    intro σ hσ
    let G : FixedBipGraph m d := ⟨bipPairingGraph σ, bipPairingGraph_mem_fixedBip σ hσ⟩
    have hreg : G.1.IsRegularOfDegree d := (isDRegular_iff _ d).mp G.2.1
    have hdet : (nonTreeEdgeCount G.1 p d : ℝ) ≤
        ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
          3 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r * (rootedCycleCount G.1 ℓ : ℝ) := by
      exact_mod_cast nonTreeEdgeCount_le_sum_rootedCycleCount hd hreg p
    refine hdet.trans (Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun ℓ hℓ ↦ ?_)
    have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    by_cases hev : ℓ % 2 = 0
    · simp only [hev, ↓reduceIte]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h2t : 2 * (ℓ / 2) = ℓ := by omega
      have ht2 : 2 ≤ ℓ / 2 := by omega
      have hle := rootedCycleCount_le_two_mul_bipPairingCycleCount σ hσ ht2
      rw [h2t] at hle
      exact_mod_cast hle
    · have hodd : ℓ % 2 = 1 := by omega
      simp only [hev, ↓reduceIte, rootedCycleCount_fixedBip_odd_eq_zero G hodd, Nat.cast_zero,
        mul_zero, le_rfl]
  have hfix_transf := uniformExpect_fixedBipGraph_le (simple_bipPairing_prob_pos hd1 hm)
    (fun H : FixedBipGraph m d ↦ (nonTreeEdgeCount H.1 p d : ℝ)) g
    (fun σ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
      split_ifs <;> positivity)
    hagree
  have hexp_g : uniformExpect g ≤ 48 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (2 * p + 2) := by
    have hlin : uniformExpect g =
        ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
          if ℓ % 2 = 0 then
            6 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r *
              uniformExpect (fun σ : BipartitePairing m d ↦ (bipPairingCycleCount σ (ℓ / 2) : ℝ))
          else 0 := by
      simp only [uniformExpect_eq, g]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      by_cases hev : ℓ % 2 = 0
      · simp only [hev, ↓reduceIte]
        have hfact : ∀ σ : BipartitePairing m d,
            3 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r * (2 * (bipPairingCycleCount σ (ℓ / 2) : ℝ)) =
            (6 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r) * (bipPairingCycleCount σ (ℓ / 2) : ℝ) := by
          intro _; ring
        simp_rw [hfact]
        rw [← Finset.mul_sum, mul_div_assoc]
      · simp [hev]
    rw [hlin]
    calc ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
            (if ℓ % 2 = 0 then
              6 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r *
                uniformExpect (fun σ : BipartitePairing m d ↦
                  (bipPairingCycleCount σ (ℓ / 2) : ℝ))
            else 0)
        ≤ ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
            12 * (d : ℝ) * (((d - 1 : ℕ) : ℝ) ^ r * ((d - 1 : ℕ) : ℝ) ^ ℓ) := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun ℓ hℓ ↦ ?_
          have hℓ3 : 3 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
          by_cases hev : ℓ % 2 = 0
          · simp only [hev, ↓reduceIte]
            have ht2 : 2 ≤ ℓ / 2 := by omega
            have h2t : 2 * (ℓ / 2) = ℓ := by omega
            have hle := expect_bipPairingCycleCount_le (m := m) hd ht2
            rw [h2t] at hle
            calc 6 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r *
                    uniformExpect (fun σ : BipartitePairing m d ↦
                      (bipPairingCycleCount σ (ℓ / 2) : ℝ))
                ≤ 6 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ r * (2 * ((d - 1 : ℕ) : ℝ) ^ ℓ) :=
                  mul_le_mul_of_nonneg_left hle (by positivity)
              _ = 12 * (d : ℝ) * (((d - 1 : ℕ) : ℝ) ^ r * ((d - 1 : ℕ) : ℝ) ^ ℓ) := by ring
          · simp only [hev, ↓reduceIte]; positivity
      _ = 12 * (d : ℝ) *
            ∑ r ∈ Finset.range (p + 1), ∑ ℓ ∈ Finset.Icc 3 (2 * p + 2 - 2 * r),
              ((d - 1 : ℕ) : ℝ) ^ r * ((d - 1 : ℕ) : ℝ) ^ ℓ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ 12 * (d : ℝ) * (4 * ((d - 1 : ℕ) : ℝ) ^ (2 * p + 2)) :=
          mul_le_mul_of_nonneg_left (double_sum_pow_le hd p) (by positivity)
      _ = 48 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (2 * p + 2) := by ring
  have hsimp := simple_bipPairing_prob_ge hd1 hm
  have hpos_rhs : (0 : ℝ) < (1 / 2 : ℝ) * Real.exp (-2 * (d : ℝ) ^ 2) := by positivity
  calc uniformExpect (fun G : BipartiteRegularGraph (2 * m) d ↦ (nonTreeEdgeCount G.1 p d : ℝ))
      ≤ 2 * uniformExpect (fun H : FixedBipGraph m d ↦ (nonTreeEdgeCount H.1 p d : ℝ)) :=
        hbip_transf
    _ ≤ 2 * (uniformExpect g / uniformProb (IsSimpleBipPairing (m := m) (d := d))) :=
        mul_le_mul_of_nonneg_left hfix_transf (by norm_num)
    _ ≤ 2 * ((48 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ (2 * p + 2)) /
          ((1 / 2 : ℝ) * Real.exp (-2 * (d : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hexp_g hpos_rhs hsimp) (by norm_num)
    _ = 192 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (d : ℝ) ^ 2) *
          ((d - 1 : ℕ) : ℝ) ^ (2 * p) := by
        have hexp : (Real.exp (-2 * (d : ℝ) ^ 2))⁻¹ = Real.exp (2 * (d : ℝ) ^ 2) := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [pow_add, div_eq_mul_inv, mul_inv, hexp]
        ring

/-- Explicit Markov bound for `¬ IsTTypical` over `BipartiteRegularGraph (2 * m) d`
(quantitative bipartite Eq. 20, `main.tex:564-566`). -/
theorem prob_not_isTTypical_bipartite_le {m d : ℕ} (hd : 3 ≤ d) (hm : 16 * d ≤ m)
    (hm_exp : 12 * Real.exp (2 * (d : ℝ) ^ 2) ≤ (m : ℝ)) (p : ℕ) (B : ℝ) :
    uniformProb (fun G : BipartiteRegularGraph (2 * m) d ↦ ¬ IsTTypical G.1 p d B) ≤
      (192 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (d : ℝ) ^ 2) *
        ((d - 1 : ℕ) : ℝ) ^ (2 * p)) / ((2 * m : ℕ) : ℝ) ^ B := by
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) ^ B := Real.rpow_pos_of_pos hm_pos B
  have hiff : (fun G : BipartiteRegularGraph (2 * m) d ↦ ¬ IsTTypical G.1 p d B) =
      (fun G : BipartiteRegularGraph (2 * m) d ↦
        ((2 * m : ℕ) : ℝ) ^ B ≤ (nonTreeEdgeCount G.1 p d : ℝ)) := by
    ext G; simp [isTTypical_iff]
  rw [hiff]
  calc uniformProb (fun G : BipartiteRegularGraph (2 * m) d ↦
          ((2 * m : ℕ) : ℝ) ^ B ≤ (nonTreeEdgeCount G.1 p d : ℝ))
      ≤ uniformExpect (fun G : BipartiteRegularGraph (2 * m) d ↦
          (nonTreeEdgeCount G.1 p d : ℝ)) / ((2 * m : ℕ) : ℝ) ^ B :=
        uniformProb_ge_le_expect_div (fun _ ↦ Nat.cast_nonneg _) ht_pos
    _ ≤ _ := div_le_div_of_nonneg_right
        (expect_nonTreeEdgeCount_bipartite_le hd hm hm_exp p) ht_pos.le

/-- **Lemma 3.2 (`lem:tree`, regular ensemble, `main.tex:553-565`)**: for any fixed degree `d ≥ 3`
and `A ∈ (0, 1)`, there exist `A' ∈ (A, 1)` and a constant `C > 0` (depending only on `d`) such
that for all `n, p` with `48 * d ≤ n`, `2 ∣ n * d`, and `(d - 1)^(2p) < n^A`,
`𝔼_{G ∈ G_{n,d}}[n_{T_{p,d}}(G)] ≤ C * n^{A'}` and for all `B ∈ (A', 1)`,
`Pr_{G ∈ G_{n,d}}[n_{T_{p,d}}(G) ≥ n^B] ≤ C * n^{A' - B}`. -/
theorem lem_tree_regular {d : ℕ} (hd : 3 ≤ d) {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    ∃ A' ∈ Set.Ioo A 1, ∃ C : ℝ, 0 < C ∧
      ∀ (n p : ℕ), 48 * d ≤ n → 2 ∣ n * d → ((d - 1 : ℕ) : ℝ) ^ (2 * p) < (n : ℝ) ^ A →
        uniformExpect (fun G : RegularGraph n d ↦ (nonTreeEdgeCount G.1 p d : ℝ)) ≤
          C * (n : ℝ) ^ A' ∧
        ∀ B ∈ Set.Ioo A' 1,
          uniformProb (fun G : RegularGraph n d ↦ ¬ IsTTypical G.1 p d B) ≤
            C * (n : ℝ) ^ (A' - B) := by
  let A' : ℝ := (A + 1) / 2
  let C : ℝ := 48 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.exp ((d : ℝ) + (d : ℝ) ^ 2)
  have hA'_mem : A' ∈ Set.Ioo A 1 := ⟨by dsimp [A']; linarith, by dsimp [A']; linarith⟩
  have hC_pos : 0 < C := by
    have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [C]; positivity
  refine ⟨A', hA'_mem, C, hC_pos, fun n p hn heven hpow ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hrpow_le : (n : ℝ) ^ A ≤ (n : ℝ) ^ A' :=
    Real.rpow_le_rpow_of_exponent_le hn1 hA'_mem.1.le
  have hexp := expect_nonTreeEdgeCount_regular_le hd hn heven p
  constructor
  · calc uniformExpect (fun G : RegularGraph n d ↦ (nonTreeEdgeCount G.1 p d : ℝ))
        ≤ C * ((d - 1 : ℕ) : ℝ) ^ (2 * p) := hexp
      _ ≤ C * (n : ℝ) ^ A := mul_le_mul_of_nonneg_left hpow.le hC_pos.le
      _ ≤ C * (n : ℝ) ^ A' := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
  · intro B _
    have hmark := prob_not_isTTypical_regular_le hd hn heven p B
    have hdiv : (n : ℝ) ^ A' / (n : ℝ) ^ B = (n : ℝ) ^ (A' - B) :=
      (Real.rpow_sub hn_pos A' B).symm
    calc uniformProb (fun G : RegularGraph n d ↦ ¬ IsTTypical G.1 p d B)
        ≤ (C * ((d - 1 : ℕ) : ℝ) ^ (2 * p)) / (n : ℝ) ^ B := hmark
      _ ≤ (C * (n : ℝ) ^ A') / (n : ℝ) ^ B :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpow.le.trans hrpow_le) hC_pos.le)
            (Real.rpow_pos_of_pos hn_pos B).le
      _ = C * (n : ℝ) ^ (A' - B) := by rw [mul_div_assoc, hdiv]

/-- **Lemma 3.2 (`lem:tree`, bipartite ensemble, `main.tex:566`)**: for any fixed degree `d ≥ 3`
and `A ∈ (0, 1)`, there exist `A' ∈ (A, 1)` and a constant `C > 0` (depending only on `d`) such
that for all `m, p` with `16 * d ≤ m`, `12 * exp (2 * d^2) ≤ m`, and `(d - 1)^(2p) < (2m)^A`,
`𝔼_{G ∈ G^{bi}_{2m,d}}[n_{T_{p,d}}(G)] ≤ C * (2m)^{A'}` and for all `B ∈ (A', 1)`,
`Pr_{G ∈ G^{bi}_{2m,d}}[n_{T_{p,d}}(G) ≥ (2m)^B] ≤ C * (2m)^{A' - B}`. -/
theorem lem_tree_bipartite {d : ℕ} (hd : 3 ≤ d) {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) :
    ∃ A' ∈ Set.Ioo A 1, ∃ C : ℝ, 0 < C ∧
      ∀ (m p : ℕ), 16 * d ≤ m → 12 * Real.exp (2 * (d : ℝ) ^ 2) ≤ (m : ℝ) →
        ((d - 1 : ℕ) : ℝ) ^ (2 * p) < ((2 * m : ℕ) : ℝ) ^ A →
        uniformExpect (fun G : BipartiteRegularGraph (2 * m) d ↦ (nonTreeEdgeCount G.1 p d : ℝ)) ≤
          C * ((2 * m : ℕ) : ℝ) ^ A' ∧
        ∀ B ∈ Set.Ioo A' 1,
          uniformProb (fun G : BipartiteRegularGraph (2 * m) d ↦ ¬ IsTTypical G.1 p d B) ≤
            C * ((2 * m : ℕ) : ℝ) ^ (A' - B) := by
  let A' : ℝ := (A + 1) / 2
  let C : ℝ := 192 * (d : ℝ) * ((d - 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * (d : ℝ) ^ 2)
  have hA'_mem : A' ∈ Set.Ioo A 1 := ⟨by dsimp [A']; linarith, by dsimp [A']; linarith⟩
  have hC_pos : 0 < C := by
    have hd1 : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [C]; positivity
  refine ⟨A', hA'_mem, C, hC_pos, fun m p hm hm_exp hpow ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * m by omega)
  have hn_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by linarith
  have hrpow_le : ((2 * m : ℕ) : ℝ) ^ A ≤ ((2 * m : ℕ) : ℝ) ^ A' :=
    Real.rpow_le_rpow_of_exponent_le hn1 hA'_mem.1.le
  have hexp := expect_nonTreeEdgeCount_bipartite_le hd hm hm_exp p
  constructor
  · calc uniformExpect (fun G : BipartiteRegularGraph (2 * m) d ↦
            (nonTreeEdgeCount G.1 p d : ℝ))
        ≤ C * ((d - 1 : ℕ) : ℝ) ^ (2 * p) := hexp
      _ ≤ C * ((2 * m : ℕ) : ℝ) ^ A := mul_le_mul_of_nonneg_left hpow.le hC_pos.le
      _ ≤ C * ((2 * m : ℕ) : ℝ) ^ A' := mul_le_mul_of_nonneg_left hrpow_le hC_pos.le
  · intro B _
    have hmark := prob_not_isTTypical_bipartite_le hd hm hm_exp p B
    have hdiv : ((2 * m : ℕ) : ℝ) ^ A' / ((2 * m : ℕ) : ℝ) ^ B =
        ((2 * m : ℕ) : ℝ) ^ (A' - B) := (Real.rpow_sub hn_pos A' B).symm
    calc uniformProb (fun G : BipartiteRegularGraph (2 * m) d ↦ ¬ IsTTypical G.1 p d B)
        ≤ (C * ((d - 1 : ℕ) : ℝ) ^ (2 * p)) / ((2 * m : ℕ) : ℝ) ^ B := hmark
      _ ≤ (C * ((2 * m : ℕ) : ℝ) ^ A') / ((2 * m : ℕ) : ℝ) ^ B :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hpow.le.trans hrpow_le) hC_pos.le)
            (Real.rpow_pos_of_pos hn_pos B).le
      _ = C * ((2 * m : ℕ) : ℝ) ^ (A' - B) := by rw [mul_div_assoc, hdiv]

end Papers.arxiv_2011_13420

end
