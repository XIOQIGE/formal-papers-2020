module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumaira Hafeez, Rashid Farooq, "On energy
   ordering of vertex-disjoint bicyclic sidigraphs", arXiv:2004.04032 (v1),
   https://arxiv.org/abs/2004.04032. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2004_04032.BicyclicStructure
public import Papers.arxiv_2004_04032.EvenCycleEnergies

import Mathlib.Data.List.Chain
import Papers.arxiv_2004_04032.AnalyticLemmas

/-!
# Complete Energy Ordering Chains for Pairs of Even Directed Cycles

Explicit non-existential `List SignedCyclePair` chains for the complete energy ordering of
vertex-disjoint bicyclic signed digraphs with two even directed cycles across all `n mod 4` and
midpoint parities (`5 < n`), bridged to `Sidigraph.energy` on `IsEvenBicyclic` graphs.

## Source correspondence
`main.tex` (Section 3.1, lines 608–769, `arXiv:2004.04032v1`):
Theorem 3.13 `(i)`–`(iv)` (`even_complete_ordering_repaired`, `even_complete_ordering_sidigraph`).

## Formalization notes
* **Theorem 3.13 `(i)`, `(ii)` (lines 626, 640, 659, 674)**: `E(D_n^s[2⁻, 4]) = 2 = E(D_n^s[2⁻, 2])`
  refutes strict `>` (`even_complete_ordering_tail_sidigraph_counterexample`).
* **Theorem 3.13 `(ii)(a)` (line 656)**: omits midpoint `((n - 3) / 2, -1, (n + 1) / 2, 1)`
  (`even_mod3_negPos_missing_midpoint_witness`).
* **Theorem 3.13 `(ii)(b)`, `(iii)(b)`, `(iv)(b)` (lines 667, 700, 702, 743, 749)**: typos
  `n - 12` (`→ n - 13`), `m - 4` (`→ n - 4`), `n - 10` (`→ n - 11`), `\bmod~2` (`→ \bmod~4`).
-/
public section
open scoped Real
namespace Papers.arxiv_2004_04032

/-- Parameters `(p, σ₁, q, σ₂)` of a pair of signed directed cycles. -/
abbrev SignedCyclePair := ℕ × ℤˣ × ℕ × ℤˣ
/-- Spectral energy of a signed cycle pair `(p, σ₁, q, σ₂)`. -/
noncomputable def signedPairEnergy (x : SignedCyclePair) : ℝ := pairEnergy x.1 x.2.1 x.2.2.1 x.2.2.2
/-- Definitional unfolding of `signedPairEnergy`. -/
theorem signedPairEnergy_def (x : SignedCyclePair) :
    signedPairEnergy x = pairEnergy x.1 x.2.1 x.2.2.1 x.2.2.2 := by rfl
/-- Evaluation of `signedPairEnergy` on an explicit quadruple `(p, σ₁, q, σ₂)`. -/
@[simp] theorem signedPairEnergy_mk (p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) :
    signedPairEnergy (p, σ₁, q, σ₂) = pairEnergy p σ₁ q σ₂ := by rfl
/-- Canonical connected bicyclic sidigraph on `Fin n` realizing a signed cycle pair `x`. -/
def signedPairSidigraph (n : ℕ) (x : SignedCyclePair) : Sidigraph (Fin n) :=
  disjointBicyclic n x.1 x.2.1 x.2.2.1 x.2.2.2
/-- Definitional unfolding of `signedPairSidigraph`. -/
theorem signedPairSidigraph_def (n : ℕ) (x : SignedCyclePair) :
    signedPairSidigraph n x = disjointBicyclic n x.1 x.2.1 x.2.2.1 x.2.2.2 := by rfl
/-- Evaluation of `signedPairSidigraph` on an explicit quadruple `(p, σ₁, q, σ₂)`. -/
@[simp] theorem signedPairSidigraph_mk (n p : ℕ) (σ₁ : ℤˣ) (q : ℕ) (σ₂ : ℤˣ) :
    signedPairSidigraph n (p, σ₁, q, σ₂) = disjointBicyclic n p σ₁ q σ₂ := by rfl
/-- Admissibility of `x = (p, σ₁, q, σ₂)` as two even cycles in an `n`-vertex bicyclic sidigraph. -/
def IsValidEvenPair (n : ℕ) (x : SignedCyclePair) : Prop :=
  2 ≤ x.1 ∧ 2 ≤ x.2.2.1 ∧ Even x.1 ∧ Even x.2.2.1 ∧ x.1 + x.2.2.1 ≤ n
/-- Equivalence characterization of `IsValidEvenPair`. -/
@[simp] theorem isValidEvenPair_iff (n : ℕ) (x : SignedCyclePair) :
    IsValidEvenPair n x ↔ 2 ≤ x.1 ∧ 2 ≤ x.2.2.1 ∧ Even x.1 ∧ Even x.2.2.1 ∧ x.1 + x.2.2.1 ≤ n :=
  by rfl
/-- Increasing the ambient vertex count preserves `IsValidEvenPair`. -/
theorem IsValidEvenPair.mono {m n : ℕ} {x : SignedCyclePair} (hmn : m ≤ n)
    (hx : IsValidEvenPair m x) : IsValidEvenPair n x := by
  rw [isValidEvenPair_iff] at hx ⊢; exact ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.trans hmn⟩
/-- Every valid even cycle pair realizes a connected `IsEvenBicyclic` sidigraph on `Fin n`. -/
theorem isEvenBicyclic_signedPairSidigraph {n : ℕ} {x : SignedCyclePair}
    (hx : IsValidEvenPair n x) : IsEvenBicyclic (signedPairSidigraph n x) := by
  rw [isValidEvenPair_iff] at hx; rw [signedPairSidigraph_def]
  exact isEvenBicyclic_disjointBicyclic hx.1 hx.2.1 hx.2.2.2.2 hx.2.2.1 hx.2.2.2.1 x.2.1 x.2.2.2
/-- For every valid even cycle pair `x`, `(signedPairSidigraph n x).energy = signedPairEnergy x`. -/
theorem energy_signedPairSidigraph {n : ℕ} {x : SignedCyclePair} (hx : IsValidEvenPair n x) :
    (signedPairSidigraph n x).energy = signedPairEnergy x := by
  rw [isValidEvenPair_iff] at hx; rw [signedPairSidigraph_def, signedPairEnergy_def, pairEnergy_def]
  exact energy_disjointBicyclic hx.1 hx.2.1 hx.2.2.2.2 x.2.1 x.2.2.2
/-- Mapping `(signedPairSidigraph n ·).energy` on valid pairs equals mapping `signedPairEnergy`. -/
theorem map_energy_signedPairSidigraph {n : ℕ} {L : List SignedCyclePair}
    (hL : ∀ x ∈ L, IsValidEvenPair n x) :
    (L.map fun x ↦ (signedPairSidigraph n x).energy) = L.map signedPairEnergy :=
  List.map_congr_left fun x hx ↦ energy_signedPairSidigraph (hL x hx)
/-- Transfers a `≥` energy chain on valid pairs to `Sidigraph.energy` on `IsEvenBicyclic` graphs. -/
theorem sidigraph_chain_ge_of_valid {n : ℕ} {L : List SignedCyclePair}
    (hc : (L.map signedPairEnergy).IsChain (· ≥ ·)) (hv : ∀ x ∈ L, IsValidEvenPair n x) :
    ((L.map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· ≥ ·)) ∧
    ∀ x ∈ L, IsEvenBicyclic (signedPairSidigraph n x) :=
  ⟨by rwa [map_energy_signedPairSidigraph hv],
    fun x hx ↦ isEvenBicyclic_signedPairSidigraph (hv x hx)⟩
/-- Transfers a `>` energy chain on valid pairs to `Sidigraph.energy` on `IsEvenBicyclic` graphs. -/
theorem sidigraph_chain_gt_of_valid {n : ℕ} {L : List SignedCyclePair}
    (hc : (L.map signedPairEnergy).IsChain (· > ·)) (hv : ∀ x ∈ L, IsValidEvenPair n x) :
    ((L.map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· > ·)) ∧
    ∀ x ∈ L, IsEvenBicyclic (signedPairSidigraph n x) :=
  ⟨by rwa [map_energy_signedPairSidigraph hv],
    fun x hx ↦ isEvenBicyclic_signedPairSidigraph (hv x hx)⟩
/-- Equality bridges `E[4, q^σ] = E[2, q^σ]`, `E[p, 2⁻] = E[2⁻, p]`, and `E[2⁻, 4] = E[2⁻, 2]`. -/
theorem signedPairEnergy_bridges (p q : ℕ) (σ : ℤˣ) :
    signedPairEnergy (4, 1, q, σ) = signedPairEnergy (2, 1, q, σ) ∧
    signedPairEnergy (p, 1, 2, -1) = signedPairEnergy (2, -1, p, 1) ∧
    signedPairEnergy (2, -1, 4, 1) = signedPairEnergy (2, -1, 2, 1) ∧
    signedPairEnergy (2, -1, 2, 1) > signedPairEnergy (2, -1, 2, -1) ∧
    signedPairEnergy (2, 1, 2, -1) > signedPairEnergy (2, -1, 2, -1) := by simp [pairEnergy_def]

private lemma head?_append_of_some {α : Type*} {l₁ l₂ : List α} {a : α}
    (h : l₁.head? = some a) : (l₁ ++ l₂).head? = some a := by cases l₁ <;> simp_all
private lemma getLast?_append_of_some {α : Type*} {l₁ l₂ : List α} {b : α}
    (h : l₂.getLast? = some b) : (l₁ ++ l₂).getLast? = some b := by
  rw [List.getLast?_append_of_ne_nil _ (by intro e; simp [e] at h), h]
private def ChainSpec (n : ℕ) (R : ℝ → ℝ → Prop) (L : List SignedCyclePair)
    (u v : SignedCyclePair) : Prop :=
  (L.map signedPairEnergy).IsChain R ∧ L.head? = some u ∧ L.getLast? = some v ∧
    ∀ x ∈ L, IsValidEvenPair n x
private lemma ChainSpec.to_ge {n : ℕ} {L : List SignedCyclePair} {u v : SignedCyclePair}
    (h : ChainSpec n (· > ·) L u v) : ChainSpec n (· ≥ ·) L u v :=
  ⟨h.1.imp fun _ _ hlt ↦ le_of_lt hlt, h.2.1, h.2.2.1, h.2.2.2⟩
private lemma ChainSpec.mono {m n : ℕ} {R : ℝ → ℝ → Prop} {L : List SignedCyclePair}
    {u v : SignedCyclePair} (hmn : m ≤ n) (h : ChainSpec m R L u v) : ChainSpec n R L u v :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx ↦ (h.2.2.2 x hx).mono hmn⟩
private lemma ChainSpec.append {n : ℕ} {R : ℝ → ℝ → Prop} {L₁ L₂ : List SignedCyclePair}
    {u m₁ m₂ v : SignedCyclePair} (h₁ : ChainSpec n R L₁ u m₁) (h₂ : ChainSpec n R L₂ m₂ v)
    (hm : R (signedPairEnergy m₁) (signedPairEnergy m₂)) : ChainSpec n R (L₁ ++ L₂) u v := by
  refine ⟨?_, head?_append_of_some h₁.2.1, getLast?_append_of_some h₂.2.2.1,
    fun x hx ↦ (List.mem_append.mp hx).elim (h₁.2.2.2 x) (h₂.2.2.2 x)⟩
  rw [List.map_append]; refine h₁.1.append h₂.1 fun x hx y hy ↦ ?_
  rw [List.getLast?_map, h₁.2.2.1] at hx; rw [List.head?_map, h₂.2.1] at hy
  simp only [Option.map_some, Option.mem_some] at hx hy; subst hx; subst hy; exact hm
private lemma chain_gt_lt : ∀ {a : ℝ} {t : List ℝ}, (a :: t).IsChain (· > ·) → ∀ y ∈ t, y < a
  | _, [], _, _, hy => by simp at hy
  | _, _ :: _, h, _, hy => (List.mem_cons.mp hy).elim (· ▸ (List.isChain_cons_cons.mp h).1)
    fun s ↦ (chain_gt_lt (List.isChain_cons_cons.mp h).2 _ s).trans (List.isChain_cons_cons.mp h).1
private lemma nodup_of_chain_gt_pair :
    ∀ {L : List SignedCyclePair}, (L.map signedPairEnergy).IsChain (· > ·) → L.Nodup
  | [], _ => List.nodup_nil
  | _ :: t, h => List.nodup_cons.mpr ⟨fun m ↦ lt_irrefl _ (chain_gt_lt h _ (List.mem_map_of_mem m)),
    nodup_of_chain_gt_pair
      (by cases t with | nil => simp | cons _ _ => exact (List.isChain_cons_cons.mp h).2)⟩
private lemma valid_even_of_mod (n p q : ℕ) (σ₁ σ₂ : ℤˣ)
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hep : p % 2 = 0) (heq : q % 2 = 0) (hpq : p + q ≤ n) :
    IsValidEvenPair n (p, σ₁, q, σ₂) :=
  (isValidEvenPair_iff n _).mpr ⟨hp, hq, Nat.even_iff.mpr hep, Nat.even_iff.mpr heq, hpq⟩
private lemma cspec_singleton {n : ℕ} {R : ℝ → ℝ → Prop} {x : SignedCyclePair}
    (hx : IsValidEvenPair n x) : ChainSpec n R [x] x x :=
  ⟨by simp, rfl, rfl, fun y hy ↦ List.mem_singleton.mp hy ▸ hx⟩
private lemma cspec_22nn {n : ℕ} (hn : 4 ≤ n) {R : ℝ → ℝ → Prop} :
    ChainSpec n R [(2, -1, 2, -1)] (2, -1, 2, -1) (2, -1, 2, -1) :=
  cspec_singleton (valid_even_of_mod n 2 2 (-1) (-1) le_rfl le_rfl rfl rfl hn)
private lemma posCycleEnergy_lt_of_mod2 {a b : ℕ} (ha2 : 2 ≤ a) (hab : a < b)
    (ha : a % 4 = 2) (hb : b % 4 = 2) : posCycleEnergy a < posCycleEnergy b := by
  rw [posCycleEnergy_eq_csc_of_mod_four_eq_two ha, posCycleEnergy_eq_csc_of_mod_four_eq_two hb,
    show (2 : ℝ) / Real.sin (π / a) = 2 * (1 / Real.sin (π / a)) by ring,
    show (2 : ℝ) / Real.sin (π / b) = 2 * (1 / Real.sin (π / b)) by ring]
  have h := inv_sin_pi_div_strictMonoOn (show (2 : ℝ) ≤ a by exact_mod_cast ha2)
    (show (2 : ℝ) ≤ b by exact_mod_cast (by omega : 2 ≤ b)) (by exact_mod_cast hab)
  dsimp only at h; linarith
private lemma posCycleEnergy_lt_of_mod0 {a b : ℕ} (ha4 : 4 ≤ a) (hab : a < b)
    (ha : a % 4 = 0) (hb : b % 4 = 0) : posCycleEnergy a < posCycleEnergy b := by
  rw [posCycleEnergy_eq_cot_of_mod_four_eq_zero ha, posCycleEnergy_eq_cot_of_mod_four_eq_zero hb]
  have h := cot_pi_div_strictMonoOn (show (2 : ℝ) ≤ a by exact_mod_cast (by omega : 2 ≤ a))
    (show (2 : ℝ) ≤ b by exact_mod_cast (by omega : 2 ≤ b)) (by exact_mod_cast hab)
  dsimp only at h; linarith
private lemma down_pair_pack {n a b : ℕ} (hab : b ≤ a) (hm : (a - b) % 4 = 0)
    (f : ℕ → SignedCyclePair) (E : ℕ → ℝ) (hE : ∀ q, signedPairEnergy (f q) = E q)
    (hmono : ∀ {x y : ℕ}, b ≤ y → y < x → (y - b) % 4 = 0 → (x - b) % 4 = 0 → E y < E x)
    (hv : ∀ q, b ≤ q → q ≤ a → (q - b) % 4 = 0 → IsValidEvenPair n (f q)) :
    ChainSpec n (· > ·) ((stepFourDown a b).map f) (f a) (f b) := by
  refine ⟨?_, by rw [List.head?_map, stepFourDown_head? hab hm]; rfl,
    by rw [List.getLast?_map, stepFourDown_getLast? hab]; rfl, fun x hx ↦ ?_⟩
  · rw [List.map_map, List.isChain_map]
    exact (stepFourDown_isChain_gt a b).imp_of_mem_imp fun {x y} hx hy hxy ↦ by
      rcases mem_stepFourDown.mp hx with ⟨_, _, hxm⟩
      rcases mem_stepFourDown.mp hy with ⟨hyb, _, hym⟩
      dsimp only [Function.comp_apply]; rw [hE x, hE y]; exact hmono hyb hxy hym hxm
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
    rcases mem_stepFourDown.mp hq with ⟨h1, h2, h3⟩; exact hv q h1 h2 h3
private lemma down_pos_mod2_pack {n a : ℕ} (ha2 : 2 ≤ a) (hm : (a - 2) % 4 = 0)
    (f : ℕ → SignedCyclePair) (hE : ∀ q, signedPairEnergy (f q) = posCycleEnergy q)
    (hv : ∀ q, 2 ≤ q → q ≤ a → q % 4 = 2 → IsValidEvenPair n (f q)) :
    ChainSpec n (· > ·) ((stepFourDown a 2).map f) (f a) (f 2) :=
  down_pair_pack ha2 hm f posCycleEnergy hE
    (fun hy2 hxy _ _ ↦ posCycleEnergy_lt_of_mod2 hy2 hxy (by omega) (by omega))
    (fun q hq2 hqa _ ↦ hv q hq2 hqa (by omega))
private lemma half_diag_pack {n a₁ b₁ a₂ b₂ : ℕ} (σ₁ σ₂ : ℤˣ) {E : ℕ → ℝ}
    (hE : ∀ r, signedPairEnergy (r, σ₁, n - r, σ₂) = E r)
    (hch : ((stepFourUp a₁ b₁ ++ stepFourDown a₂ b₂).map E).IsChain (· > ·))
    (h₁ : a₁ ≤ b₁) (h₂ : b₂ ≤ a₂) (hne : n % 2 = 0) (ha₁ : 2 ≤ a₁) (hb₂ : 2 ≤ b₂)
    (hb₁n : b₁ + 2 ≤ n) (ha₂n : a₂ + 2 ≤ n) (he₁ : a₁ % 2 = 0) (he₂ : b₂ % 2 = 0) :
    ChainSpec n (· > ·) ((stepFourUp a₁ b₁ ++ stepFourDown a₂ b₂).map fun r ↦ (r, σ₁, n - r, σ₂))
      (a₁, σ₁, n - a₁, σ₂) (b₂, σ₁, n - b₂, σ₂) := by
  have hmap : (((stepFourUp a₁ b₁ ++ stepFourDown a₂ b₂).map fun r ↦ (r, σ₁, n - r, σ₂)).map
      signedPairEnergy) = (stepFourUp a₁ b₁ ++ stepFourDown a₂ b₂).map E := by
    simp [Function.comp_def, hE]
  refine ⟨hmap ▸ hch, by rw [List.head?_map, head?_append_of_some (stepFourUp_head? h₁)]; rfl,
    by rw [List.getLast?_map, getLast?_append_of_some (stepFourDown_getLast? h₂)]; rfl,
    fun x hx ↦ ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
  have hr' : 2 ≤ r ∧ r + 2 ≤ n ∧ r % 2 = 0 := (List.mem_append.mp hr).elim
    (fun u ↦ by rcases mem_stepFourUp.mp u with ⟨_, _, _⟩; omega)
    (fun d ↦ by rcases mem_stepFourDown.mp d with ⟨_, _, _⟩; omega)
  exact valid_even_of_mod n r (n - r) σ₁ σ₂ hr'.1 (by omega) hr'.2.2 (by omega) (by omega)
private lemma up_pos_neg_pack {m n : ℕ} (hm4 : 4 ≤ m) (hm0 : m % 4 = 0) (hmn : m ≤ n) :
    ChainSpec n (· > ·) ((stepFourUp 2 (m - 2)).map fun r ↦ (r, 1, m - r, -1))
      (2, 1, m - 2, -1) (m - 2, 1, 2, -1) := by
  refine ⟨?_, by rw [List.head?_map, stepFourUp_head? (by omega)]; rfl,
    by rw [List.getLast?_map, stepFourUp_getLast? (by omega) (by omega)]
       simp [show m - (m - 2) = 2 by omega], fun x hx ↦ ?_⟩
  · rcases show m = 4 ∨ 8 ≤ m by omega with rfl | hm8
    · simp [show stepFourUp 2 (4 - 2) = [2] by decide]
    · have hmap : (((stepFourUp 2 (m - 2)).map fun r ↦ (r, (1 : ℤˣ), m - r, (-1 : ℤˣ))).map
          signedPairEnergy) = (stepFourUp 2 (m - 2)).map
          fun r ↦ posCycleEnergy r + negCycleEnergy (m - r) := by simp [Function.comp_def]
      exact hmap ▸ l2_part2 (by omega) hm0
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; rcases mem_stepFourUp.mp hr with ⟨hr2, _, _⟩
    exact valid_even_of_mod n r (m - r) 1 (-1) hr2 (by omega) (by omega) (by omega) (by omega)
private lemma mem_map_up {a b r : ℕ} (f : ℕ → SignedCyclePair) (h1 : a ≤ r) (h2 : r ≤ b)
    (hm : (r - a) % 4 = 0) : f r ∈ (stepFourUp a b).map f :=
  List.mem_map.mpr ⟨r, mem_stepFourUp.mpr ⟨h1, h2, hm⟩, rfl⟩
private lemma mem_up_eq {a b r : ℕ} {x : SignedCyclePair} (f : ℕ → SignedCyclePair)
    (h1 : a ≤ r) (h2 : r ≤ b) (hm : (r - a) % 4 = 0) (hx : f r = x) :
    x ∈ (stepFourUp a b).map f := hx ▸ mem_map_up f h1 h2 hm
private lemma mem_map_down {a b r : ℕ} (f : ℕ → SignedCyclePair) (h1 : b ≤ r) (h2 : r ≤ a)
    (hm : (r - b) % 4 = 0) : f r ∈ (stepFourDown a b).map f :=
  List.mem_map.mpr ⟨r, mem_stepFourDown.mpr ⟨h1, h2, hm⟩, rfl⟩
private lemma mem_half_split {a₁ b₁ a₂ b₂ r : ℕ} (f : ℕ → SignedCyclePair)
    (h : (a₁ ≤ r ∧ r ≤ b₁ ∧ (r - a₁) % 4 = 0) ∨ (b₂ ≤ r ∧ r ≤ a₂ ∧ (r - b₂) % 4 = 0)) :
    f r ∈ (stepFourUp a₁ b₁ ++ stepFourDown a₂ b₂).map f :=
  List.mem_map.mpr ⟨r, List.mem_append.mpr (h.imp mem_stepFourUp.mpr mem_stepFourDown.mpr), rfl⟩

/-- Positive-negative half-diagonal segment for `n ≡ 2 (mod 4)` (`5 < n`). -/
def evenMod2DiagPosNeg (n : ℕ) : List SignedCyclePair :=
  if n ≤ 6 then [(2, 1, n - 2, -1), (4, 1, n - 4, -1)]
  else if (n / 2 - 3) % 4 = 2 then
    (stepFourUp 2 (n / 2 - 3) ++ stepFourDown (n / 2 - 1) 4).map fun r ↦ (r, 1, n - r, -1)
  else (stepFourUp 2 (n / 2 - 1) ++ stepFourDown (n / 2 - 3) 4).map fun r ↦ (r, 1, n - r, -1)
/-- Sub-diagonal `(r, 1, n - 2 - r, -1)` segment (`r ∈ [2, n - 4]`, `r ≡ 2 mod 4`). -/
def evenMod2SubDiag (n : ℕ) : List SignedCyclePair :=
  (stepFourUp 2 (n - 4)).map fun r ↦ (r, 1, n - 2 - r, -1)
/-- Descending `(2, -1, q, 1)` tail (`q ∈ [2, n - 4]`, `q ≡ 2 mod 4`) plus `(2, -1, 2, -1)`. -/
def evenMod2Tail₁ (n : ℕ) : List SignedCyclePair :=
  ((stepFourDown (n - 4) 2).map fun q ↦ (2, -1, q, 1)) ++ [(2, -1, 2, -1)]
/-- First complete even-cycle chain for `n ≡ 2 (mod 4)` (`5 < n`). -/
def evenMod2Chain₁ (n : ℕ) : List SignedCyclePair :=
  evenMod2DiagPosNeg n ++ evenMod2SubDiag n ++ evenMod2Tail₁ n
/-- Negative-positive half-diagonal segment for `n ≡ 2 (mod 4)` (`5 < n`). -/
def evenMod2DiagNegPos (n : ℕ) : List SignedCyclePair :=
  if n ≤ 6 then [(4, -1, n - 4, 1), (2, -1, n - 2, 1)]
  else if (n / 2 - 3) % 4 = 2 then
    (stepFourUp 4 (n / 2 - 1) ++ stepFourDown (n / 2 - 3) 2).map fun r ↦ (r, -1, n - r, 1)
  else (stepFourUp 4 (n / 2 - 3) ++ stepFourDown (n / 2 - 1) 2).map fun r ↦ (r, -1, n - r, 1)
/-- Single duplicate-free strictly decreasing negative-positive chain for `n ≡ 2 (mod 4)`. -/
def evenMod2StrictNegPos (n : ℕ) : List SignedCyclePair :=
  evenMod2DiagNegPos n ++ if 10 ≤ n then (stepFourDown (n - 6) 4).map fun q ↦ (2, -1, q, 1) else []
/-- Repaired second complete even-cycle chain for `n ≡ 2 (mod 4)` (`5 < n`). -/
def evenMod2Chain₂ (n : ℕ) : List SignedCyclePair :=
  evenMod2StrictNegPos n ++ [(2, -1, 2, 1), (2, -1, 2, -1)]
/-- First complete even-cycle chain for `n ≡ 3 (mod 4)` (`5 < n`). -/
def evenMod3Chain₁ (n : ℕ) : List SignedCyclePair := evenMod2Chain₁ (n - 1)
/-- Single strictly decreasing negative-positive chain for `n ≡ 3 (mod 4)` (`5 < n`). -/
def evenMod3StrictNegPos (n : ℕ) : List SignedCyclePair := evenMod2StrictNegPos (n - 1)
/-- Repaired second complete even-cycle chain for `n ≡ 3 (mod 4)` (`5 < n`). -/
def evenMod3Chain₂ (n : ℕ) : List SignedCyclePair := evenMod2Chain₂ (n - 1)
/-- Third single strictly decreasing segment of `evenMod0Chain₁ n` down to `(2, -1, 2, -1)`. -/
def evenMod0Chain₁Seg₃ (n : ℕ) : List SignedCyclePair :=
  ((stepFourUp 2 (n - 6)).map fun r ↦ (r, 1, n - 4 - r, -1)) ++
    (if 12 ≤ n then (stepFourDown (n - 10) 2).map fun r ↦ (r, 1, 2, -1) else []) ++ [(2, -1, 2, -1)]
/-- First complete even-cycle chain for `n ≡ 0 (mod 4)` (`5 < n`). -/
def evenMod0Chain₁ (n : ℕ) : List SignedCyclePair :=
  ((stepFourDown (n - 4) 4).map fun r ↦ (r, 1, n - r, -1)) ++
    evenMod2DiagPosNeg (n - 2) ++ evenMod0Chain₁Seg₃ n
/-- Second complete even-cycle chain for `n ≡ 0 (mod 4)` (`5 < n`). -/
def evenMod0Chain₂ (n : ℕ) : List SignedCyclePair :=
  ((stepFourUp 2 (n - 2)).map fun r ↦ (r, 1, n - r, -1)) ++
    (((stepFourDown (n - 2) 2).map fun q ↦ (2, -1, q, 1)) ++ [(2, -1, 2, -1)])
/-- Negative-negative half-diagonal segment for `n ≡ 0 (mod 4)` (`5 < n`). -/
def evenMod0DiagNegNeg (n : ℕ) : List SignedCyclePair :=
  (if (n / 2) % 4 = 0 then stepFourUp 4 (n / 2) ++ stepFourDown (n / 2 - 2) 2
   else stepFourUp 4 (n / 2 - 2) ++ stepFourDown (n / 2) 2).map fun r ↦ (r, -1, n - r, -1)
/-- Third complete even-cycle chain (single strictly decreasing negative-negative progression). -/
def evenMod0Chain₃ (n : ℕ) : List SignedCyclePair :=
  evenMod0DiagNegNeg n ++ ((stepFourDown (n - 6) 2).map fun q ↦ (2, -1, q, -1))
/-- First complete even-cycle chain for `n ≡ 1 (mod 4)` (`5 < n`). -/
def evenMod1Chain₁ (n : ℕ) : List SignedCyclePair := evenMod0Chain₁ (n - 1)
/-- Second complete even-cycle chain for `n ≡ 1 (mod 4)`, strictly decreasing throughout. -/
def evenMod1Chain₂ (n : ℕ) : List SignedCyclePair :=
  ((stepFourUp 2 (n - 3)).map fun r ↦ (r, 1, n - 1 - r, -1)) ++
    ((stepFourDown (n - 7) 2).map fun r ↦ (r, 1, 2, -1)) ++ [(2, -1, 2, -1)]
/-- Third complete even-cycle chain for `n ≡ 1 (mod 4)` (`5 < n`). -/
def evenMod1Chain₃ (n : ℕ) : List SignedCyclePair := evenMod0Chain₃ (n - 1)

private lemma diag_posNeg_pack {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) :
    ChainSpec n (· > ·) (evenMod2DiagPosNeg n) (2, 1, n - 2, -1) (4, 1, n - 4, -1) := by
  rw [evenMod2DiagPosNeg]; split_ifs with hn6 hmid
  · obtain rfl : n = 6 := by omega
    have v2 := valid_even_of_mod 6 2 4 1 (-1) le_rfl (by decide) rfl rfl le_rfl
    have v4 := valid_even_of_mod 6 4 2 1 (-1) (by decide) le_rfl rfl rfl le_rfl
    exact (cspec_singleton v2).append (cspec_singleton v4) (by simp)
  · exact half_diag_pack 1 (-1) (by simp) (l1_posNeg_chain_i hn5 hn4 hmid) (by omega) (by omega)
      (by omega) le_rfl (by decide) (by omega) (by omega) rfl rfl
  · have hch := l1_posNeg_chain_ii hn5 hn4 (by omega)
    simp only [show 14 ≤ n by omega, ↓reduceIte] at hch
    exact half_diag_pack 1 (-1) (by simp) hch (by omega) (by omega) (by omega) le_rfl (by decide)
      (by omega) (by omega) rfl rfl
private lemma tail1_pack {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) :
    ChainSpec n (· > ·) (evenMod2Tail₁ n) (2, -1, n - 4, 1) (2, -1, 2, -1) := by
  rw [evenMod2Tail₁]
  exact (down_pos_mod2_pack (by omega) (by omega) (fun q ↦ (2, -1, q, 1)) (by simp)
    (fun q hq2 _ _ ↦ valid_even_of_mod n 2 q (-1) 1 le_rfl hq2 rfl (by omega) (by omega))).append
    (cspec_22nn (by omega)) (signedPairEnergy_bridges 2 2 1).2.2.2.1

/-- Strict segment chains, complete ordering, endpoints, and admissibility of `evenMod2Chain₁ n`. -/
theorem evenMod2Chain₁_ordering {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) :
    ((evenMod2DiagPosNeg n).map signedPairEnergy).IsChain (· > ·) ∧
    ((evenMod2SubDiag n).map signedPairEnergy).IsChain (· > ·) ∧
    ((evenMod2Tail₁ n).map signedPairEnergy).IsChain (· > ·) ∧
    ((evenMod2Chain₁ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
    (evenMod2Chain₁ n).head? = some (2, 1, n - 2, -1) ∧
    (evenMod2Chain₁ n).getLast? = some (2, -1, 2, -1) ∧
    ∀ x ∈ evenMod2Chain₁ n, IsValidEvenPair n x := by
  have s1 := diag_posNeg_pack hn5 hn4; have s3 := tail1_pack hn5 hn4
  have s2 := up_pos_neg_pack (m := n - 2) (n := n) (by omega) (by omega) (by omega)
  rw [show n - 2 - 2 = n - 4 by omega, ← evenMod2SubDiag] at s2
  have sc : ChainSpec n (· ≥ ·) (evenMod2Chain₁ n) (2, 1, n - 2, -1) (2, -1, 2, -1) := by
    rw [evenMod2Chain₁]; exact (s1.to_ge.append s2.to_ge
      (signedPairEnergy_bridges (n - 4) (n - 4) (-1)).1.ge).append s3.to_ge
      (signedPairEnergy_bridges (n - 4) (n - 4) (-1)).2.1.ge
  exact ⟨s1.1, s2.1, s3.1, sc.1, sc.2.1, sc.2.2.1, sc.2.2.2⟩
/-- Single duplicate-free strictly decreasing ordering of `evenMod2StrictNegPos n`. -/
theorem evenMod2StrictNegPos_chain_gt {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) :
    ((evenMod2DiagNegPos n).map signedPairEnergy).IsChain (· > ·) ∧
    ((evenMod2StrictNegPos n).map signedPairEnergy).IsChain (· > ·) ∧
    (evenMod2StrictNegPos n).Nodup ∧ (evenMod2StrictNegPos n).head? = some (4, -1, n - 4, 1) ∧
    (evenMod2StrictNegPos n).getLast? = some (2, -1, 4, 1) ∧
    ∀ x ∈ evenMod2StrictNegPos n, IsValidEvenPair n x := by
  have s1 : ChainSpec n (· > ·) (evenMod2DiagNegPos n) (4, -1, n - 4, 1) (2, -1, n - 2, 1) := by
    rw [evenMod2DiagNegPos]; split_ifs with hn6 hmid
    · obtain rfl : n = 6 := by omega
      have v4 := valid_even_of_mod 6 4 2 (-1) 1 (by decide) le_rfl rfl rfl le_rfl
      have v2 := valid_even_of_mod 6 2 4 (-1) 1 le_rfl (by decide) rfl rfl le_rfl
      exact (cspec_singleton v4).append (cspec_singleton v2) (by simp)
    · exact half_diag_pack (-1) 1 (by simp) (l1_negPos_chain_i hn5 hn4 hmid) (by omega) (by omega)
        (by omega) (by decide) le_rfl (by omega) (by omega) rfl rfl
    · have hch := l1_negPos_chain_ii hn5 hn4 (by omega)
      simp only [show 14 ≤ n by omega, ↓reduceIte] at hch
      exact half_diag_pack (-1) 1 (by simp) hch (by omega) (by omega) (by omega) (by decide) le_rfl
        (by omega) (by omega) rfl rfl
  have sm : ChainSpec n (· > ·) (evenMod2StrictNegPos n) (4, -1, n - 4, 1) (2, -1, 4, 1) := by
    rw [evenMod2StrictNegPos]; split_ifs with hn10
    · refine s1.append (down_pair_pack (by omega) (by omega) (fun q ↦ (2, -1, q, 1)) posCycleEnergy
        (by simp) (fun hy4 hxy _ _ ↦ posCycleEnergy_lt_of_mod0 hy4 hxy (by omega) (by omega))
        fun q _ _ _ ↦ valid_even_of_mod n 2 q (-1) 1 le_rfl (by omega) rfl (by omega) (by omega)) ?_
      simp only [signedPairEnergy_mk, pairEnergy_neg_pos, negCycleEnergy_two, zero_add]
      exact posCycleEnergy_lt_of_mod0 (by omega) (by omega) (by omega) (by omega)
    · obtain rfl : n = 6 := by omega
      simpa only [List.append_nil] using s1
  exact ⟨s1.1, sm.1, nodup_of_chain_gt_pair sm.1, sm.2.1, sm.2.2.1, sm.2.2.2⟩
/-- Complete repaired ordering, endpoints, and admissibility of `evenMod2Chain₂ n`. -/
theorem evenMod2Chain₂_ordering {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) :
    ((evenMod2Chain₂ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
    (evenMod2Chain₂ n).head? = some (4, -1, n - 4, 1) ∧
    (evenMod2Chain₂ n).getLast? = some (2, -1, 2, -1) ∧
    ∀ x ∈ evenMod2Chain₂ n, IsValidEvenPair n x := by
  obtain ⟨-, hc1, -, hh1, hl1, hv1⟩ := evenMod2StrictNegPos_chain_gt hn5 hn4
  have s1 : ChainSpec n (· > ·) (evenMod2StrictNegPos n) (4, -1, n - 4, 1) (2, -1, 4, 1) :=
    ⟨hc1, hh1, hl1, hv1⟩
  have s2 := (cspec_singleton (R := (· ≥ ·))
    (valid_even_of_mod n 2 2 (-1) 1 le_rfl le_rfl rfl rfl (by omega))).append
    (cspec_22nn (by omega)) (signedPairEnergy_bridges 2 2 1).2.2.2.1.le
  have sc : ChainSpec n (· ≥ ·) (evenMod2Chain₂ n) (4, -1, n - 4, 1) (2, -1, 2, -1) := by
    rw [evenMod2Chain₂]; exact s1.to_ge.append s2 (signedPairEnergy_bridges 2 2 1).2.2.1.ge
  exact ⟨sc.1, sc.2.1, sc.2.2.1, sc.2.2.2⟩
/-- Complete repaired ordering, strict subchain, and admissibility for `n ≡ 3 (mod 4)`. -/
theorem evenMod3_ordering {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 3) :
    ((evenMod3Chain₁ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
    (evenMod3Chain₁ n).head? = some (2, 1, n - 3, -1) ∧
    (evenMod3Chain₁ n).getLast? = some (2, -1, 2, -1) ∧
    (∀ x ∈ evenMod3Chain₁ n, IsValidEvenPair n x) ∧
    ((evenMod3StrictNegPos n).map signedPairEnergy).IsChain (· > ·) ∧
    (evenMod3StrictNegPos n).Nodup ∧ (evenMod3StrictNegPos n).head? = some (4, -1, n - 5, 1) ∧
    (evenMod3StrictNegPos n).getLast? = some (2, -1, 4, 1) ∧
    (∀ x ∈ evenMod3StrictNegPos n, IsValidEvenPair n x) ∧
    ((evenMod3Chain₂ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
    (evenMod3Chain₂ n).head? = some (4, -1, n - 5, 1) ∧
    (evenMod3Chain₂ n).getLast? = some (2, -1, 2, -1) ∧
    (∀ x ∈ evenMod3Chain₂ n, IsValidEvenPair n x) := by
  obtain ⟨-, -, -, c1, h1, l1, v1⟩ := evenMod2Chain₁_ordering (n := n - 1) (by omega) (by omega)
  obtain ⟨-, cs, nds, hs, ls, vs⟩ :=
    evenMod2StrictNegPos_chain_gt (n := n - 1) (by omega) (by omega)
  obtain ⟨c2, h2, l2, v2⟩ := evenMod2Chain₂_ordering (n := n - 1) (by omega) (by omega)
  rw [evenMod3Chain₁, evenMod3StrictNegPos, evenMod3Chain₂]
  rw [show n - 1 - 2 = n - 3 by omega] at h1; rw [show n - 1 - 4 = n - 5 by omega] at hs h2
  exact ⟨c1, h1, l1, fun x hx ↦ (v1 x hx).mono (Nat.sub_le n 1), cs, nds, hs, ls,
    fun x hx ↦ (vs x hx).mono (Nat.sub_le n 1), c2, h2, l2,
    fun x hx ↦ (v2 x hx).mono (Nat.sub_le n 1)⟩
/-- Strict segment chains, complete ordering, endpoints, and admissibility of `evenMod0Chain₁ n`. -/
theorem evenMod0Chain₁_ordering {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0) :
    (((stepFourDown (n - 4) 4).map fun r ↦ (r, (1 : ℤˣ), n - r, (-1 : ℤˣ))).map
      signedPairEnergy).IsChain (· > ·) ∧
    ((evenMod0Chain₁Seg₃ n).map signedPairEnergy).IsChain (· > ·) ∧
    ((evenMod0Chain₁ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
    (evenMod0Chain₁ n).head? = some (n - 4, 1, 4, -1) ∧
    (evenMod0Chain₁ n).getLast? = some (2, -1, 2, -1) ∧
    ∀ x ∈ evenMod0Chain₁ n, IsValidEvenPair n x := by
  have hmap1 : (((stepFourDown (n - 4) 4).map fun r ↦ (r, (1 : ℤˣ), n - r, (-1 : ℤˣ))).map
      signedPairEnergy) = (stepFourDown (n - 4) 4).map
      fun r ↦ posCycleEnergy r + negCycleEnergy (n - r) := by simp [Function.comp_def]
  have s1 : ChainSpec n (· > ·) ((stepFourDown (n - 4) 4).map fun r ↦ (r, 1, n - r, -1))
      (n - 4, 1, 4, -1) (4, 1, n - 4, -1) := by
    refine ⟨hmap1 ▸ l2_part1 hn5 hn4,
      by rw [List.head?_map, stepFourDown_head? (by omega) (by omega)]
         simp [show n - (n - 4) = 4 by omega],
      by rw [List.getLast?_map, stepFourDown_getLast? (by omega)]; rfl, fun x hx ↦ ?_⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; rcases mem_stepFourDown.mp hr with ⟨_, _, _⟩
    exact valid_even_of_mod n r (n - r) 1 (-1) (by omega) (by omega) (by omega) (by omega)
      (by omega)
  have s2 := (diag_posNeg_pack (n := n - 2) (by omega) (by omega)).mono (n := n) (by omega)
  rw [show n - 2 - 2 = n - 4 by omega, show n - 2 - 4 = n - 6 by omega] at s2
  have sA := up_pos_neg_pack (m := n - 4) (n := n) (by omega) (by omega) (by omega)
  rw [show n - 4 - 2 = n - 6 by omega] at sA
  have sAB : ChainSpec n (· > ·) (((stepFourUp 2 (n - 6)).map fun r ↦ (r, 1, n - 4 - r, -1)) ++
      if 12 ≤ n then (stepFourDown (n - 10) 2).map fun r ↦ (r, 1, 2, -1) else [])
      (2, 1, n - 6, -1) (2, 1, 2, -1) := by
    split_ifs with hn12
    · refine sA.append (down_pos_mod2_pack (by omega) (by omega) (fun r ↦ (r, 1, 2, -1)) (by simp)
        (fun r hr2 _ _ ↦ valid_even_of_mod n r 2 1 (-1) hr2 le_rfl (by omega) rfl (by omega))) ?_
      simp only [signedPairEnergy_mk, pairEnergy_pos_neg, negCycleEnergy_two, add_zero]
      exact posCycleEnergy_lt_of_mod2 (by omega) (by omega) (by omega) (by omega)
    · obtain rfl : n = 8 := by omega
      simpa only [List.append_nil] using sA
  have s3 : ChainSpec n (· > ·) (evenMod0Chain₁Seg₃ n) (2, 1, n - 6, -1) (2, -1, 2, -1) := by
    rw [evenMod0Chain₁Seg₃]
    exact sAB.append (cspec_22nn (by omega)) (signedPairEnergy_bridges 2 2 1).2.2.2.2
  have sc : ChainSpec n (· ≥ ·) (evenMod0Chain₁ n) (n - 4, 1, 4, -1) (2, -1, 2, -1) := by
    rw [evenMod0Chain₁]; exact (s1.to_ge.append s2.to_ge
      (signedPairEnergy_bridges (n - 4) (n - 4) (-1)).1.ge).append s3.to_ge
      (signedPairEnergy_bridges (n - 6) (n - 6) (-1)).1.ge
  exact ⟨s1.1, s3.1, sc.1, sc.2.1, sc.2.2.1, sc.2.2.2⟩
/-- Strict segment chains and complete ordering of `evenMod0Chain₂ n`. -/
theorem evenMod0Chain₂_ordering {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0) :
    (((stepFourUp 2 (n - 2)).map fun r ↦ (r, (1 : ℤˣ), n - r, (-1 : ℤˣ))).map
      signedPairEnergy).IsChain (· > ·) ∧
    ((evenMod0Chain₂ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
    (evenMod0Chain₂ n).head? = some (2, 1, n - 2, -1) ∧
    (evenMod0Chain₂ n).getLast? = some (2, -1, 2, -1) ∧
    ∀ x ∈ evenMod0Chain₂ n, IsValidEvenPair n x := by
  have s1 := up_pos_neg_pack (m := n) (n := n) (by omega) hn4 le_rfl
  have s2 := (down_pos_mod2_pack (n := n) (a := n - 2) (by omega) (by omega)
    (fun q ↦ (2, -1, q, 1)) (by simp)
    (fun q hq2 _ _ ↦ valid_even_of_mod n 2 q (-1) 1 le_rfl hq2 rfl (by omega) (by omega))).append
    (cspec_22nn (by omega)) (signedPairEnergy_bridges 2 2 1).2.2.2.1
  have sc : ChainSpec n (· ≥ ·) (evenMod0Chain₂ n) (2, 1, n - 2, -1) (2, -1, 2, -1) := by
    rw [evenMod0Chain₂]
    exact s1.to_ge.append s2.to_ge (signedPairEnergy_bridges (n - 2) (n - 2) (-1)).2.1.ge
  exact ⟨s1.1, sc.1, sc.2.1, sc.2.2.1, sc.2.2.2⟩
/-- Single duplicate-free strictly decreasing ordering of `evenMod0Chain₃ n`. -/
theorem evenMod0Chain₃_chain_gt {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0) :
    ((evenMod0DiagNegNeg n).map signedPairEnergy).IsChain (· > ·) ∧
    ((evenMod0Chain₃ n).map signedPairEnergy).IsChain (· > ·) ∧
    (evenMod0Chain₃ n).Nodup ∧ (evenMod0Chain₃ n).head? = some (4, -1, n - 4, -1) ∧
    (evenMod0Chain₃ n).getLast? = some (2, -1, 2, -1) ∧
    ∀ x ∈ evenMod0Chain₃ n, IsValidEvenPair n x := by
  have s1 : ChainSpec n (· > ·) (evenMod0DiagNegNeg n) (4, -1, n - 4, -1) (2, -1, n - 2, -1) := by
    rw [evenMod0DiagNegNeg]; split_ifs with hmid
    · exact half_diag_pack (-1) (-1) (by simp) (lem12_chain_i hn5 hn4 hmid) (by omega) (by omega)
        (by omega) (by decide) le_rfl (by omega) (by omega) rfl rfl
    · exact half_diag_pack (-1) (-1) (by simp) (lem12_chain_ii hn5 hn4 (by omega)) (by omega)
        (by omega) (by omega) (by decide) le_rfl (by omega) (by omega) rfl rfl
  have sc : ChainSpec n (· > ·) (evenMod0Chain₃ n) (4, -1, n - 4, -1) (2, -1, 2, -1) := by
    rw [evenMod0Chain₃]
    refine s1.append (down_pair_pack (by omega) (by omega) (fun q ↦ (2, -1, q, -1)) negCycleEnergy
      (by simp) (fun hy2 hxy _ _ ↦ negCycleEnergy_strictMono_even hy2 hxy (by omega) (by omega))
      (fun q hq2 _ _ ↦ valid_even_of_mod n 2 q (-1) (-1) le_rfl hq2 rfl (by omega) (by omega))) ?_
    simp only [signedPairEnergy_mk, pairEnergy_neg_neg, negCycleEnergy_two, zero_add]
    exact negCycleEnergy_strictMono_even (by omega) (by omega) (by omega) (by omega)
  exact ⟨s1.1, sc.1, nodup_of_chain_gt_pair sc.1, sc.2.1, sc.2.2.1, sc.2.2.2⟩
/-- Complete non-increasing ordering, endpoints, and admissibility of `evenMod1Chain₁ n`. -/
theorem evenMod1Chain₁_ordering {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1) :
    ((evenMod1Chain₁ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
    (evenMod1Chain₁ n).head? = some (n - 5, 1, 4, -1) ∧
    (evenMod1Chain₁ n).getLast? = some (2, -1, 2, -1) ∧
    ∀ x ∈ evenMod1Chain₁ n, IsValidEvenPair n x := by
  rw [evenMod1Chain₁]
  obtain ⟨-, -, hc, hh, hl, hv⟩ := evenMod0Chain₁_ordering (n := n - 1) (by omega) (by omega)
  rw [show n - 1 - 4 = n - 5 by omega] at hh
  exact ⟨hc, hh, hl, fun x hx ↦ (hv x hx).mono (Nat.sub_le n 1)⟩
/-- Single duplicate-free strictly decreasing ordering of `evenMod1Chain₂ n`. -/
theorem evenMod1Chain₂_chain_gt {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1) :
    ((evenMod1Chain₂ n).map signedPairEnergy).IsChain (· > ·) ∧ (evenMod1Chain₂ n).Nodup ∧
    (evenMod1Chain₂ n).head? = some (2, 1, n - 3, -1) ∧
    (evenMod1Chain₂ n).getLast? = some (2, -1, 2, -1) ∧
    ∀ x ∈ evenMod1Chain₂ n, IsValidEvenPair n x := by
  have sA := up_pos_neg_pack (m := n - 1) (n := n) (by omega) (by omega) (by omega)
  rw [show n - 1 - 2 = n - 3 by omega] at sA
  have sB := down_pos_mod2_pack (n := n) (a := n - 7) (by omega) (by omega) (fun r ↦ (r, 1, 2, -1))
    (by simp) (fun r hr2 _ _ ↦ valid_even_of_mod n r 2 1 (-1) hr2 le_rfl (by omega) rfl (by omega))
  have sc : ChainSpec n (· > ·) (evenMod1Chain₂ n) (2, 1, n - 3, -1) (2, -1, 2, -1) := by
    rw [evenMod1Chain₂]
    refine (sA.append sB ?_).append (cspec_22nn (by omega)) (signedPairEnergy_bridges 2 2 1).2.2.2.2
    simp only [signedPairEnergy_mk, pairEnergy_pos_neg, negCycleEnergy_two, add_zero]
    exact posCycleEnergy_lt_of_mod2 (by omega) (by omega) (by omega) (by omega)
  exact ⟨sc.1, nodup_of_chain_gt_pair sc.1, sc.2.1, sc.2.2.1, sc.2.2.2⟩
/-- Single duplicate-free strictly decreasing ordering of `evenMod1Chain₃ n`. -/
theorem evenMod1Chain₃_chain_gt {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1) :
    ((evenMod1Chain₃ n).map signedPairEnergy).IsChain (· > ·) ∧ (evenMod1Chain₃ n).Nodup ∧
    (evenMod1Chain₃ n).head? = some (4, -1, n - 5, -1) ∧
    (evenMod1Chain₃ n).getLast? = some (2, -1, 2, -1) ∧
    ∀ x ∈ evenMod1Chain₃ n, IsValidEvenPair n x := by
  rw [evenMod1Chain₃]
  obtain ⟨-, hc, nd, hh, hl, hv⟩ := evenMod0Chain₃_chain_gt (n := n - 1) (by omega) (by omega)
  rw [show n - 1 - 4 = n - 5 by omega] at hh
  exact ⟨hc, nd, hh, hl, fun x hx ↦ (hv x hx).mono (Nat.sub_le n 1)⟩

/-- Master complete repaired ordering across all four residue classes of `n mod 4` (`5 < n`). -/
theorem even_complete_ordering_repaired {n : ℕ} (hn5 : 5 < n) :
    (n % 4 = 2 → ((evenMod2Chain₁ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
      ((evenMod2StrictNegPos n).map signedPairEnergy).IsChain (· > ·) ∧
      ((evenMod2Chain₂ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
      (∀ x ∈ evenMod2Chain₁ n, IsValidEvenPair n x) ∧
      (∀ x ∈ evenMod2Chain₂ n, IsValidEvenPair n x)) ∧
    (n % 4 = 3 → ((evenMod3Chain₁ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
      ((evenMod3StrictNegPos n).map signedPairEnergy).IsChain (· > ·) ∧
      ((evenMod3Chain₂ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
      (∀ x ∈ evenMod3Chain₁ n, IsValidEvenPair n x) ∧
      (∀ x ∈ evenMod3Chain₂ n, IsValidEvenPair n x)) ∧
    (n % 4 = 0 → ((evenMod0Chain₁ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
      ((evenMod0Chain₂ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
      ((evenMod0Chain₃ n).map signedPairEnergy).IsChain (· > ·) ∧
      (∀ x ∈ evenMod0Chain₁ n, IsValidEvenPair n x) ∧
      (∀ x ∈ evenMod0Chain₂ n, IsValidEvenPair n x) ∧
      (∀ x ∈ evenMod0Chain₃ n, IsValidEvenPair n x)) ∧
    (n % 4 = 1 → ((evenMod1Chain₁ n).map signedPairEnergy).IsChain (· ≥ ·) ∧
      ((evenMod1Chain₂ n).map signedPairEnergy).IsChain (· > ·) ∧
      ((evenMod1Chain₃ n).map signedPairEnergy).IsChain (· > ·) ∧
      (∀ x ∈ evenMod1Chain₁ n, IsValidEvenPair n x) ∧
      (∀ x ∈ evenMod1Chain₂ n, IsValidEvenPair n x) ∧
      (∀ x ∈ evenMod1Chain₃ n, IsValidEvenPair n x)) :=
  ⟨fun hn2 ↦ ⟨(evenMod2Chain₁_ordering hn5 hn2).2.2.2.1,
      (evenMod2StrictNegPos_chain_gt hn5 hn2).2.1, (evenMod2Chain₂_ordering hn5 hn2).1,
      (evenMod2Chain₁_ordering hn5 hn2).2.2.2.2.2.2, (evenMod2Chain₂_ordering hn5 hn2).2.2.2⟩,
   fun hn3 ↦ let h := evenMod3_ordering hn5 hn3
     ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2⟩,
   fun hn0 ↦ ⟨(evenMod0Chain₁_ordering hn5 hn0).2.2.1, (evenMod0Chain₂_ordering hn5 hn0).2.1,
      (evenMod0Chain₃_chain_gt hn5 hn0).2.1, (evenMod0Chain₁_ordering hn5 hn0).2.2.2.2.2,
      (evenMod0Chain₂_ordering hn5 hn0).2.2.2.2, (evenMod0Chain₃_chain_gt hn5 hn0).2.2.2.2.2⟩,
   fun hn1 ↦ ⟨(evenMod1Chain₁_ordering hn5 hn1).1, (evenMod1Chain₂_chain_gt hn5 hn1).1,
      (evenMod1Chain₃_chain_gt hn5 hn1).1, (evenMod1Chain₁_ordering hn5 hn1).2.2.2,
      (evenMod1Chain₂_chain_gt hn5 hn1).2.2.2.2, (evenMod1Chain₃_chain_gt hn5 hn1).2.2.2.2⟩⟩

/-- Direct graph-level complete ordering on `(signedPairSidigraph n x).energy` with
`IsEvenBicyclic (signedPairSidigraph n x)` across all `n mod 4` (`5 < n`). -/
theorem even_complete_ordering_sidigraph {n : ℕ} (hn5 : 5 < n) :
    (n % 4 = 2 →
      ((evenMod2Chain₁ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· ≥ ·) ∧
      ((evenMod2StrictNegPos n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· > ·) ∧
      ((evenMod2Chain₂ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· ≥ ·) ∧
      (∀ x ∈ evenMod2Chain₁ n, IsEvenBicyclic (signedPairSidigraph n x)) ∧
      (∀ x ∈ evenMod2Chain₂ n, IsEvenBicyclic (signedPairSidigraph n x))) ∧
    (n % 4 = 3 →
      ((evenMod3Chain₁ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· ≥ ·) ∧
      ((evenMod3StrictNegPos n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· > ·) ∧
      ((evenMod3Chain₂ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· ≥ ·) ∧
      (∀ x ∈ evenMod3Chain₁ n, IsEvenBicyclic (signedPairSidigraph n x)) ∧
      (∀ x ∈ evenMod3Chain₂ n, IsEvenBicyclic (signedPairSidigraph n x))) ∧
    (n % 4 = 0 →
      ((evenMod0Chain₁ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· ≥ ·) ∧
      ((evenMod0Chain₂ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· ≥ ·) ∧
      ((evenMod0Chain₃ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· > ·) ∧
      (∀ x ∈ evenMod0Chain₁ n, IsEvenBicyclic (signedPairSidigraph n x)) ∧
      (∀ x ∈ evenMod0Chain₂ n, IsEvenBicyclic (signedPairSidigraph n x)) ∧
      (∀ x ∈ evenMod0Chain₃ n, IsEvenBicyclic (signedPairSidigraph n x))) ∧
    (n % 4 = 1 →
      ((evenMod1Chain₁ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· ≥ ·) ∧
      ((evenMod1Chain₂ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· > ·) ∧
      ((evenMod1Chain₃ n).map fun x ↦ (signedPairSidigraph n x).energy).IsChain (· > ·) ∧
      (∀ x ∈ evenMod1Chain₁ n, IsEvenBicyclic (signedPairSidigraph n x)) ∧
      (∀ x ∈ evenMod1Chain₂ n, IsEvenBicyclic (signedPairSidigraph n x)) ∧
      (∀ x ∈ evenMod1Chain₃ n, IsEvenBicyclic (signedPairSidigraph n x))) := by
  have hm := even_complete_ordering_repaired hn5
  have g {L} := @sidigraph_chain_ge_of_valid n L; have s {L} := @sidigraph_chain_gt_of_valid n L
  exact ⟨fun hn2 ↦ let ⟨c1, cs, c2, v1, v2⟩ := hm.1 hn2
      ⟨(g c1 v1).1, (s cs (evenMod2StrictNegPos_chain_gt hn5 hn2).2.2.2.2.2).1, (g c2 v2).1,
       (g c1 v1).2, (g c2 v2).2⟩,
    fun hn3 ↦ let ⟨c1, cs, c2, v1, v2⟩ := hm.2.1 hn3
      ⟨(g c1 v1).1, (s cs (evenMod3_ordering hn5 hn3).2.2.2.2.2.2.2.2.1).1, (g c2 v2).1,
       (g c1 v1).2, (g c2 v2).2⟩,
    fun hn0 ↦ let ⟨c1, c2, c3, v1, v2, v3⟩ := hm.2.2.1 hn0
      ⟨(g c1 v1).1, (g c2 v2).1, (s c3 v3).1, (g c1 v1).2, (g c2 v2).2, (s c3 v3).2⟩,
    fun hn1 ↦ let ⟨c1, c2, c3, v1, v2, v3⟩ := hm.2.2.2 hn1
      ⟨(g c1 v1).1, (s c2 v2).1, (s c3 v3).1, (g c1 v1).2, (s c2 v2).2, (s c3 v3).2⟩⟩
/-- Half-diagonal completeness for `evenMod2DiagPosNeg n` and `evenMod2DiagNegPos n`. -/
theorem mem_evenMod2_diagonals {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2)
    (heven : Even r) (hr2 : 2 ≤ r) (hr_half : r ≤ n / 2) :
    (r, 1, n - r, -1) ∈ evenMod2DiagPosNeg n ∧ (r, 1, n - r, -1) ∈ evenMod2Chain₁ n ∧
    (r, -1, n - r, 1) ∈ evenMod2DiagNegPos n ∧ (r, -1, n - r, 1) ∈ evenMod2StrictNegPos n := by
  have hrm : r % 2 = 0 := Nat.even_iff.mp heven
  have h1 : (r, 1, n - r, -1) ∈ evenMod2DiagPosNeg n := by
    rw [evenMod2DiagPosNeg]; split_ifs with hn6 hmid
    · rcases (⟨by omega, by omega⟩ : n = 6 ∧ r = 2) with ⟨rfl, rfl⟩; simp
    all_goals exact mem_half_split _ (by omega)
  have h2 : (r, -1, n - r, 1) ∈ evenMod2DiagNegPos n := by
    rw [evenMod2DiagNegPos]; split_ifs with hn6 hmid
    · rcases (⟨by omega, by omega⟩ : n = 6 ∧ r = 2) with ⟨rfl, rfl⟩; simp
    all_goals exact mem_half_split _ (by omega)
  exact ⟨h1, by rw [evenMod2Chain₁]; exact List.mem_append_left _ (List.mem_append_left _ h1),
    h2, by rw [evenMod2StrictNegPos]; exact List.mem_append_left _ h2⟩
/-- Explicit sub-branch `(a)` / `(b)` midpoint and pivot membership for `n ≡ 2 (mod 4)`. -/
theorem evenMod2_subbranch_pivots {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 2) :
    (4, 1, n - 4, -1) ∈ evenMod2Chain₁ n ∧ (2, 1, n - 4, -1) ∈ evenMod2Chain₁ n ∧
    (n - 4, 1, 2, -1) ∈ evenMod2Chain₁ n ∧ (2, -1, n - 4, 1) ∈ evenMod2Chain₁ n ∧
    (2, -1, 2, 1) ∈ evenMod2Chain₁ n ∧ (2, -1, n - 2, 1) ∈ evenMod2StrictNegPos n ∧
    (2, -1, 4, 1) ∈ evenMod2StrictNegPos n ∧
    (10 ≤ n → ((n - 6) / 2, 1, (n + 6) / 2, -1) ∈ evenMod2Chain₁ n ∧
      ((n - 2) / 2, 1, (n + 2) / 2, -1) ∈ evenMod2Chain₁ n ∧
      ((n - 6) / 2, -1, (n + 6) / 2, 1) ∈ evenMod2StrictNegPos n ∧
      ((n - 2) / 2, -1, (n + 2) / 2, 1) ∈ evenMod2StrictNegPos n) := by
  have hl1 := (diag_posNeg_pack hn5 hn4).2.2.1
  have hl_snp := (evenMod2StrictNegPos_chain_gt hn5 hn4).2.2.2.2.1
  have hsub {x} (hx : x ∈ (stepFourUp 2 (n - 4)).map fun r ↦ (r, 1, n - 2 - r, -1)) :
      x ∈ evenMod2Chain₁ n := by
    rw [evenMod2Chain₁, evenMod2SubDiag]; exact List.mem_append_left _ (List.mem_append_right _ hx)
  have htl {x} (hx : x ∈ (stepFourDown (n - 4) 2).map fun q ↦ (2, -1, q, 1)) :
      x ∈ evenMod2Chain₁ n := by
    rw [evenMod2Chain₁, evenMod2Tail₁]; exact List.mem_append_right _ (List.mem_append_left _ hx)
  refine ⟨(by rw [evenMod2Chain₁]
              exact List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getLast? hl1))),
    hsub (mem_up_eq _ le_rfl (by omega) (by simp) (by simp; omega)),
    hsub (mem_up_eq _ (by omega) le_rfl (by omega) (by simp; omega)),
    htl (mem_map_down (fun q ↦ (2, -1, q, 1)) (by omega) le_rfl (by omega)),
    htl (mem_map_down (fun q ↦ (2, -1, q, 1)) le_rfl (by omega) (by simp)),
    (mem_evenMod2_diagonals (n := n) (r := 2) hn5 hn4 (by decide) le_rfl (by omega)).2.2.2,
    List.mem_of_getLast? hl_snp, fun hn10 ↦ ?_⟩
  have d6 := mem_evenMod2_diagonals (r := (n - 6) / 2) hn5 hn4
    (Nat.even_iff.mpr (by omega)) (by omega) (by omega)
  have d2 := mem_evenMod2_diagonals (r := (n - 2) / 2) hn5 hn4
    (Nat.even_iff.mpr (by omega)) (by omega) (by omega)
  rw [show n - (n - 6) / 2 = (n + 6) / 2 by omega] at d6
  rw [show n - (n - 2) / 2 = (n + 2) / 2 by omega] at d2; exact ⟨d6.2.1, d2.2.1, d6.2.2.2, d2.2.2.2⟩
/-- Explicit sub-branch `(a)` / `(b)` midpoint and repaired-index membership for `n ≡ 3 (mod 4)`. -/
theorem evenMod3_subbranch_pivots {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 3) :
    (11 ≤ n → ((n - 7) / 2, 1, (n + 5) / 2, -1) ∈ evenMod3Chain₁ n ∧
      ((n - 3) / 2, 1, (n + 1) / 2, -1) ∈ evenMod3Chain₁ n ∧
      ((n - 7) / 2, -1, (n + 5) / 2, 1) ∈ evenMod3StrictNegPos n ∧
      ((n - 3) / 2, -1, (n + 1) / 2, 1) ∈ evenMod3StrictNegPos n) ∧
    (15 ≤ n → (2, -1, n - 13, 1) ∈ evenMod3Chain₁ n) := by
  have hp := (evenMod2_subbranch_pivots (n := n - 1) (by omega) (by omega)).2.2.2.2.2.2.2
  rw [evenMod3Chain₁, evenMod3StrictNegPos]; refine ⟨fun hn11 ↦ ?_, fun hn15 ↦ ?_⟩
  · have h := hp (by omega); rwa [show n - 1 - 6 = n - 7 by omega, show n - 1 + 6 = n + 5 by omega,
      show n - 1 - 2 = n - 3 by omega, show n - 1 + 2 = n + 1 by omega] at h
  · rw [evenMod2Chain₁, evenMod2Tail₁]; exact List.mem_append_right _ (List.mem_append_left _
      (mem_map_down (fun q ↦ (2, -1, q, 1)) (by omega) (by omega) (by omega)))
/-- Full diagonal and half-diagonal completeness for `n ≡ 0 (mod 4)` (`5 < n`). -/
theorem mem_evenMod0_diagonals {n r : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0)
    (heven : Even r) (hr2 : 2 ≤ r) (hrn : r ≤ n - 2) :
    ((r, 1, n - r, -1) ∈ evenMod0Chain₁ n ∨ (r, 1, n - r, -1) ∈ evenMod0Chain₂ n) ∧
    (r ≤ n / 2 →
      (r, -1, n - r, -1) ∈ evenMod0DiagNegNeg n ∧ (r, -1, n - r, -1) ∈ evenMod0Chain₃ n) := by
  have hrm : r % 2 = 0 := Nat.even_iff.mp heven
  refine ⟨?_, fun hrh ↦ ?_⟩
  · rcases (show r % 4 = 0 ∨ r % 4 = 2 by omega) with h0 | h2
    · left; rw [evenMod0Chain₁]; exact List.mem_append_left _ (List.mem_append_left _
        (mem_map_down (fun x ↦ (x, 1, n - x, -1)) (by omega) (by omega) (by omega)))
    · right; rw [evenMod0Chain₂]
      exact List.mem_append_left _ (mem_map_up (fun x ↦ (x, 1, n - x, -1)) hr2 hrn (by omega))
  · have hd : (r, -1, n - r, -1) ∈ evenMod0DiagNegNeg n := by
      rw [evenMod0DiagNegNeg]; split_ifs with hm0 <;> exact mem_half_split _ (by omega)
    exact ⟨hd, by rw [evenMod0Chain₃]; exact List.mem_append_left _ hd⟩
/-- Explicit sub-branch `(a)` / `(b)` midpoint and pivot membership for `n ≡ 0 (mod 4)`. -/
theorem evenMod0_subbranch_pivots {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 0) :
    (4, 1, n - 4, -1) ∈ evenMod0Chain₁ n ∧ (2, 1, n - 4, -1) ∈ evenMod0Chain₁ n ∧
    (4, 1, n - 6, -1) ∈ evenMod0Chain₁ n ∧ (2, 1, n - 6, -1) ∈ evenMod0Chain₁ n ∧
    (n - 6, 1, 2, -1) ∈ evenMod0Chain₁ n ∧ (2, 1, 2, -1) ∈ evenMod0Chain₁ n ∧
    (n - 2, 1, 2, -1) ∈ evenMod0Chain₂ n ∧ (2, -1, n - 2, 1) ∈ evenMod0Chain₂ n ∧
    (2, -1, n - 2, -1) ∈ evenMod0Chain₃ n ∧ (n / 2, -1, n / 2, -1) ∈ evenMod0Chain₃ n ∧
    ((n - 4) / 2, -1, (n + 4) / 2, -1) ∈ evenMod0Chain₃ n ∧
    (12 ≤ n → ((n - 4) / 2, 1, n / 2, -1) ∈ evenMod0Chain₁ n ∧
      ((n - 8) / 2, 1, (n + 4) / 2, -1) ∈ evenMod0Chain₁ n) := by
  have hd2 := diag_posNeg_pack (n := n - 2) (by omega) (by omega)
  have hh2 := hd2.2.1; have hl2 := hd2.2.2.1
  rw [show n - 2 - 2 = n - 4 by omega] at hh2; rw [show n - 2 - 4 = n - 6 by omega] at hl2
  have inS2 {x} (hx : x ∈ evenMod2DiagPosNeg (n - 2)) : x ∈ evenMod0Chain₁ n := by
    rw [evenMod0Chain₁]; exact List.mem_append_left _ (List.mem_append_right _ hx)
  have inS3U {x} (hx : x ∈ (stepFourUp 2 (n - 6)).map fun r ↦ (r, 1, n - 4 - r, -1)) :
      x ∈ evenMod0Chain₁ n := by
    rw [evenMod0Chain₁, evenMod0Chain₁Seg₃]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hx))
  have h22 : (2, 1, 2, -1) ∈ evenMod0Chain₁ n := by
    rcases show n = 8 ∨ 12 ≤ n by omega with rfl | hn12
    · exact inS3U (mem_up_eq _ le_rfl le_rfl (by simp) rfl)
    · rw [evenMod0Chain₁, evenMod0Chain₁Seg₃]; simp only [hn12, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
        (mem_map_down (fun r ↦ (r, 1, 2, -1)) le_rfl (by omega) (by simp))))
  have inC3 (r : ℕ) (hr : 2 ≤ r) (hrh : r ≤ n / 2) (he : r % 2 = 0) :
      (r, -1, n - r, -1) ∈ evenMod0Chain₃ n :=
    ((mem_evenMod0_diagonals hn5 hn4 (Nat.even_iff.mpr he) hr (by omega)).2 hrh).2
  refine ⟨(by rw [evenMod0Chain₁]; exact List.mem_append_left _ (List.mem_append_left _
              (mem_map_down (fun r ↦ (r, 1, n - r, -1)) le_rfl (by omega) (by simp)))),
    inS2 (List.mem_of_head? hh2), inS2 (List.mem_of_getLast? hl2),
    inS3U (mem_up_eq _ le_rfl (by omega) (by simp) (by simp; omega)),
    inS3U (mem_up_eq _ (by omega) le_rfl (by omega) (by simp; omega)), h22,
    (by rw [evenMod0Chain₂]
        exact List.mem_append_left _ (mem_up_eq _ (by omega) le_rfl (by omega) (by simp; omega))),
    (by rw [evenMod0Chain₂]; exact List.mem_append_right _ (List.mem_append_left _
        (mem_map_down (fun q ↦ (2, -1, q, 1)) (by omega) le_rfl (by omega)))),
    inC3 2 le_rfl (by omega) rfl,
    by simpa [show n - n / 2 = n / 2 by omega] using inC3 (n / 2) (by omega) le_rfl (by omega),
    by simpa [show n - (n - 4) / 2 = (n + 4) / 2 by omega] using
         inC3 ((n - 4) / 2) (by omega) (by omega) (by omega), fun hn12 ↦ ?_⟩
  have h4 := (mem_evenMod2_diagonals (n := n - 2) (r := (n - 4) / 2) (by omega) (by omega)
    (Nat.even_iff.mpr (by omega)) (by omega) (by omega)).1
  have h8 := (mem_evenMod2_diagonals (n := n - 2) (r := (n - 8) / 2) (by omega) (by omega)
    (Nat.even_iff.mpr (by omega)) (by omega) (by omega)).1
  rw [show n - 2 - (n - 4) / 2 = n / 2 by omega] at h4
  rw [show n - 2 - (n - 8) / 2 = (n + 4) / 2 by omega] at h8; exact ⟨inS2 h4, inS2 h8⟩
/-- Explicit sub-branch `(a)` / `(b)` midpoint and repaired-index membership for `n ≡ 1 (mod 4)`. -/
theorem evenMod1_subbranch_pivots {n : ℕ} (hn5 : 5 < n) (hn4 : n % 4 = 1) :
    (n - 3, 1, 2, -1) ∈ evenMod1Chain₂ n ∧ (n - 7, 1, 2, -1) ∈ evenMod1Chain₂ n ∧
    (2, 1, 2, -1) ∈ evenMod1Chain₂ n ∧ ((n - 1) / 2, -1, (n - 1) / 2, -1) ∈ evenMod1Chain₃ n ∧
    ((n - 5) / 2, -1, (n + 3) / 2, -1) ∈ evenMod1Chain₃ n ∧
    (13 ≤ n → (n - 11, 1, 2, -1) ∈ evenMod1Chain₁ n ∧
      ((n - 5) / 2, 1, (n - 1) / 2, -1) ∈ evenMod1Chain₁ n ∧
      ((n - 9) / 2, 1, (n + 3) / 2, -1) ∈ evenMod1Chain₁ n) := by
  have hp := (evenMod0_subbranch_pivots (n := n - 1) (by omega) (by omega)).2.2.2.2.2.2.2.2.2
  have inC2R {x} (hx : x ∈ (stepFourDown (n - 7) 2).map fun r ↦ (r, 1, 2, -1)) :
      x ∈ evenMod1Chain₂ n := by
    rw [evenMod1Chain₂]; exact List.mem_append_left _ (List.mem_append_right _ hx)
  rw [evenMod1Chain₁, evenMod1Chain₃]; have hp2 := hp.2.1
  rw [show n - 1 - 4 = n - 5 by omega, show n - 1 + 4 = n + 3 by omega] at hp2
  refine ⟨(by rw [evenMod1Chain₂]; exact List.mem_append_left _ (List.mem_append_left _
              (mem_up_eq _ (by omega) le_rfl (by omega) (by simp; omega)))),
    inC2R (mem_map_down (fun r ↦ (r, 1, 2, -1)) (by omega) le_rfl (by omega)),
    inC2R (mem_map_down (fun r ↦ (r, 1, 2, -1)) le_rfl (by omega) (by simp)),
    hp.1, hp2, fun hn13 ↦ ?_⟩
  have hm := hp.2.2 (by omega)
  rw [show n - 1 - 4 = n - 5 by omega, show n - 1 - 8 = n - 9 by omega,
    show n - 1 + 4 = n + 3 by omega] at hm
  refine ⟨?_, hm.1, hm.2⟩
  rw [evenMod0Chain₁, evenMod0Chain₁Seg₃]; simp only [show 12 ≤ n - 1 by omega, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
    (mem_map_down (fun r ↦ (r, 1, 2, -1)) (by omega) (by omega) (by omega))))
/-- Scalar discrepancy counterexample: `signedPairEnergy (2, -1, 4, 1) = 2 = signedPairEnergy
(2, -1, 2, 1)`, refuting strict inequality `>`. -/
theorem even_complete_ordering_tail_counterexample :
    signedPairEnergy (2, -1, 4, 1) = 2 ∧ signedPairEnergy (2, -1, 2, 1) = 2 ∧
    ¬ (signedPairEnergy (2, -1, 4, 1) > signedPairEnergy (2, -1, 2, 1)) := by simp
private lemma tail_sidigraph_eq (n : ℕ) (hn6 : 6 ≤ n) :
    IsEvenBicyclic (disjointBicyclic n 2 (-1) 4 1) ∧
    IsEvenBicyclic (disjointBicyclic n 2 (-1) 2 1) ∧
    (disjointBicyclic n 2 (-1) 4 1).energy = 2 ∧ (disjointBicyclic n 2 (-1) 2 1).energy = 2 ∧
    ¬ ((disjointBicyclic n 2 (-1) 4 1).energy > (disjointBicyclic n 2 (-1) 2 1).energy) := by
  have hv4 := valid_even_of_mod n 2 4 (-1) 1 le_rfl (by decide) rfl rfl (by omega)
  have hv2 := valid_even_of_mod n 2 2 (-1) 1 le_rfl le_rfl rfl rfl (by omega)
  have he4 : (disjointBicyclic n 2 (-1) 4 1).energy = 2 := by
    simpa using energy_signedPairSidigraph hv4
  have he2 : (disjointBicyclic n 2 (-1) 2 1).energy = 2 := by
    simpa using energy_signedPairSidigraph hv2
  exact ⟨isEvenBicyclic_signedPairSidigraph hv4, isEvenBicyclic_signedPairSidigraph hv2,
    he4, he2, by linarith⟩
/-- Genuine `Sidigraph` counterexamples at `n = 6` and `n = 10` (`n ≡ 2 mod 4`) and for all `6 ≤ n`:
`disjointBicyclic n 2 (-1) 4 1` and `disjointBicyclic n 2 (-1) 2 1` are both `IsEvenBicyclic` with
equal energy `2`, refuting strict `>`. -/
theorem even_complete_ordering_tail_sidigraph_counterexample :
    (∀ n : ℕ, 6 ≤ n → IsEvenBicyclic (disjointBicyclic n 2 (-1) 4 1) ∧
      IsEvenBicyclic (disjointBicyclic n 2 (-1) 2 1) ∧
      (disjointBicyclic n 2 (-1) 4 1).energy = 2 ∧ (disjointBicyclic n 2 (-1) 2 1).energy = 2 ∧
      ¬ ((disjointBicyclic n 2 (-1) 4 1).energy > (disjointBicyclic n 2 (-1) 2 1).energy)) ∧
    (IsEvenBicyclic (disjointBicyclic 6 2 (-1) 4 1) ∧
      IsEvenBicyclic (disjointBicyclic 6 2 (-1) 2 1) ∧
      (disjointBicyclic 6 2 (-1) 4 1).energy = (disjointBicyclic 6 2 (-1) 2 1).energy) ∧
    (IsEvenBicyclic (disjointBicyclic 10 2 (-1) 4 1) ∧
      IsEvenBicyclic (disjointBicyclic 10 2 (-1) 2 1) ∧
      (disjointBicyclic 10 2 (-1) 4 1).energy = (disjointBicyclic 10 2 (-1) 2 1).energy) :=
  let h6 := tail_sidigraph_eq 6 le_rfl; let h10 := tail_sidigraph_eq 10 (by decide)
  ⟨tail_sidigraph_eq, ⟨h6.1, h6.2.1, h6.2.2.1.trans h6.2.2.2.1.symm⟩,
    ⟨h10.1, h10.2.1, h10.2.2.1.trans h10.2.2.2.1.symm⟩⟩
/-- Genuine `Sidigraph (Fin 19)` witness (`19 % 4 = 3`, `((19 - 1) / 2 - 3) % 4 = 2`) verifying
that the omitted midpoint `(8, -1, 10, 1)` sits strictly between `(4, -1, 14, 1)` and
`(6, -1, 12, 1)` on `IsEvenBicyclic` graphs. -/
theorem even_mod3_negPos_missing_midpoint_witness :
    19 % 4 = 3 ∧ ((19 - 1) / 2 - 3) % 4 = 2 ∧
    IsEvenBicyclic (disjointBicyclic 19 4 (-1) 14 1) ∧
    IsEvenBicyclic (disjointBicyclic 19 8 (-1) 10 1) ∧
    IsEvenBicyclic (disjointBicyclic 19 6 (-1) 12 1) ∧ (8, -1, 10, 1) ∈ evenMod3StrictNegPos 19 ∧
    (disjointBicyclic 19 4 (-1) 14 1).energy > (disjointBicyclic 19 8 (-1) 10 1).energy ∧
    (disjointBicyclic 19 8 (-1) 10 1).energy > (disjointBicyclic 19 6 (-1) 12 1).energy := by
  have hd_eq : evenMod2DiagNegPos 18 =
      [(4, -1, 14, 1), (8, -1, 10, 1), (6, -1, 12, 1), (2, -1, 16, 1)] := by decide
  obtain ⟨hch, -, -, -, -, hv⟩ := evenMod2StrictNegPos_chain_gt (n := 18) (by decide) (by decide)
  rw [hd_eq] at hch; simp only [List.map_cons, List.isChain_cons_cons] at hch
  have hv19 (x : SignedCyclePair) (hx : x ∈ evenMod2DiagNegPos 18) : IsValidEvenPair 19 x :=
    (hv x (by rw [evenMod2StrictNegPos]; exact List.mem_append_left _ hx)).mono (by decide)
  have hv4 := hv19 (4, -1, 14, 1) (by rw [hd_eq]; simp)
  have hv8 := hv19 (8, -1, 10, 1) (by rw [hd_eq]; simp)
  have hv6 := hv19 (6, -1, 12, 1) (by rw [hd_eq]; simp)
  refine ⟨by decide, by decide, isEvenBicyclic_signedPairSidigraph hv4,
    isEvenBicyclic_signedPairSidigraph hv8, isEvenBicyclic_signedPairSidigraph hv6,
    (by rw [evenMod3StrictNegPos, show 19 - 1 = 18 by decide, evenMod2StrictNegPos]
        exact List.mem_append_left _ (by rw [hd_eq]; simp)), ?_, ?_⟩
  · rw [← signedPairSidigraph_mk, energy_signedPairSidigraph hv4,
      ← signedPairSidigraph_mk, energy_signedPairSidigraph hv8]
    exact hch.1
  · rw [← signedPairSidigraph_mk, energy_signedPairSidigraph hv8,
      ← signedPairSidigraph_mk, energy_signedPairSidigraph hv6]
    exact hch.2.1

end Papers.arxiv_2004_04032
