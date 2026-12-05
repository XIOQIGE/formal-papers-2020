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

public import Papers.arxiv_2011_13420.GraphDefs
public import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Configuration Model for Random $d$-Regular Graphs

Self-contained Bollobás configuration model for the uniform ensemble `\mathcal{G}_{n,d}` of
$d$-regular simple graphs (`main.tex:552, 604`):

- Generic perfect matchings `Pairing H` on a finite set `H` of even size `2m`, enumerated by the
  odd double factorial `oddDoubleFact m = (2m - 1)!!`, with exact one-step decomposition
  `pairingEquivSigma`, exact expectation recursion `uniformExpect_pairing_step`, and exact
  marginal probabilities `uniformProb_pairing_prescribed` for `r` disjoint prescribed pairs.
- Regular pairings `RegularPairing n d := Pairing (Fin n × Fin d)`, simple-pairing predicate
  `IsSimplePairing`, induced graph `pairingGraph`, exact `(d!)^n` fiber cardinality over every
  `G : RegularGraph n d` (`card_pairing_fiber`), and expectation/probability transfer bounds
  (`uniformExpect_regularGraph_le`, `uniformProb_regularGraph_le`).
- First-moment bounds on loops and excess parallel edges (`expect_loopCount_le`,
  `expect_excessMult_le`), bipartite double-counting `card_le_of_bipartite_degrees`, and the
  elementary $2$-switch operation `switchPairing`.
-/

public section

namespace Papers.arxiv_2011_13420

open SimpleGraph
open scoped BigOperators

/-! ### Scoped `Fintype` Instances for Finite Graph Ensembles -/

/-- Scoped `Fintype` instance on `RegularGraph n d` (`\mathcal{G}_{n,d}`). -/
noncomputable scoped instance instFintypeRegularGraph (n d : ℕ) : Fintype (RegularGraph n d) := by
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  exact Fintype.ofFinite _

/-- Scoped `Fintype` instance on `BipartiteRegularGraph n d` (`\mathcal{G}^{bi}_{n,d}`). -/
noncomputable scoped instance instFintypeBipartiteRegularGraph (n d : ℕ) :
    Fintype (BipartiteRegularGraph n d) := by
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  exact Fintype.ofFinite _

/-! ### Generic Perfect Matchings (`Pairing H`) and Odd Double Factorials -/

/-- A perfect matching (fixed-point-free involution) on a finite set `H`. -/
abbrev Pairing (H : Type*) : Type _ :=
  { σ : Equiv.Perm H // (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) }

/-- Odd double factorial `oddDoubleFact m = (2m - 1)!!`, with `oddDoubleFact 0 = 1` and
`oddDoubleFact (m + 1) = (2 * m + 1) * oddDoubleFact m`. -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 1) * oddDoubleFact m

/-- `oddDoubleFact 0 = 1`. -/
theorem oddDoubleFact_zero : oddDoubleFact 0 = 1 := by rfl

/-- `oddDoubleFact (m + 1) = (2 * m + 1) * oddDoubleFact m`. -/
theorem oddDoubleFact_succ (m : ℕ) : oddDoubleFact (m + 1) = (2 * m + 1) * oddDoubleFact m := by
  rfl

/-- `oddDoubleFact m` is strictly positive for all `m`. -/
theorem oddDoubleFact_pos (m : ℕ) : 0 < oddDoubleFact m := by
  induction m with
  | zero => exact Nat.one_pos
  | succ m ih => exact Nat.mul_pos (by omega) ih

/-- Ratio of odd double factorials as a finite product:
`oddDoubleFact (m - r) / oddDoubleFact m = ∏ j ∈ range r, 1 / (2 * m - 2 * j - 1)`. -/
theorem oddDoubleFact_div_eq_prod {m r : ℕ} (hr : r ≤ m) :
    (oddDoubleFact (m - r) : ℝ) / (oddDoubleFact m : ℝ) =
      ∏ j ∈ Finset.range r, (1 : ℝ) / ((2 * m - 2 * j - 1 : ℕ) : ℝ) := by
  induction r generalizing m with
  | zero =>
    simp [Nat.ne_of_gt (oddDoubleFact_pos m)]
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m' =>
      have hr' : r ≤ m' := by omega
      have hsub : m' + 1 - (r + 1) = m' - r := by omega
      rw [hsub, Finset.prod_range_succ']
      have hshift :
          (∏ k ∈ Finset.range r, (1 : ℝ) / ((2 * (m' + 1) - 2 * (k + 1) - 1 : ℕ) : ℝ)) =
            ∏ k ∈ Finset.range r, (1 : ℝ) / ((2 * m' - 2 * k - 1 : ℕ) : ℝ) := by
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hnat : 2 * (m' + 1) - 2 * (k + 1) - 1 = 2 * m' - 2 * k - 1 := by omega
        rw [hnat]
      rw [hshift, ← ih hr', oddDoubleFact_succ, Nat.cast_mul]
      have hnat0 : 2 * (m' + 1) - 2 * 0 - 1 = 2 * m' + 1 := by omega
      rw [hnat0]
      have hpos1 : (oddDoubleFact m' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (oddDoubleFact_pos m').ne'
      have hpos2 : ((2 * m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp

/-- Extend a pairing on `H \ {x₀, y}` by matching `x₀` with `y`. -/
def extendPairing {H : Type*} [DecidableEq H] (x₀ : H) (y : { y : H // y ≠ x₀ })
    (τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 }) : Pairing H := by
  refine ⟨⟨fun z ↦ if hz : z = x₀ then y.1 else if hy : z = y.1 then x₀ else (τ.1 ⟨z, hz, hy⟩).1,
    fun z ↦ if hz : z = x₀ then y.1 else if hy : z = y.1 then x₀ else (τ.1 ⟨z, hz, hy⟩).1,
    ?_, ?_⟩, ?_, ?_⟩
  · intro z
    by_cases hz : z = x₀
    · subst hz; simp [y.2]
    · by_cases hy : z = y.1
      · subst hy; simp [hz]
      · simp only [hz, hy, ↓reduceDIte]
        have hmem := (τ.1 ⟨z, hz, hy⟩).2
        simp only [hmem.1, hmem.2, ↓reduceDIte]
        exact congrArg Subtype.val (τ.2.1 ⟨z, hz, hy⟩)
  · intro z
    by_cases hz : z = x₀
    · subst hz; simp [y.2]
    · by_cases hy : z = y.1
      · subst hy; simp [hz]
      · simp only [hz, hy, ↓reduceDIte]
        have hmem := (τ.1 ⟨z, hz, hy⟩).2
        simp only [hmem.1, hmem.2, ↓reduceDIte]
        exact congrArg Subtype.val (τ.2.1 ⟨z, hz, hy⟩)
  · intro z
    dsimp only [Equiv.coe_fn_mk]
    by_cases hz : z = x₀
    · subst hz; simp [y.2]
    · by_cases hy : z = y.1
      · subst hy; simp [hz]
      · simp only [hz, hy, ↓reduceDIte]
        have hmem := (τ.1 ⟨z, hz, hy⟩).2
        simp only [hmem.1, hmem.2, ↓reduceDIte]
        exact congrArg Subtype.val (τ.2.1 ⟨z, hz, hy⟩)
  · intro z
    dsimp only [Equiv.coe_fn_mk]
    by_cases hz : z = x₀
    · subst hz; simp [y.2]
    · by_cases hy : z = y.1
      · subst hy; simp only [hz, ↓reduceDIte]; exact y.2.symm
      · simp only [hz, hy, ↓reduceDIte]
        intro hEq
        exact τ.2.2 ⟨z, hz, hy⟩ (Subtype.ext hEq)

/-- Evaluation of `extendPairing` at `x₀`. -/
theorem extendPairing_apply_left {H : Type*} [DecidableEq H] (x₀ : H) (y : { y : H // y ≠ x₀ })
    (τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 }) :
    (extendPairing x₀ y τ).1 x₀ = y.1 := by
  simp [extendPairing]

/-- Evaluation of `extendPairing` at `y`. -/
theorem extendPairing_apply_right {H : Type*} [DecidableEq H] (x₀ : H) (y : { y : H // y ≠ x₀ })
    (τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 }) :
    (extendPairing x₀ y τ).1 y.1 = x₀ := by
  simp [extendPairing, y.2]

/-- Evaluation of `extendPairing` outside `{x₀, y}`. -/
theorem extendPairing_apply_other {H : Type*} [DecidableEq H] (x₀ : H) (y : { y : H // y ≠ x₀ })
    (τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 }) {z : H} (hz : z ≠ x₀ ∧ z ≠ y.1) :
    (extendPairing x₀ y τ).1 z = (τ.1 ⟨z, hz⟩).1 := by
  simp [extendPairing, hz.1, hz.2]

/-- One-step decomposition of `Pairing H` by the partner of a distinguished element `x₀ : H`. -/
def pairingEquivSigma {H : Type*} [DecidableEq H] (x₀ : H) :
    Pairing H ≃ Σ y : { y : H // y ≠ x₀ }, Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 } where
  toFun P :=
    let y : { y : H // y ≠ x₀ } := ⟨P.1 x₀, P.2.2 x₀⟩
    have hclosed : ∀ z : { z : H // z ≠ x₀ ∧ z ≠ y.1 },
        P.1 z.1 ≠ x₀ ∧ P.1 z.1 ≠ y.1 := by
      intro z
      refine ⟨fun h ↦ z.2.2 ?_, fun h ↦ z.2.1 ?_⟩
      · have := congrArg P.1 h
        simpa [P.2.1, y] using this
      · have := congrArg P.1 h
        simpa [P.2.1, y] using this
    ⟨y, ⟨⟨fun z ↦ ⟨P.1 z.1, hclosed z⟩, fun z ↦ ⟨P.1 z.1, hclosed z⟩,
        fun z ↦ Subtype.ext (P.2.1 z.1), fun z ↦ Subtype.ext (P.2.1 z.1)⟩,
      fun z ↦ Subtype.ext (P.2.1 z.1),
      fun z h ↦ P.2.2 z.1 (congrArg Subtype.val h)⟩⟩
  invFun p := extendPairing x₀ p.1 p.2
  left_inv P := by
    apply Subtype.ext
    ext z
    by_cases hz : z = x₀
    · subst hz; simp [extendPairing]
    · by_cases hy : z = P.1 x₀
      · subst hy; simp [extendPairing, hz, P.2.1]
      · simp [extendPairing, hz, hy]
  right_inv p := by
    rcases p with ⟨y, τ⟩
    have h1 : (⟨(extendPairing x₀ y τ).1 x₀, (extendPairing x₀ y τ).2.2 x₀⟩ :
        { y : H // y ≠ x₀ }) = y := Subtype.ext (extendPairing_apply_left x₀ y τ)
    refine Sigma.ext h1 ?_
    have haux : ∀ (y' : { y : H // y ≠ x₀ }) (hy' : y' = y)
        (τ' : Pairing { z : H // z ≠ x₀ ∧ z ≠ y'.1 }),
        (∀ z : { z : H // z ≠ x₀ ∧ z ≠ y'.1 },
          (τ'.1 z).1 = (τ.1 ⟨z.1, z.2.1, by rw [← hy']; exact z.2.2⟩).1) →
        HEq τ' τ := by
      rintro _ rfl τ' h
      refine heq_of_eq (Subtype.ext ?_)
      ext z
      exact h z
    refine haux _ h1 _ fun z ↦ ?_
    exact extendPairing_apply_other x₀ y τ
      ⟨z.2.1, fun h ↦ z.2.2 (h.trans (congrArg Subtype.val h1).symm)⟩

/-- Cardinality of a subtype obtained by removing one element. -/
theorem card_subtype_ne {H : Type*} [Fintype H] [DecidableEq H] (x₀ : H) :
    Fintype.card { y : H // y ≠ x₀ } = Fintype.card H - 1 := by
  have h1 : Fintype.card { y : H // y = x₀ } = 1 := by
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨x₀, rfl⟩, fun ⟨y, hy⟩ ↦ Subtype.ext hy⟩
  rw [Fintype.card_subtype_compl (fun y : H ↦ y = x₀), h1]

/-- Cardinality of a subtype obtained by removing two distinct elements. -/
theorem card_subtype_ne_two {H : Type*} [Fintype H] [DecidableEq H] {x₀ y : H} (hy : y ≠ x₀) :
    Fintype.card { z : H // z ≠ x₀ ∧ z ≠ y } = Fintype.card H - 2 := by
  let e : { z : H // z ≠ x₀ ∧ z ≠ y } ≃ { z : { u : H // u ≠ x₀ } // z ≠ ⟨y, hy⟩ } :=
    { toFun := fun z ↦ ⟨⟨z.1, z.2.1⟩, fun h ↦ z.2.2 (congrArg Subtype.val h)⟩
      invFun := fun z ↦ ⟨z.1.1, z.1.2, fun h ↦ z.2 (Subtype.ext h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, card_subtype_ne, card_subtype_ne]
  omega

/-- Exact cardinality of `Pairing H` when `Fintype.card H = 2 * m`: `(2m - 1)!!`. -/
theorem card_pairing {H : Type*} [Fintype H] [DecidableEq H] {m : ℕ}
    (hcard : Fintype.card H = 2 * m) :
    Fintype.card (Pairing H) = oddDoubleFact m := by
  induction m generalizing H with
  | zero =>
    have : IsEmpty H := Fintype.card_eq_zero_iff.mp (by omega)
    rw [oddDoubleFact_zero, Fintype.card_eq_one_iff]
    refine ⟨⟨Equiv.refl H, fun x ↦ isEmptyElim x, fun x ↦ isEmptyElim x⟩, fun P ↦ ?_⟩
    apply Subtype.ext; ext x; exact isEmptyElim x
  | succ m' ih =>
    have hne : Nonempty H := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x₀⟩ := hne
    rw [Fintype.card_congr (pairingEquivSigma x₀), Fintype.card_sigma]
    have hinner : ∀ y : { y : H // y ≠ x₀ },
        Fintype.card (Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 }) = oddDoubleFact m' := by
      intro y
      exact ih (by rw [card_subtype_ne_two y.2, hcard]; omega)
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, card_subtype_ne, hcard, smul_eq_mul, oddDoubleFact_succ]
    have hsub : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
    rw [hsub]

/-- `Pairing H` is nonempty whenever `Fintype.card H` is even. -/
theorem nonempty_pairing {H : Type*} [Fintype H] {m : ℕ}
    (hcard : Fintype.card H = 2 * m) :
    Nonempty (Pairing H) := by
  classical
  exact Fintype.card_pos_iff.mp (by rw [card_pairing hcard]; exact oddDoubleFact_pos m)

/-- One-step expectation recursion over `Pairing H` (`2 * (m + 1)` elements): conditioning on the
partner `y` of a fixed element `x₀` averages uniformly over the `2m + 1` choices for `y`. -/
theorem uniformExpect_pairing_step {H : Type*} [Fintype H] [DecidableEq H] {m : ℕ}
    (hcard : Fintype.card H = 2 * (m + 1)) (x₀ : H) (f : Pairing H → ℝ) :
    uniformExpect f =
      (∑ y : { y : H // y ≠ x₀ },
        uniformExpect fun τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦
          f (extendPairing x₀ y τ)) / ((2 * m + 1 : ℕ) : ℝ) := by
  rw [uniformExpect_eq, card_pairing hcard, oddDoubleFact_succ, Nat.cast_mul]
  have hsum :
      ∑ P : Pairing H, f P =
        ∑ y : { y : H // y ≠ x₀ },
          ∑ τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 }, f (extendPairing x₀ y τ) := by
    rw [← Fintype.sum_sigma']
    exact Fintype.sum_equiv (pairingEquivSigma x₀) f
      (fun p ↦ f (extendPairing x₀ p.1 p.2))
      (fun P ↦ by
        have hinv := (pairingEquivSigma x₀).symm_apply_apply P
        change f P = f ((pairingEquivSigma x₀).symm (pairingEquivSigma x₀ P))
        rw [hinv])
  rw [hsum]
  have hinner : ∀ y : { y : H // y ≠ x₀ },
      uniformExpect (fun τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 } ↦
          f (extendPairing x₀ y τ)) =
        (∑ τ : Pairing { z : H // z ≠ x₀ ∧ z ≠ y.1 }, f (extendPairing x₀ y τ)) /
          (oddDoubleFact m : ℝ) := by
    intro y
    rw [uniformExpect_eq, card_pairing (m := m) (by rw [card_subtype_ne_two y.2, hcard]; omega)]
  simp_rw [hinner, ← Finset.sum_div, div_div, mul_comm]

/-- Number of pairings on `H` (`Fintype.card H = 2 * m`) containing `r` pairwise-disjoint
prescribed pairs `a j ↔ b j` equals `oddDoubleFact (m - r)`. -/
theorem card_pairing_prescribed {H : Type*} [Fintype H] [DecidableEq H] {m r : ℕ}
    (hcard : Fintype.card H = 2 * m) (a b : Fin r → H)
    (hdisj_ab : ∀ i j : Fin r, a i ≠ b j)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) :
    (Finset.univ.filter fun P : Pairing H ↦ ∀ j : Fin r, P.1 (a j) = b j).card =
      oddDoubleFact (m - r) := by
  induction r generalizing H m with
  | zero =>
    simp only [IsEmpty.forall_iff, Finset.filter_true, Finset.card_univ, Nat.sub_zero]
    exact card_pairing hcard
  | succ r' ih =>
    have hm_pos : 0 < m := by
      have h2 : 2 ≤ Fintype.card H := by
        have hne : a 0 ≠ b 0 := hdisj_ab 0 0
        have hsub : ({a 0, b 0} : Finset H) ⊆ Finset.univ := Finset.subset_univ _
        have hc : ({a 0, b 0} : Finset H).card = 2 := Finset.card_pair hne
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ] at hle
        omega
      omega
    let x₀ : H := a 0
    let y₀ : { y : H // y ≠ x₀ } := ⟨b 0, (hdisj_ab 0 0).symm⟩
    let H' := { z : H // z ≠ x₀ ∧ z ≠ y₀.1 }
    let a' : Fin r' → H' := fun j ↦
      ⟨a j.succ, ha_inj.ne (Fin.succ_ne_zero j), hdisj_ab j.succ 0⟩
    let b' : Fin r' → H' := fun j ↦
      ⟨b j.succ, (hdisj_ab 0 j.succ).symm, hb_inj.ne (Fin.succ_ne_zero j)⟩
    have hcard' : Fintype.card H' = 2 * (m - 1) := by
      rw [card_subtype_ne_two y₀.2, hcard]; omega
    let restrictP : ∀ (P : Pairing H), P.1 x₀ = y₀.1 → Pairing H' := fun P h0 ↦
      have hclosed : ∀ z : H', P.1 z.1 ≠ x₀ ∧ P.1 z.1 ≠ y₀.1 := fun z ↦
        ⟨fun h ↦ z.2.2 (by have h1 := congrArg P.1 h; rw [P.2.1] at h1; exact h1.trans h0),
         fun h ↦ z.2.1 (by have h1 := congrArg P.1 (h.trans h0.symm); simpa [P.2.1] using h1)⟩
      ⟨⟨fun z ↦ ⟨P.1 z.1, hclosed z⟩, fun z ↦ ⟨P.1 z.1, hclosed z⟩,
          fun z ↦ Subtype.ext (P.2.1 z.1), fun z ↦ Subtype.ext (P.2.1 z.1)⟩,
        fun z ↦ Subtype.ext (P.2.1 z.1),
        fun z h ↦ P.2.2 z.1 (congrArg Subtype.val h)⟩
    have hbij :
        (Finset.univ.filter fun P : Pairing H ↦ ∀ j : Fin (r' + 1), P.1 (a j) = b j).card =
        (Finset.univ.filter fun τ : Pairing H' ↦ ∀ j : Fin r', τ.1 (a' j) = b' j).card := by
      refine Finset.card_bij
        (fun P hP ↦ restrictP P ((Finset.mem_filter.mp hP).2 0))
        ?_ ?_ ?_
      · intro P hP
        have hrest := (Finset.mem_filter.mp hP).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun j ↦ Subtype.ext (hrest j.succ)⟩
      · intro P₁ hP₁ P₂ hP₂ heq
        have h0₁ : P₁.1 x₀ = y₀.1 := (Finset.mem_filter.mp hP₁).2 0
        have h0₂ : P₂.1 x₀ = y₀.1 := (Finset.mem_filter.mp hP₂).2 0
        apply Subtype.ext; ext z
        by_cases hz1 : z = x₀
        · subst hz1; exact h0₁.trans h0₂.symm
        · by_cases hz2 : z = y₀.1
          · subst hz2
            calc P₁.1 y₀.1 = P₁.1 (P₁.1 x₀) := congrArg P₁.1 h0₁.symm
              _ = x₀ := P₁.2.1 x₀
              _ = P₂.1 (P₂.1 x₀) := (P₂.2.1 x₀).symm
              _ = P₂.1 y₀.1 := congrArg P₂.1 h0₂
          · exact congrArg (fun τ : Pairing H' ↦ (τ.1 ⟨z, hz1, hz2⟩).1) heq
      · intro τ hτ
        refine ⟨extendPairing x₀ y₀ τ, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
          refine Fin.cases ?_ ?_ j
          · exact extendPairing_apply_left x₀ y₀ τ
          · intro j'
            rw [extendPairing_apply_other x₀ y₀ τ (a' j').2]
            exact congrArg Subtype.val ((Finset.mem_filter.mp hτ).2 j')
        · apply Subtype.ext; ext z
          exact extendPairing_apply_other x₀ y₀ τ z.2
    rw [hbij]
    have hsub : m - 1 - r' = m - (r' + 1) := by omega
    rw [← hsub]
    exact ih hcard' a' b'
      (fun i j h ↦ hdisj_ab i.succ j.succ (congrArg Subtype.val h))
      (fun i j h ↦ Fin.succ_injective _ (ha_inj (congrArg Subtype.val h)))
      (fun i j h ↦ Fin.succ_injective _ (hb_inj (congrArg Subtype.val h)))

/-- Exact probability that a uniform pairing on `H` (`Fintype.card H = 2 * m`) contains `r`
pairwise-disjoint prescribed pairs `a j ↔ b j`. -/
theorem uniformProb_pairing_prescribed {H : Type*} [Fintype H] [DecidableEq H] {m r : ℕ}
    (hcard : Fintype.card H = 2 * m) (hr : r ≤ m) (a b : Fin r → H)
    (hdisj_ab : ∀ i j : Fin r, a i ≠ b j)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b) :
    uniformProb (fun P : Pairing H ↦ ∀ j : Fin r, P.1 (a j) = b j) =
      ∏ j ∈ Finset.range r, (1 : ℝ) / ((2 * m - 2 * j - 1 : ℕ) : ℝ) := by
  rw [uniformProb_eq, card_pairing_prescribed hcard a b hdisj_ab ha_inj hb_inj, card_pairing hcard]
  exact oddDoubleFact_div_eq_prod hr

/-- Exact single-edge marginal probability in `Pairing H`: `Pr[P a = b] = 1 / (2m - 1)`. -/
theorem uniformProb_pairing_one {H : Type*} [Fintype H] [DecidableEq H] {m : ℕ}
    (hcard : Fintype.card H = 2 * m) (hm : 1 ≤ m) {a b : H} (hab : a ≠ b) :
    uniformProb (fun P : Pairing H ↦ P.1 a = b) = (1 : ℝ) / ((2 * m - 1 : ℕ) : ℝ) := by
  have h := uniformProb_pairing_prescribed hcard hm (fun _ : Fin 1 ↦ a) (fun _ : Fin 1 ↦ b)
    (fun _ _ ↦ hab) (fun i j _ ↦ Subsingleton.elim i j) (fun i j _ ↦ Subsingleton.elim i j)
  have hiff : (fun P : Pairing H ↦ P.1 a = b) = (fun P : Pairing H ↦ ∀ _ : Fin 1, P.1 a = b) := by
    ext P; simp
  rw [hiff, h]
  simp

/-- Exact two-edge marginal probability in `Pairing H` for four pairwise distinct elements. -/
theorem uniformProb_pairing_two {H : Type*} [Fintype H] [DecidableEq H] {m : ℕ}
    (hcard : Fintype.card H = 2 * m) (hm : 2 ≤ m) {a₁ b₁ a₂ b₂ : H}
    (h1 : a₁ ≠ b₁) (h2 : a₁ ≠ a₂) (h3 : a₁ ≠ b₂) (h4 : b₁ ≠ a₂) (h5 : b₁ ≠ b₂) (h6 : a₂ ≠ b₂) :
    uniformProb (fun P : Pairing H ↦ P.1 a₁ = b₁ ∧ P.1 a₂ = b₂) =
      (1 : ℝ) / (((2 * m - 1 : ℕ) : ℝ) * ((2 * m - 3 : ℕ) : ℝ)) := by
  let a : Fin 2 → H := ![a₁, a₂]
  let b : Fin 2 → H := ![b₁, b₂]
  have h := uniformProb_pairing_prescribed hcard hm a b
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [a, b, h1, h3, h4.symm, h6])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [a, h2.symm])
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [b, h5.symm])
  have hiff : (fun P : Pairing H ↦ P.1 a₁ = b₁ ∧ P.1 a₂ = b₂) =
      (fun P : Pairing H ↦ ∀ j : Fin 2, P.1 (a j) = b j) := by
    ext P; simp [Fin.forall_fin_two, a, b]
  rw [hiff, h, Finset.prod_range_succ, Finset.prod_range_one]
  have hsub : 2 * m - 2 * 1 - 1 = 2 * m - 3 := by omega
  simp only [mul_zero, Nat.sub_zero, hsub]
  ring

/-! ### Regular Pairings, Simple Projection, and Exact `(d!)^n` Fiber Theorem -/

/-- A pairing of the `n * d` half-edges `Fin n × Fin d` in Bollobás's configuration model. -/
abbrev RegularPairing (n d : ℕ) : Type :=
  Pairing (Fin n × Fin d)

/-- A pairing is simple if it has no self-loops and no parallel edges between any pair of
vertices. -/
def IsSimplePairing {n d : ℕ} (P : RegularPairing n d) : Prop :=
  (∀ u : Fin n, ∀ a : Fin d, (P.1 (u, a)).1 ≠ u) ∧
  (∀ u : Fin n, ∀ a b : Fin d, a ≠ b → (P.1 (u, a)).1 ≠ (P.1 (u, b)).1)

/-- Characterization of `IsSimplePairing`. -/
theorem isSimplePairing_iff {n d : ℕ} (P : RegularPairing n d) :
    IsSimplePairing P ↔
      (∀ u : Fin n, ∀ a : Fin d, (P.1 (u, a)).1 ≠ u) ∧
      (∀ u : Fin n, ∀ a b : Fin d, a ≠ b → (P.1 (u, a)).1 ≠ (P.1 (u, b)).1) := by
  exact Iff.rfl

/-- Computable decidability of `IsSimplePairing`. -/
instance instDecidableIsSimplePairing {n d : ℕ} (P : RegularPairing n d) :
    Decidable (IsSimplePairing P) :=
  decidable_of_iff _ (isSimplePairing_iff P).symm

/-- Simple graph induced by a simple pairing `P : RegularPairing n d`. -/
def pairingGraph {n d : ℕ} (P : RegularPairing n d) (hP : IsSimplePairing P) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ a : Fin d, (P.1 (u, a)).1 = v
  symm := ⟨by
    intro u v ⟨a, ha⟩
    refine ⟨(P.1 (u, a)).2, ?_⟩
    have hpair : (v, (P.1 (u, a)).2) = P.1 (u, a) := Prod.ext ha.symm rfl
    rw [hpair, P.2.1]⟩
  loopless := ⟨fun u ⟨a, ha⟩ ↦ hP.1 u a ha⟩

/-- Adjacency characterization of `pairingGraph`. -/
theorem pairingGraph_adj {n d : ℕ} (P : RegularPairing n d) (hP : IsSimplePairing P)
    (u v : Fin n) :
    (pairingGraph P hP).Adj u v ↔ ∃ a : Fin d, (P.1 (u, a)).1 = v := by
  exact Iff.rfl

/-- Every simple pairing induces a $d$-regular simple graph. -/
theorem pairingGraph_isDRegular {n d : ℕ} (P : RegularPairing n d) (hP : IsSimplePairing P) :
    IsDRegular (pairingGraph P hP) d := by
  classical
  rw [isDRegular_iff]
  intro u
  let f : Fin d → (pairingGraph P hP).neighborFinset u :=
    fun a ↦ ⟨(P.1 (u, a)).1, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨a, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · by_contra hne
      exact hP.2 u a b hne (congrArg Subtype.val h)
    · obtain ⟨a, ha⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
      exact ⟨a, Subtype.ext ha⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [SimpleGraph.degree, ← Fintype.card_coe, ← hcard, Fintype.card_fin]

/-- Exact fiber cardinality (`(d!)^n`) of the configuration model over every $d$-regular simple
graph `G : RegularGraph n d`. -/
theorem card_pairing_fiber {n d : ℕ} (G : RegularGraph n d)
    [DecidablePred fun P : RegularPairing n d ↦
      ∃ hP : IsSimplePairing P, pairingGraph P hP = G.1] :
    (Finset.univ.filter fun P : RegularPairing n d ↦
      ∃ hP : IsSimplePairing P, pairingGraph P hP = G.1).card = (d.factorial) ^ n := by
  classical
  let Fib := { P : RegularPairing n d // ∃ hP : IsSimplePairing P, pairingGraph P hP = G.1 }
  let Lab := ∀ u : Fin n, Fin d ≃ G.1.neighborSet u
  have hcard_fib :
      (Finset.univ.filter fun P : RegularPairing n d ↦
        ∃ hP : IsSimplePairing P, pairingGraph P hP = G.1).card = Fintype.card Fib := by
    rw [Fintype.card_subtype]
  rw [hcard_fib]
  let toLab : Fib → Lab := fun p u ↦
    let hP : IsSimplePairing p.1 := p.2.elim fun h _ ↦ h
    let hG : pairingGraph p.1 hP = G.1 := p.2.elim fun _ h ↦ h
    Equiv.ofBijective
      (fun a ↦ ⟨(p.1.1 (u, a)).1, by
        have hadj : (pairingGraph p.1 hP).Adj u (p.1.1 (u, a)).1 := ⟨a, rfl⟩
        rwa [hG] at hadj⟩)
      ⟨fun a b h ↦ by
          by_contra hne
          exact hP.2 u a b hne (congrArg Subtype.val h),
       fun ⟨v, hv⟩ ↦ by
          have hv' : (pairingGraph p.1 hP).Adj u v := by rwa [hG]
          obtain ⟨a, ha⟩ := hv'
          exact ⟨a, Subtype.ext ha⟩⟩
  let ofLab : Lab → Fib := fun f ↦ by
    let σFun : Fin n × Fin d → Fin n × Fin d := fun p ↦
      let v := (f p.1 p.2).1
      let hvu : G.1.Adj v p.1 := (f p.1 p.2).2.symm
      (v, (f v).symm ⟨p.1, hvu⟩)
    have hinv : ∀ p : Fin n × Fin d, σFun (σFun p) = p := by
      intro ⟨u, a⟩
      dsimp only [σFun]
      set v := (f u a).1
      have huv : G.1.Adj u v := (f u a).2
      have hv_eq : (f v ((f v).symm ⟨u, huv.symm⟩)).1 = u :=
        congrArg Subtype.val ((f v).apply_symm_apply ⟨u, huv.symm⟩)
      apply Prod.ext hv_eq
      have hcast : ∀ {w : Fin n} (hw : w = u) (h : G.1.Adj w v),
          (f w).symm ⟨v, h⟩ = (f u).symm ⟨v, hw ▸ h⟩ := by
        rintro _ rfl _; rfl
      calc (f (f v ((f v).symm ⟨u, huv.symm⟩)).1).symm
              ⟨v, (f v ((f v).symm ⟨u, huv.symm⟩)).2.symm⟩
          = (f u).symm ⟨v, huv⟩ := hcast hv_eq _
        _ = a := (f u).symm_apply_apply a
    have hfp : ∀ p : Fin n × Fin d, σFun p ≠ p := by
      intro ⟨u, a⟩ h
      exact G.1.ne_of_adj (f u a).2 (congrArg Prod.fst h).symm
    let P : RegularPairing n d := ⟨⟨σFun, σFun, hinv, hinv⟩, hinv, hfp⟩
    have hP : IsSimplePairing P := by
      refine ⟨fun u a h ↦ G.1.ne_of_adj (f u a).2 h.symm, fun u a b hab h ↦ ?_⟩
      exact hab ((f u).injective (Subtype.ext h))
    have hG : pairingGraph P hP = G.1 := by
      ext u v
      constructor
      · rintro ⟨a, ha⟩; exact ha ▸ (f u a).2
      · intro huv
        refine ⟨(f u).symm ⟨v, huv⟩, ?_⟩
        exact congrArg Subtype.val ((f u).apply_symm_apply ⟨v, huv⟩)
    exact ⟨P, hP, hG⟩
  have htoLab_val : ∀ (p : Fib) (u : Fin n) (a : Fin d), (toLab p u a).1 = (p.1.1 (u, a)).1 :=
    fun _ _ _ ↦ rfl
  have hofLab_val : ∀ (f : Lab) (u : Fin n) (a : Fin d),
      (ofLab f).1.1 (u, a) = ((f u a).1, (f (f u a).1).symm ⟨u, (f u a).2.symm⟩) :=
    fun _ _ _ ↦ rfl
  let e : Fib ≃ Lab :=
    { toFun := toLab
      invFun := ofLab
      left_inv := fun ⟨P, hP, hG⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; refine Equiv.ext fun ⟨u, a⟩ ↦ ?_
        rw [hofLab_val]
        apply Prod.ext
        · exact htoLab_val ⟨P, hP, hG⟩ u a
        · set v := (P.1 (u, a)).1
          have hv : (toLab ⟨P, hP, hG⟩ u a).1 = v := htoLab_val ⟨P, hP, hG⟩ u a
          have hcast : ∀ {w : Fin n} (hw : w = v) (h : G.1.Adj w u),
              (toLab ⟨P, hP, hG⟩ w).symm ⟨u, h⟩ = (toLab ⟨P, hP, hG⟩ v).symm ⟨u, hw ▸ h⟩ := by
            rintro _ rfl _; rfl
          rw [hcast hv, Equiv.symm_apply_eq]
          apply Subtype.ext
          have hpair : (v, (P.1 (u, a)).2) = P.1 (u, a) := rfl
          have hback : (P.1 (v, (P.1 (u, a)).2)).1 = u := by rw [hpair, P.2.1]
          exact hback.symm.trans (htoLab_val ⟨P, hP, hG⟩ v (P.1 (u, a)).2).symm
      right_inv := fun f ↦ by
        ext u a
        rw [htoLab_val, hofLab_val] }
  rw [Fintype.card_congr e, Fintype.card_pi]
  have hdeg : ∀ u : Fin n, Fintype.card (Fin d ≃ G.1.neighborSet u) = d.factorial := by
    intro u
    have hcard_n : Fintype.card (G.1.neighborSet u) = d := by
      rw [← Set.toFinset_card]
      exact (isDRegular_iff G.1 d).mp G.2 u
    have he : (Fin d ≃ G.1.neighborSet u) ≃ Equiv.Perm (Fin d) :=
      Equiv.equivCongr (Equiv.refl _)
        (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard_n])).symm
    rw [Fintype.card_congr he, Fintype.card_perm, Fintype.card_fin]
  simp_rw [hdeg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact sum identity linking simple pairings to $d$-regular simple graphs. -/
theorem sum_simple_pairing_eq {n d : ℕ} (f : RegularGraph n d → ℝ) :
    (∑ P : RegularPairing n d,
      if hP : IsSimplePairing P then f ⟨pairingGraph P hP, pairingGraph_isDRegular P hP⟩ else 0) =
      ((d.factorial) ^ n : ℝ) * ∑ G : RegularGraph n d, f G := by
  classical
  have hsplit :
      (∑ P : RegularPairing n d,
        if hP : IsSimplePairing P then f ⟨pairingGraph P hP, pairingGraph_isDRegular P hP⟩ else 0) =
      ∑ G : RegularGraph n d,
        ∑ P ∈ Finset.univ.filter (fun P : RegularPairing n d ↦
            ∃ hP : IsSimplePairing P, pairingGraph P hP = G.1),
          f G := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    by_cases hP : IsSimplePairing P
    · simp only [hP, ↓reduceDIte]
      let G₀ : RegularGraph n d := ⟨pairingGraph P hP, pairingGraph_isDRegular P hP⟩
      rw [Finset.sum_eq_single G₀]
      · simp [G₀]
      · intro G _ hGne
        have hne : pairingGraph P hP ≠ G.1 := fun hEq ↦ hGne (Subtype.ext hEq).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hP, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun G _ ↦ by simp
  rw [hsplit, Finset.mul_sum]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_pairing_fiber G]
  push_cast; rfl

/-- Exact cardinality of simple pairings: `(d!)^n * |RegularGraph n d|`. -/
theorem card_simple_pairing_eq (n d : ℕ) :
    (Finset.univ.filter (IsSimplePairing (n := n) (d := d))).card =
      (d.factorial) ^ n * Fintype.card (RegularGraph n d) := by
  have h := sum_simple_pairing_eq (n := n) (d := d) (fun _ ↦ (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hlhs :
      (∑ P : RegularPairing n d, if IsSimplePairing P then (1 : ℝ) else 0) =
        ((Finset.univ.filter (IsSimplePairing (n := n) (d := d))).card : ℝ) := by
    rw [Finset.sum_boole]
  have hcast :
      (∑ P : RegularPairing n d,
        if hP : IsSimplePairing P then (1 : ℝ) else 0) =
      (∑ P : RegularPairing n d, if IsSimplePairing P then (1 : ℝ) else 0) := by
    refine Finset.sum_congr rfl fun P _ ↦ by by_cases hP : IsSimplePairing P <;> simp [hP]
  rw [hcast, hlhs, Finset.card_univ] at h
  exact_mod_cast h

/-- Configuration-model expectation transfer: for any nonnegative `f : RegularGraph n d → ℝ` and
`g : RegularPairing n d → ℝ` agreeing with `f` on simple pairings,
`𝔼_{G ∈ G_{n,d}}[f(G)] ≤ 𝔼_{P ∈ P_{n,d}}[g(P)] / Pr[IsSimplePairing]`. -/
theorem uniformExpect_regularGraph_le {n d : ℕ}
    (hpos : 0 < uniformProb (IsSimplePairing (n := n) (d := d)))
    (f : RegularGraph n d → ℝ) (g : RegularPairing n d → ℝ)
    (hg_nonneg : ∀ P : RegularPairing n d, 0 ≤ g P)
    (hagree : ∀ (P : RegularPairing n d) (hP : IsSimplePairing P),
      f ⟨pairingGraph P hP, pairingGraph_isDRegular P hP⟩ ≤ g P) :
    uniformExpect f ≤ uniformExpect g / uniformProb (IsSimplePairing (n := n) (d := d)) := by
  rw [uniformExpect_eq, uniformExpect_eq, uniformProb_eq]
  have hcard_pos : 0 < (Finset.univ.filter (IsSimplePairing (n := n) (d := d))).card := by
    by_contra h0
    have hc : (Finset.univ.filter (IsSimplePairing (n := n) (d := d))).card = 0 := by omega
    rw [uniformProb_eq, hc] at hpos
    simp at hpos
  have hPcard_pos : (0 : ℝ) < (Fintype.card (RegularPairing n d) : ℝ) := by
    have : 0 < Fintype.card (RegularPairing n d) :=
      lt_of_lt_of_le hcard_pos (Finset.card_filter_le _ _)
    exact_mod_cast this
  have hsimple_eq := card_simple_pairing_eq n d
  have hGcard_pos : (0 : ℝ) < (Fintype.card (RegularGraph n d) : ℝ) := by
    have : 0 < Fintype.card (RegularGraph n d) := by
      by_contra h0
      have hG0 : Fintype.card (RegularGraph n d) = 0 := by omega
      rw [hG0, mul_zero] at hsimple_eq
      omega
    exact_mod_cast this
  have hfact_pos : (0 : ℝ) < ((d.factorial) ^ n : ℝ) := by positivity
  have hsum_le :
      ((d.factorial) ^ n : ℝ) * ∑ G : RegularGraph n d, f G ≤ ∑ P : RegularPairing n d, g P := by
    rw [← sum_simple_pairing_eq f]
    refine Finset.sum_le_sum fun P _ ↦ ?_
    by_cases hP : IsSimplePairing P
    · simp only [hP, ↓reduceDIte]; exact hagree P hP
    · simp only [hP, ↓reduceDIte]; exact hg_nonneg P
  have hsimp_cast : ((Finset.univ.filter (IsSimplePairing (n := n) (d := d))).card : ℝ) =
      ((d.factorial) ^ n : ℝ) * (Fintype.card (RegularGraph n d) : ℝ) := by
    exact_mod_cast hsimple_eq
  rw [div_div_div_cancel_right₀ hPcard_pos.ne', hsimp_cast,
    div_le_div_iff₀ hGcard_pos (mul_pos hfact_pos hGcard_pos)]
  nlinarith

/-- Configuration-model probability transfer for any predicate `Q` on `RegularGraph n d`. -/
theorem uniformProb_regularGraph_le {n d : ℕ}
    (hpos : 0 < uniformProb (IsSimplePairing (n := n) (d := d)))
    (Q : RegularGraph n d → Prop) (Q' : RegularPairing n d → Prop)
    (himp : ∀ (P : RegularPairing n d) (hP : IsSimplePairing P),
      Q ⟨pairingGraph P hP, pairingGraph_isDRegular P hP⟩ → Q' P) :
    uniformProb Q ≤ uniformProb Q' / uniformProb (IsSimplePairing (n := n) (d := d)) := by
  classical
  have h1 :
      uniformProb Q = uniformExpect (fun G : RegularGraph n d ↦ if Q G then (1 : ℝ) else 0) := by
    rw [uniformProb_eq, uniformExpect_eq, Finset.sum_boole]
  have h2 : uniformProb Q' =
      uniformExpect (fun P : RegularPairing n d ↦ if Q' P then (1 : ℝ) else 0) := by
    rw [uniformProb_eq, uniformExpect_eq, Finset.sum_boole]
  rw [h1, h2]
  refine uniformExpect_regularGraph_le hpos _ _
    (fun P ↦ by split_ifs <;> positivity) fun P hP ↦ ?_
  by_cases hQ : Q ⟨pairingGraph P hP, pairingGraph_isDRegular P hP⟩
  · have hQ' := himp P hP hQ
    simp [hQ, hQ']
  · simp only [hQ, ↓reduceIte]
    split_ifs <;> positivity

/-! ### Loops, Excess Parallel Edges, and First-Moment Bounds -/

/-- Number of half-edges lying in self-loops of `P : RegularPairing n d`. -/
def loopHalfEdges {n d : ℕ} (P : RegularPairing n d) : ℕ :=
  (Finset.univ.filter fun x : Fin n × Fin d ↦ (P.1 x).1 = x.1).card

/-- Card-of-filter formula for `loopHalfEdges`. -/
theorem loopHalfEdges_eq {n d : ℕ} (P : RegularPairing n d) :
    loopHalfEdges P = (Finset.univ.filter fun x : Fin n × Fin d ↦ (P.1 x).1 = x.1).card := by
  rfl

/-- Number of unordered self-loops in `P : RegularPairing n d` (`loopHalfEdges P / 2`). -/
def loopCount {n d : ℕ} (P : RegularPairing n d) : ℕ :=
  (Finset.univ.filter fun x : Fin n × Fin d ↦ (P.1 x).1 = x.1 ∧ x.2 < (P.1 x).2).card

/-- Card-of-filter formula for `loopCount`. -/
theorem loopCount_eq {n d : ℕ} (P : RegularPairing n d) :
    loopCount P =
      (Finset.univ.filter fun x : Fin n × Fin d ↦ (P.1 x).1 = x.1 ∧ x.2 < (P.1 x).2).card := by
  rfl

/-- `loopHalfEdges P = 2 * loopCount P`. -/
theorem loopHalfEdges_eq_two_mul_loopCount {n d : ℕ} (P : RegularPairing n d) :
    loopHalfEdges P = 2 * loopCount P := by
  unfold loopHalfEdges loopCount
  let S := Finset.univ.filter fun x : Fin n × Fin d ↦ (P.1 x).1 = x.1
  let Slt := Finset.univ.filter fun x : Fin n × Fin d ↦ (P.1 x).1 = x.1 ∧ x.2 < (P.1 x).2
  let Sgt := Finset.univ.filter fun x : Fin n × Fin d ↦ (P.1 x).1 = x.1 ∧ (P.1 x).2 < x.2
  have hdisj : Disjoint Slt Sgt := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hunion : S = Slt ∪ Sgt := by
    ext x
    simp only [S, Slt, Sgt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hne : x.2 ≠ (P.1 x).2 := fun h2 ↦ P.2.2 x (Prod.ext hx h2.symm)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, hgt⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hbij : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun x _ ↦ P.1 x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [P.2.1, h1], by rw [P.2.1]; exact h2⟩
    · intro x₁ _ x₂ _ h; exact P.1.injective h
    · intro y hy
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hy).2
      refine ⟨P.1 y, ?_, P.2.1 y⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [P.2.1, h1], by rw [P.2.1]; exact h2⟩
  rw [show Finset.univ.filter (fun x : Fin n × Fin d ↦ (P.1 x).1 = x.1) = S from rfl,
    hunion, Finset.card_union_of_disjoint hdisj, ← hbij, two_mul]

/-- Multiplicity of edges between vertices `u` and `v` in `P : RegularPairing n d`. -/
def edgeMult {n d : ℕ} (P : RegularPairing n d) (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun a : Fin d ↦ (P.1 (u, a)).1 = v).card

/-- Card-of-filter formula for `edgeMult`. -/
theorem edgeMult_eq {n d : ℕ} (P : RegularPairing n d) (u v : Fin n) :
    edgeMult P u v = (Finset.univ.filter fun a : Fin d ↦ (P.1 (u, a)).1 = v).card := by
  rfl

/-- `edgeMult P u v = edgeMult P v u`. -/
theorem edgeMult_comm {n d : ℕ} (P : RegularPairing n d) (u v : Fin n) :
    edgeMult P u v = edgeMult P v u := by
  unfold edgeMult
  refine Finset.card_bij (fun a _ ↦ (P.1 (u, a)).2) ?_ ?_ ?_
  · intro a ha
    have h1 : (P.1 (u, a)).1 = v := (Finset.mem_filter.mp ha).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hpair : (v, (P.1 (u, a)).2) = P.1 (u, a) := Prod.ext h1.symm rfl
    rw [hpair, P.2.1]
  · intro a₁ ha₁ a₂ ha₂ heq
    have h1 : (P.1 (u, a₁)).1 = v := (Finset.mem_filter.mp ha₁).2
    have h2 : (P.1 (u, a₂)).1 = v := (Finset.mem_filter.mp ha₂).2
    have hp : P.1 (u, a₁) = P.1 (u, a₂) := Prod.ext (h1.trans h2.symm) heq
    exact congrArg Prod.snd (P.1.injective hp)
  · intro b hb
    have h1 : (P.1 (v, b)).1 = u := (Finset.mem_filter.mp hb).2
    refine ⟨(P.1 (v, b)).2, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hpair : (u, (P.1 (v, b)).2) = P.1 (v, b) := Prod.ext h1.symm rfl
      rw [hpair, P.2.1]
    · have hpair : (u, (P.1 (v, b)).2) = P.1 (v, b) := Prod.ext h1.symm rfl
      rw [hpair, P.2.1]

/-- Total excess parallel-edge multiplicity `∑_{u < v} (edgeMult P u v - 1)`. -/
def excessMult {n d : ℕ} (P : RegularPairing n d) : ℕ :=
  ∑ u : Fin n, ∑ v : Fin n, if u < v then edgeMult P u v - 1 else 0

/-- Sum formula for `excessMult`. -/
theorem excessMult_eq {n d : ℕ} (P : RegularPairing n d) :
    excessMult P = ∑ u : Fin n, ∑ v : Fin n, if u < v then edgeMult P u v - 1 else 0 := by
  rfl

/-- A pairing is simple iff `loopCount P = 0` and `excessMult P = 0`. -/
theorem isSimplePairing_iff_counts_zero {n d : ℕ} (P : RegularPairing n d) :
    IsSimplePairing P ↔ loopCount P = 0 ∧ excessMult P = 0 := by
  constructor
  · rintro ⟨hnl, hnp⟩
    constructor
    · unfold loopCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _ h
      exact hnl x.1 x.2 h.1
    · unfold excessMult
      refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
      split_ifs with huv
      · have hle : edgeMult P u v ≤ 1 := by
          unfold edgeMult
          rw [Finset.card_le_one]
          intro a ha b hb
          by_contra hne
          exact hnp u a b hne
            ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
        omega
      · rfl
  · rintro ⟨hl0, hm0⟩
    have hlh0 : loopHalfEdges P = 0 := by rw [loopHalfEdges_eq_two_mul_loopCount, hl0]
    have hnl : ∀ u : Fin n, ∀ a : Fin d, (P.1 (u, a)).1 ≠ u := by
      intro u a h
      have hmem : (u, a) ∈ Finset.univ.filter (fun x : Fin n × Fin d ↦ (P.1 x).1 = x.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hpos : 0 < loopHalfEdges P := Finset.card_pos.mpr ⟨(u, a), hmem⟩
      omega
    refine ⟨hnl, fun u a b hab heq ↦ ?_⟩
    set v := (P.1 (u, a)).1
    have huv_ne : u ≠ v := (hnl u a).symm
    have hge2 : 2 ≤ edgeMult P u v := by
      unfold edgeMult
      have ha : a ∈ Finset.univ.filter (fun c : Fin d ↦ (P.1 (u, c)).1 = v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hb : b ∈ Finset.univ.filter (fun c : Fin d ↦ (P.1 (u, c)).1 = v) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
      have hsub : ({a, b} : Finset (Fin d)) ⊆
          Finset.univ.filter (fun c : Fin d ↦ (P.1 (u, c)).1 = v) := by
        intro c hc; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl <;> assumption
      calc 2 = ({a, b} : Finset (Fin d)).card := (Finset.card_pair hab).symm
        _ ≤ _ := Finset.card_le_card hsub
    have hzero : ∀ u' v' : Fin n, u' < v' → edgeMult P u' v' - 1 = 0 := by
      intro u' v' hlt
      have h1 := Finset.sum_eq_zero_iff.mp hm0 u' (Finset.mem_univ u')
      have h2 := Finset.sum_eq_zero_iff.mp h1 v' (Finset.mem_univ v')
      simpa [hlt] using h2
    rcases lt_or_gt_of_ne huv_ne with hlt | hgt
    · have := hzero u v hlt; omega
    · have := hzero v u hgt; rw [edgeMult_comm] at this; omega

/-- First-moment bound on self-loops: `𝔼[loopCount] ≤ d / 2` for `1 ≤ d`, `1 ≤ n`, `2 ∣ n * d`. -/
theorem expect_loopCount_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (heven : 2 ∣ n * d) :
    uniformExpect (fun P : RegularPairing n d ↦ (loopCount P : ℝ)) ≤ (d : ℝ) / 2 := by
  obtain ⟨m, hm⟩ := heven
  have hcard : Fintype.card (Fin n × Fin d) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm]
  have hm_pos : 1 ≤ m := by
    have : 1 ≤ n * d := Nat.mul_pos hn hd
    omega
  have hind : ∀ P : RegularPairing n d,
      (loopCount P : ℝ) =
        ∑ u : Fin n, ∑ a : Fin d, ∑ b : Fin d,
          if a < b ∧ P.1 (u, a) = (u, b) then (1 : ℝ) else 0 := by
    intro P
    unfold loopCount
    rw [← Finset.sum_boole (R := ℝ), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases h : (P.1 (u, a)).1 = u ∧ a < (P.1 (u, a)).2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), Finset.sum_eq_single (P.1 (u, a)).2]
      · have hpair : P.1 (u, a) = (u, (P.1 (u, a)).2) := Prod.ext h.1 rfl
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨h.2, hpair⟩)]
      · intro b _ hb
        have hnot : ¬ (a < b ∧ P.1 (u, a) = (u, b)) := fun h1 ↦ hb (congrArg Prod.snd h1.2).symm
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      · intro hc; exact absurd (Finset.mem_univ _) hc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
      symm
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hnot : ¬ (a < b ∧ P.1 (u, a) = (u, b)) := by
        rintro ⟨hlt, hEq⟩
        exact h ⟨congrArg Prod.fst hEq, by rw [hEq]; exact hlt⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
  have hexp :
      uniformExpect (fun P : RegularPairing n d ↦ (loopCount P : ℝ)) =
        ∑ u : Fin n, ∑ a : Fin d, ∑ b : Fin d,
          if a < b then (1 : ℝ) / ((2 * m - 1 : ℕ) : ℝ) else 0 := by
    simp_rw [uniformExpect_eq, hind]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hab : a < b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hab)]
      have hne : ((u, a) : Fin n × Fin d) ≠ (u, b) := fun h ↦
        (ne_of_lt hab) (congrArg Prod.snd h)
      have hp := uniformProb_pairing_one hcard hm_pos hne
      rw [uniformProb_eq] at hp
      rw [← hp]
      congr 1
      rw [← Finset.sum_boole (R := ℝ)]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      simp [hab]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
      have h0 : ∀ P : RegularPairing n d,
          (if a < b ∧ P.1 (u, a) = (u, b) then (1 : ℝ) else 0) = 0 := fun P ↦ by simp [hab]
      simp_rw [h0]
      simp
  rw [hexp]
  have hcount :
      (∑ u : Fin n, ∑ a : Fin d, ∑ b : Fin d, if a < b then (1 : ℝ) else 0) =
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) / 2 := by
    have hinner : (∑ a : Fin d, ∑ b : Fin d, if a < b then (1 : ℝ) else 0) =
        (d : ℝ) * ((d : ℝ) - 1) / 2 := by
      have h2 :
          2 * (∑ a : Fin d, ∑ b : Fin d, if a < b then (1 : ℝ) else 0) =
            ∑ a : Fin d, ∑ b : Fin d, if a ≠ b then (1 : ℝ) else 0 := by
        have hsym : (∑ a : Fin d, ∑ b : Fin d, if a < b then (1 : ℝ) else 0) =
            ∑ a : Fin d, ∑ b : Fin d, if b < a then (1 : ℝ) else 0 := Finset.sum_comm
        rw [two_mul]
        conv_lhs => rhs; rw [hsym]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hlt : a < b
        · have hgt : ¬ b < a := not_lt.mpr hlt.le
          have hne : a ≠ b := ne_of_lt hlt
          simp [hlt, hgt, hne]
        · by_cases hgt : b < a
          · have hne : a ≠ b := ne_of_gt hgt
            simp [hlt, hgt, hne]
          · have heq : a = b := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            simp [heq]
      have hne_sum : (∑ a : Fin d, ∑ b : Fin d, if a ≠ b then (1 : ℝ) else 0) =
          (d : ℝ) * ((d : ℝ) - 1) := by
        have h1 : ∀ a : Fin d, (∑ b : Fin d, if a ≠ b then (1 : ℝ) else 0) = (d : ℝ) - 1 := by
          intro a
          have hcomp : (∑ b : Fin d, if a ≠ b then (1 : ℝ) else 0) +
              (∑ b : Fin d, if a = b then (1 : ℝ) else 0) = (d : ℝ) := by
            rw [← Finset.sum_add_distrib]
            have hpt : ∀ b : Fin d,
                (if a ≠ b then (1 : ℝ) else 0) + (if a = b then (1 : ℝ) else 0) = 1 := by
              intro b; by_cases h : a = b <;> simp [h]
            simp_rw [hpt]
            simp
          have hdiag : (∑ b : Fin d, if a = b then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          linarith
        simp_rw [h1]
        simp; ring
      linarith
    simp_rw [hinner]
    simp; ring
  have hsum_eq :
      (∑ u : Fin n, ∑ a : Fin d, ∑ b : Fin d,
        if a < b then (1 : ℝ) / ((2 * m - 1 : ℕ) : ℝ) else 0) =
      ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) / 2) / ((2 * m - 1 : ℕ) : ℝ) := by
    rw [← hcount, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_eq]
  have hden_pos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) := by
    have : 0 < 2 * m - 1 := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hden_pos]
  have h2m : ((2 * m - 1 : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) - 1 := by
    have hnat : 2 * m = n * d := hm.symm
    have hpos : 1 ≤ 2 * m := by omega
    rw [Nat.cast_sub hpos, Nat.cast_one, hnat, Nat.cast_mul]
  rw [h2m]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdR : (0 : ℝ) ≤ (d : ℝ) := by positivity
  nlinarith

private theorem two_mul_pred_le_mul_pred (t : ℕ) : 2 * (t - 1) ≤ t * (t - 1) := by
  cases t with
  | zero => simp
  | succ t' =>
    cases t' with
    | zero => simp
    | succ t'' =>
      exact Nat.mul_le_mul_right _ (by omega)

/-- First-moment bound on excess parallel edges: `𝔼[excessMult] ≤ d^2` for `6 ≤ n * d`, `1 ≤ d`,
`2 ∣ n * d`. -/
theorem expect_excessMult_le {n d : ℕ} (hd : 1 ≤ d) (hnd : 6 ≤ n * d) (heven : 2 ∣ n * d) :
    uniformExpect (fun P : RegularPairing n d ↦ (excessMult P : ℝ)) ≤ (d : ℝ) ^ 2 := by
  obtain ⟨m, hm⟩ := heven
  have hcard : Fintype.card (Fin n × Fin d) = 2 * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm]
  have hm_ge3 : 3 ≤ m := by omega
  let pairSum (P : RegularPairing n d) : ℝ :=
    ∑ u : Fin n, ∑ v : Fin n, if u < v then
      ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
        if a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ P.1 (u, a₁) = (v, b₁) ∧ P.1 (u, a₂) = (v, b₂)
        then (1 : ℝ) else 0
    else 0
  have hpointwise : ∀ P : RegularPairing n d, (excessMult P : ℝ) ≤ pairSum P / 2 := by
    intro P
    unfold excessMult pairSum
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    by_cases huv : u < v
    · simp only [huv, ↓reduceIte]
      have h4 :
          (∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
            if a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ P.1 (u, a₁) = (v, b₁) ∧ P.1 (u, a₂) = (v, b₂)
            then (1 : ℝ) else 0) =
          ((edgeMult P u v * (edgeMult P u v - 1) : ℕ) : ℝ) := by
        let S := Finset.univ.filter fun a : Fin d ↦ (P.1 (u, a)).1 = v
        have hinner : ∀ a₁ a₂ : Fin d,
            (∑ b₁ : Fin d, ∑ b₂ : Fin d,
              if a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ P.1 (u, a₁) = (v, b₁) ∧ P.1 (u, a₂) = (v, b₂)
              then (1 : ℝ) else 0) =
            if a₁ ∈ S ∧ a₂ ∈ S ∧ a₁ ≠ a₂ then (1 : ℝ) else 0 := by
          intro a₁ a₂
          by_cases hcond : a₁ ∈ S ∧ a₂ ∈ S ∧ a₁ ≠ a₂
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
            obtain ⟨h1, h2, hne⟩ := hcond
            have hv1 : (P.1 (u, a₁)).1 = v := (Finset.mem_filter.mp h1).2
            have hv2 : (P.1 (u, a₂)).1 = v := (Finset.mem_filter.mp h2).2
            have hbne : (P.1 (u, a₁)).2 ≠ (P.1 (u, a₂)).2 := by
              intro hEq
              have hp : P.1 (u, a₁) = P.1 (u, a₂) := Prod.ext (hv1.trans hv2.symm) hEq
              exact hne (congrArg Prod.snd (P.1.injective hp))
            rw [Finset.sum_eq_single (P.1 (u, a₁)).2]
            · rw [Finset.sum_eq_single (P.1 (u, a₂)).2]
              · have hp1 : P.1 (u, a₁) = (v, (P.1 (u, a₁)).2) := Prod.ext hv1 rfl
                have hp2 : P.1 (u, a₂) = (v, (P.1 (u, a₂)).2) := Prod.ext hv2 rfl
                rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hne, hbne, hp1, hp2⟩)]
              · intro b₂ _ hb₂
                have hnot : ¬ (a₁ ≠ a₂ ∧ (P.1 (u, a₁)).2 ≠ b₂ ∧
                    P.1 (u, a₁) = (v, (P.1 (u, a₁)).2) ∧ P.1 (u, a₂) = (v, b₂)) :=
                  fun hc ↦ hb₂ (congrArg Prod.snd hc.2.2.2).symm
                rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
              · intro hc; exact absurd (Finset.mem_univ _) hc
            · intro b₁ _ hb₁
              refine Finset.sum_eq_zero fun b₂ _ ↦ ?_
              have hnot :
                  ¬ (a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ P.1 (u, a₁) = (v, b₁) ∧ P.1 (u, a₂) = (v, b₂)) :=
                fun hc ↦ hb₁ (congrArg Prod.snd hc.2.2.1).symm
              rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
            · intro hc; exact absurd (Finset.mem_univ _) hc
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
            refine Finset.sum_eq_zero fun b₁ _ ↦ Finset.sum_eq_zero fun b₂ _ ↦ ?_
            have hnot :
                ¬ (a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ P.1 (u, a₁) = (v, b₁) ∧ P.1 (u, a₂) = (v, b₂)) := by
              rintro ⟨hne, _, hp1, hp2⟩
              exact hcond ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hp1⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hp2⟩, hne⟩
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        simp_rw [hinner]
        have hcardS : S.card = edgeMult P u v := rfl
        rw [← hcardS]
        have h1 : ∀ a₁ : Fin d,
            (∑ a₂ : Fin d, if a₁ ∈ S ∧ a₂ ∈ S ∧ a₁ ≠ a₂ then (1 : ℝ) else 0) =
              if a₁ ∈ S then ((S.card - 1 : ℕ) : ℝ) else 0 := by
          intro a₁
          by_cases ha₁ : a₁ ∈ S
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ha₁)]
            have hfilt : (∑ a₂ : Fin d, if a₁ ∈ S ∧ a₂ ∈ S ∧ a₁ ≠ a₂ then (1 : ℝ) else 0) =
                ((S.erase a₁).card : ℝ) := by
              rw [Finset.sum_boole (R := ℝ)]
              congr 2; ext a₂
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ha₁]
              tauto
            rw [hfilt, Finset.card_erase_of_mem ha₁]
          · rw [ite_eq_right_of_eq_false _ _ (eq_false ha₁)]
            exact Finset.sum_eq_zero fun a₂ _ ↦ by simp [ha₁]
        simp_rw [h1]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
        have hfiltS : Finset.univ.filter (fun a₁ : Fin d ↦ a₁ ∈ S) = S := by ext a₁; simp
        rw [hfiltS]
      rw [h4, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      have hnat := two_mul_pred_le_mul_pred (edgeMult P u v)
      have hR : (2 : ℝ) * ((edgeMult P u v - 1 : ℕ) : ℝ) ≤
          ((edgeMult P u v * (edgeMult P u v - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    · simp [huv]
  have hexp_le :
      uniformExpect (fun P : RegularPairing n d ↦ (excessMult P : ℝ)) ≤
        uniformExpect pairSum / 2 := by
    rw [uniformExpect_eq, uniformExpect_eq, div_div,
      mul_comm (Fintype.card (RegularPairing n d) : ℝ) 2, ← div_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg (α := ℝ) _)
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun P _ ↦ hpointwise P
  have hexp_pair :
      uniformExpect pairSum =
        (∑ u : Fin n, ∑ v : Fin n, if u < v then
          ∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
            if a₁ ≠ a₂ ∧ b₁ ≠ b₂
            then (1 : ℝ) / (((2 * m - 1 : ℕ) : ℝ) * ((2 * m - 3 : ℕ) : ℝ))
            else 0
        else 0) := by
    rw [uniformExpect_eq]
    unfold pairSum
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u < v
    · simp only [huv, ↓reduceIte]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
      by_cases hab : a₁ ≠ a₂ ∧ b₁ ≠ b₂
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hab)]
        have huv_ne : u ≠ v := ne_of_lt huv
        have hp := uniformProb_pairing_two hcard (by omega)
          (a₁ := (u, a₁)) (b₁ := (v, b₁)) (a₂ := (u, a₂)) (b₂ := (v, b₂))
          (fun h ↦ huv_ne (congrArg Prod.fst h))
          (fun h ↦ hab.1 (congrArg Prod.snd h))
          (fun h ↦ huv_ne (congrArg Prod.fst h))
          (fun h ↦ huv_ne.symm (congrArg Prod.fst h))
          (fun h ↦ hab.2 (congrArg Prod.snd h))
          (fun h ↦ huv_ne (congrArg Prod.fst h))
        rw [uniformProb_eq] at hp
        rw [← hp]
        congr 1
        rw [← Finset.sum_boole (R := ℝ)]
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        simp [hab.1, hab.2]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
        have h0 : ∀ P : RegularPairing n d,
            (if a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ P.1 (u, a₁) = (v, b₁) ∧ P.1 (u, a₂) = (v, b₂)
              then (1 : ℝ) else 0) = 0 := fun P ↦ by
          have hnot : ¬ (a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ P.1 (u, a₁) = (v, b₁) ∧ P.1 (u, a₂) = (v, b₂)) := by
            rintro ⟨h1, h2, _, _⟩; exact hab ⟨h1, h2⟩
          rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
        simp_rw [h0]; simp
    · simp [huv]
  have hpair_le :
      uniformExpect pairSum ≤
        ((n : ℝ) ^ 2 / 2) * (d : ℝ) ^ 4 / (((2 * m - 1 : ℕ) : ℝ) * ((2 * m - 3 : ℕ) : ℝ)) := by
    rw [hexp_pair]
    set c : ℝ := (1 : ℝ) / (((2 * m - 1 : ℕ) : ℝ) * ((2 * m - 3 : ℕ) : ℝ))
    have hc_nonneg : 0 ≤ c := by positivity
    have hinner_le : ∀ u v : Fin n,
        (∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
          (if a₁ ≠ a₂ ∧ b₁ ≠ b₂ then c else 0)) ≤ (d : ℝ) ^ 4 * c := by
      intro u v
      calc (∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
              (if a₁ ≠ a₂ ∧ b₁ ≠ b₂ then c else 0))
          ≤ ∑ _a₁ : Fin d, ∑ _a₂ : Fin d, ∑ _b₁ : Fin d, ∑ _b₂ : Fin d, c := by
            refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ ?_
            split_ifs <;> linarith
        _ = (d : ℝ) ^ 4 * c := by simp; ring
    have huv_count :
        (∑ u : Fin n, ∑ v : Fin n, if u < v then (1 : ℝ) else 0) ≤ (n : ℝ) ^ 2 / 2 := by
      have h2 :
          2 * (∑ u : Fin n, ∑ v : Fin n, if u < v then (1 : ℝ) else 0) ≤
            ∑ _u : Fin n, ∑ _v : Fin n, (1 : ℝ) := by
        have hsym : (∑ u : Fin n, ∑ v : Fin n, if u < v then (1 : ℝ) else 0) =
            ∑ u : Fin n, ∑ v : Fin n, if v < u then (1 : ℝ) else 0 := Finset.sum_comm
        rw [two_mul]
        conv_lhs => rhs; rw [hsym]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        by_cases hlt : u < v
        · have hgt : ¬ v < u := not_lt.mpr hlt.le
          simp [hlt, hgt]
        · by_cases hgt : v < u <;> simp [hlt, hgt]
      have htot : (∑ _u : Fin n, ∑ _v : Fin n, (1 : ℝ)) = (n : ℝ) ^ 2 := by simp; ring
      linarith
    calc (∑ u : Fin n, ∑ v : Fin n, if u < v then
            (∑ a₁ : Fin d, ∑ a₂ : Fin d, ∑ b₁ : Fin d, ∑ b₂ : Fin d,
              if a₁ ≠ a₂ ∧ b₁ ≠ b₂ then c else 0)
          else 0)
        ≤ ∑ u : Fin n, ∑ v : Fin n, (if u < v then (d : ℝ) ^ 4 * c else 0) := by
          refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
          split_ifs
          · exact hinner_le u v
          · exact le_rfl
      _ = (∑ u : Fin n, ∑ v : Fin n, if u < v then (1 : ℝ) else 0) * ((d : ℝ) ^ 4 * c) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> ring
      _ ≤ ((n : ℝ) ^ 2 / 2) * ((d : ℝ) ^ 4 * c) :=
          mul_le_mul_of_nonneg_right huv_count (by positivity)
      _ = ((n : ℝ) ^ 2 / 2) * (d : ℝ) ^ 4 /
            (((2 * m - 1 : ℕ) : ℝ) * ((2 * m - 3 : ℕ) : ℝ)) := by
          dsimp [c]; ring
  have hden_ge : ((n : ℝ) * (d : ℝ)) ^ 2 / 4 ≤
      ((2 * m - 1 : ℕ) : ℝ) * ((2 * m - 3 : ℕ) : ℝ) := by
    have hnat : 2 * m = n * d := hm.symm
    have h1 : ((2 * m - 1 : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, hnat, Nat.cast_mul]
    have h3 : ((2 * m - 3 : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_ofNat, hnat, Nat.cast_mul]
    rw [h1, h3]
    have hndR : (6 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by exact_mod_cast hnd
    nlinarith
  have hden_pos : (0 : ℝ) < ((2 * m - 1 : ℕ) : ℝ) * ((2 * m - 3 : ℕ) : ℝ) := by
    have h1 : 0 < 2 * m - 1 := by omega
    have h3 : 0 < 2 * m - 3 := by omega
    positivity
  have hnd_pos : (0 : ℝ) < ((n : ℝ) * (d : ℝ)) ^ 2 / 4 := by
    have hndR : (6 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by exact_mod_cast hnd
    positivity
  calc uniformExpect (fun P : RegularPairing n d ↦ (excessMult P : ℝ))
      ≤ uniformExpect pairSum / 2 := hexp_le
    _ ≤ (((n : ℝ) ^ 2 / 2) * (d : ℝ) ^ 4 /
          (((2 * m - 1 : ℕ) : ℝ) * ((2 * m - 3 : ℕ) : ℝ))) / 2 :=
        div_le_div_of_nonneg_right hpair_le (by norm_num)
    _ ≤ (((n : ℝ) ^ 2 / 2) * (d : ℝ) ^ 4 / (((n : ℝ) * (d : ℝ)) ^ 2 / 4)) / 2 := by
        refine div_le_div_of_nonneg_right ?_ (by norm_num)
        exact div_le_div_of_nonneg_left (by positivity) hnd_pos hden_ge
    _ = (d : ℝ) ^ 2 := by
        have hndne : (n : ℝ) * (d : ℝ) ≠ 0 := by
          have : (6 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by exact_mod_cast hnd
          linarith
        have hn_ne : (n : ℝ) ≠ 0 := left_ne_zero_of_mul hndne
        have hd_ne : (d : ℝ) ≠ 0 := right_ne_zero_of_mul hndne
        field_simp; ring

/-! ### Bipartite Double Counting and Elementary $2$-Switch Operation -/

/-- Double-counting inequality on a bipartite relation between finite sets `A` and `B`. -/
theorem card_le_of_bipartite_degrees {α β : Type*}
    (A : Finset α) (B : Finset β) (R : α → β → Prop) [DecidableRel R] (d₁ d₂ : ℕ)
    (hforw : ∀ a ∈ A, d₁ ≤ (B.filter fun b ↦ R a b).card)
    (hback : ∀ b ∈ B, (A.filter fun a ↦ R a b).card ≤ d₂) :
    d₁ * A.card ≤ d₂ * B.card := by
  have h1 : d₁ * A.card ≤ ∑ a ∈ A, (B.filter fun b ↦ R a b).card := by
    calc d₁ * A.card = ∑ _a ∈ A, d₁ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ a ∈ A, (B.filter fun b ↦ R a b).card := Finset.sum_le_sum hforw
  have h2 : (∑ a ∈ A, (B.filter fun b ↦ R a b).card) =
      ∑ b ∈ B, (A.filter fun a ↦ R a b).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have h3 : (∑ b ∈ B, (A.filter fun a ↦ R a b).card) ≤ d₂ * B.card := by
    calc ∑ b ∈ B, (A.filter fun a ↦ R a b).card
        ≤ ∑ _b ∈ B, d₂ := Finset.sum_le_sum hback
      _ = d₂ * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- $2$-switch of a pairing `P` on two disjoint pairs `{x₁, P x₁}` and `{x₂, P x₂}`, replacing
them with `{x₁, x₂}` and `{P x₁, P x₂}`. -/
def switchPairing {H : Type*} [DecidableEq H] (P : Pairing H) (x₁ x₂ : H)
    (h12 : x₁ ≠ x₂) (h12' : x₁ ≠ P.1 x₂) : Pairing H := by
  let y₁ := P.1 x₁
  let y₂ := P.1 x₂
  have hy1x1 : y₁ ≠ x₁ := P.2.2 x₁
  have hy2x2 : y₂ ≠ x₂ := P.2.2 x₂
  have hy2x1 : y₂ ≠ x₁ := h12'.symm
  have hy1x2 : y₁ ≠ x₂ := fun h ↦ h12' (by dsimp [y₁] at h; rw [← h, P.2.1])
  have hy1y2 : y₁ ≠ y₂ := fun h ↦ h12 (P.1.injective h)
  let f : H → H := fun z ↦
    if z = x₁ then x₂
    else if z = x₂ then x₁
    else if z = y₁ then y₂
    else if z = y₂ then y₁
    else P.1 z
  have hinv : ∀ z, f (f z) = z := by
    intro z
    dsimp only [f]
    by_cases hz1 : z = x₁
    · subst hz1; simp [h12.symm]
    · by_cases hz2 : z = x₂
      · subst hz2; simp [h12.symm]
      · by_cases hz3 : z = y₁
        · subst hz3; simp [hy1x1, hy1x2, hy2x1, hy2x2, hy1y2.symm]
        · by_cases hz4 : z = y₂
          · subst hz4; simp [hy2x1, hy2x2, hy1y2.symm, hy1x1, hy1x2]
          · simp only [hz1, hz2, hz3, hz4, ↓reduceIte]
            have hp1 : P.1 z ≠ x₁ := fun h ↦ hz3 (by dsimp [y₁]; rw [← h, P.2.1])
            have hp2 : P.1 z ≠ x₂ := fun h ↦ hz4 (by dsimp [y₂]; rw [← h, P.2.1])
            have hp3 : P.1 z ≠ y₁ := fun h ↦ hz1 (P.1.injective h)
            have hp4 : P.1 z ≠ y₂ := fun h ↦ hz2 (P.1.injective h)
            simp [hp1, hp2, hp3, hp4, P.2.1]
  have hfp : ∀ z, f z ≠ z := by
    intro z
    dsimp only [f]
    by_cases hz1 : z = x₁
    · subst hz1; simp [h12.symm]
    · by_cases hz2 : z = x₂
      · subst hz2; simp [h12, h12.symm]
      · by_cases hz3 : z = y₁
        · subst hz3; simp [hy1x1, hy1x2, hy1y2.symm]
        · by_cases hz4 : z = y₂
          · subst hz4; simp [hy2x1, hy2x2, hy1y2.symm, hy1y2]
          · simp [hz1, hz2, hz3, hz4, P.2.2 z]
  exact ⟨⟨f, f, hinv, hinv⟩, hinv, hfp⟩

/-- `switchPairing` maps `x₁` to `x₂`, `x₂` to `x₁`, `P x₁` to `P x₂`, `P x₂` to `P x₁`, and
fixes all other edges. -/
theorem switchPairing_apply {H : Type*} [DecidableEq H] (P : Pairing H) {x₁ x₂ : H}
    (h12 : x₁ ≠ x₂) (h12' : x₁ ≠ P.1 x₂) (z : H) :
    (switchPairing P x₁ x₂ h12 h12').1 z =
      if z = x₁ then x₂
      else if z = x₂ then x₁
      else if z = P.1 x₁ then P.1 x₂
      else if z = P.1 x₂ then P.1 x₁
      else P.1 z := by
  rfl

/-- Symmetry of `switchPairing`: switching `(P x₁, P x₂)` yields the exact same pairing as
switching `(x₁, x₂)`. -/
theorem switchPairing_symm_endpoints {H : Type*} [DecidableEq H] (P : Pairing H) {x₁ x₂ : H}
    (h12 : x₁ ≠ x₂) (h12' : x₁ ≠ P.1 x₂) :
    switchPairing P (P.1 x₁) (P.1 x₂) (fun h ↦ h12 (P.1.injective h))
        (by rw [P.2.1]; exact fun h ↦ h12' (by rw [← h, P.2.1])) =
      switchPairing P x₁ x₂ h12 h12' := by
  apply Subtype.ext; ext z
  simp only [switchPairing_apply, P.2.1]
  have hy1x1 : P.1 x₁ ≠ x₁ := P.2.2 x₁
  have hy2x2 : P.1 x₂ ≠ x₂ := P.2.2 x₂
  have hy1x2 : P.1 x₁ ≠ x₂ := fun h ↦ h12' (by rw [← h, P.2.1])
  have hy1y2 : P.1 x₁ ≠ P.1 x₂ := fun h ↦ h12 (P.1.injective h)
  by_cases hz1 : z = x₁
  · subst hz1; simp [hy1x1.symm, h12']
  · by_cases hz2 : z = x₂
    · subst hz2; simp [hy1x2.symm, hy2x2.symm, h12.symm]
    · by_cases hz3 : z = P.1 x₁
      · subst hz3; simp [hy1x1, hy1x2]
      · by_cases hz4 : z = P.1 x₂
        · subst hz4; simp [hy1y2.symm, h12'.symm, hy2x2]
        · simp [hz1, hz2, hz3, hz4]

end Papers.arxiv_2011_13420

end
