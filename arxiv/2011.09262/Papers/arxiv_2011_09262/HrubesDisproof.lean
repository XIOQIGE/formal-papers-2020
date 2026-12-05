module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Gordeev, E. H. Haeusler, "Proof
   Compression and NP Versus PSPACE II: Addendum", arXiv:2011.09262,
   https://arxiv.org/abs/2011.09262, DOI: https://doi.org/10.18788/0138-0680.2022.01. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Monotone.Clique.Asymptotic
public import Papers.arxiv_2011_09262.HrubesInterpolation
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Disproof of Theorem 3 and Joint Non-Vacuity Witnesses (`arXiv:2011.09262`)

This module completes the Case-2 refutation of **Theorem 3** of Gordeev and Haeusler's
*Proof Compression and NP Versus PSPACE II: Addendum* (`arXiv:2011.09262`, L113–116 &
Appendix L454–459) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero megatheorem axioms:

1. **Short Normal Minimal ND Proofs of Hrubeš's Tautologies** (`hrubes_nd_proof`):
   For all `2 ≤ k` and `k ^ 4 ≤ n`, `hrubesTau n k` admits a normal, minimal tree-like
   intuitionistic natural deduction proof of height `O(n⁴)` (hence polynomial in the formula
   weight `propWeight (hrubesTau n k) = Θ(n⁴)`).
2. **Quasi-Polynomial Tree-Like `NM_→`-Proofs via Statman Translation** (`hrubes_nmTree_exists`):
   Applying `statmanTranslateProof` yields a normal tree-like `NM_→`-proof of
   `statmanStar (hrubesTau n k)` with `quasiWeight ≤ 142 * |(hrubesTau n k)⋆|⁴`.
3. **Unconditional Disproof of Theorem 3** (`not_theorem3_compression_nat` and
   `not_theorem3_compression`):
   If every quasi-polynomial family of tree-like `NM_→`-proofs compressed to polynomial-weight
   DAG-like `NM_→`-proofs, then `statman_back_translate` and `hrubes_monotone_circuit_of_pool`
   would produce polynomial-size monotone circuits separating `k`-cliques from
   `(k - 1)`-colorable graphs on `n` vertices, contradicting the Razborov–Alon–Boppana
   `2 ^ (2 ⌊√k⌋)` monotone circuit lower bound
   (`Cslib.Circuits.Monotone.two_pow_two_mul_sqrt_lt_size_of_separates`) at `k = m²`, `n = m⁸`.
4. **Non-Degenerate Joint-Hypothesis Witnesses** (`nonvacuity_hamiltonian_and_non_hamiltonian`,
   `nonvacuity_nmtree_and_nmdag_proof`):
   Concrete non-trivial `Fin 3` directed graphs and `NMTree`/`NMDag` proofs inhabiting all
   standing hypotheses of Definitions 1, 2, 6, Claim 7, Lemmas 4, 8, 9, and Corollary 10.
-/

public section

namespace Papers.arxiv_2011_09262

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction Cslib.BitString.Graph Cslib.Circuits

/-! ### 1. Weight Bounds on `hrubesTau n k` and `statmanStar (hrubesTau n k)` -/

private theorem edgeCount_le_sq (n : ℕ) : edgeCount n ≤ n * n := by
  rw [edgeCount_eq_choose, Nat.choose_two_right]
  exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))

private theorem clog_two_le (m : ℕ) : Nat.clog 2 m ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp
    · by_cases hm1 : m = 1
      · subst hm1; simp
      · have hm2 : 1 < m := by omega
        rw [Nat.clog_of_one_lt (by omega) hm2]
        have hdiv : (m + 2 - 1) / 2 < m := by omega
        have hrec := ih _ hdiv
        omega

private theorem list_sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have ha := h a List.mem_cons_self
    have hr := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

private theorem propWeight_hrubesTau_le {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n) :
    propWeight (hrubesTau n k) ≤ 60 * n ^ 4 := by
  have hk_le_n : k ≤ n := (Nat.le_self_pow (by omega) k).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn4_pos : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn1
  have hn_le_n4 : n ≤ n ^ 4 := Nat.le_self_pow (by omega) n
  have hn2_le_n4 : n * n ≤ n ^ 4 := by
    calc n * n = n ^ 2 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
  have hn3_le_n4 : n * n * n ≤ n ^ 4 := by
    calc n * n * n = n ^ 3 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
  have hec : edgeCount n ≤ n ^ 4 := (edgeCount_le_sq n).trans hn2_le_n4
  have hDisj : propWeight (hrubesDisj n k) ≤ 11 * n ^ 4 := by
    let l := (List.finRange (edgeCount n)).map fun e : Fin (edgeCount n) =>
      Proposition.or (.imp (.atom (HrubesAtom.pEdge (k := k) e)) ⊥)
        (.imp (.atom (HrubesAtom.rEdge (k := k) e)) ⊥)
    have hl_len : l.length = edgeCount n := by simp [l]
    have hsum : (l.map propWeight).sum ≤ l.length * 7 :=
      list_sum_map_le l propWeight 7 (fun φ hφ => by
        rcases List.mem_map.mp hφ with ⟨e, _, rfl⟩
        rfl)
    have hb := propWeight_balAnd_le l
    change propWeight (balAnd l) ≤ 11 * n ^ 4
    omega
  have hClTot : propWeight (hrubesCliqueTot n k) ≤ 5 * n ^ 4 := by
    let l := (List.finRange k).map fun u : Fin k =>
      balOr ((List.finRange n).map fun v : Fin n =>
        Proposition.atom (HrubesAtom.qClique u v))
    have hl_len : l.length ≤ n := by simp [l, hk_le_n]
    have hsum : (l.map propWeight).sum ≤ l.length * (2 * n + 1) :=
      list_sum_map_le l propWeight (2 * n + 1) (fun φ hφ => by
        rcases List.mem_map.mp hφ with ⟨u, _, rfl⟩
        let inner := (List.finRange n).map fun v : Fin n =>
          Proposition.atom (HrubesAtom.qClique u v)
        have hi_len : inner.length = n := by simp [inner]
        have hi_sum : (inner.map propWeight).sum ≤ inner.length * 1 :=
          list_sum_map_le inner propWeight 1 (fun ψ hψ => by
            rcases List.mem_map.mp hψ with ⟨v, _, rfl⟩; rfl)
        have hb := propWeight_balOr_le inner
        change propWeight (balOr inner) ≤ 2 * n + 1
        omega)
    have hb := propWeight_balAnd_le l
    change propWeight (balAnd l) ≤ 5 * n ^ 4
    nlinarith
  have hClInj : propWeight (hrubesCliqueInj n k) ≤ 9 * n ^ 4 := by
    let l := (List.finRange k).flatMap fun u : Fin k =>
      (((List.finRange k).filter (fun u' => u < u')).flatMap fun u' =>
        (List.finRange n).map fun v : Fin n =>
          Proposition.imp (.atom (HrubesAtom.qClique u v))
            (.imp (.atom (HrubesAtom.qClique u' v)) ⊥))
    have hl_len : l.length ≤ n ^ 4 := by
      have h1 : l.length ≤ k * (k * n) := by
        dsimp only [l]
        refine (list_length_flatMap_le (List.finRange k) _ (k * n) (fun u _ => ?_)).trans
          (by rw [List.length_finRange])
        refine (list_length_flatMap_le _ _ n (fun u' _ => by
          rw [List.length_map, List.length_finRange])).trans ?_
        exact Nat.mul_le_mul_right n
          ((List.length_filter_le _ _).trans (by rw [List.length_finRange]))
      have hk3 : k * (k * n) ≤ n * n * n := by
        calc k * (k * n) ≤ n * (n * n) :=
              Nat.mul_le_mul hk_le_n (Nat.mul_le_mul_right n hk_le_n)
          _ = n * n * n := by ring
      exact (h1.trans hk3).trans hn3_le_n4
    have hsum : (l.map propWeight).sum ≤ l.length * 5 :=
      list_sum_map_le l propWeight 5 (fun φ hφ => by
        rcases List.mem_flatMap.mp hφ with ⟨u, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨u', _, h2⟩
        rcases List.mem_map.mp h2 with ⟨v, _, rfl⟩
        rfl)
    have hb := propWeight_balAnd_le l
    change propWeight (balAnd l) ≤ 9 * n ^ 4
    omega
  have hClAdj : propWeight (hrubesCliqueAdj n k) ≤ 9 * n ^ 4 := by
    let l := (List.finRange k).flatMap fun u : Fin k =>
      (((List.finRange k).filter (fun u' => u < u')).flatMap fun u' =>
        (List.finRange n).flatMap fun v : Fin n =>
          (((List.finRange n).filter (fun w => w ≠ v)).map fun w =>
            if h : v ≠ w then
              Proposition.imp (.atom (HrubesAtom.qClique u v))
                (.imp (.atom (HrubesAtom.qClique u' w))
                  (.atom (HrubesAtom.pEdge (edgeEquiv n (edge h)))))
            else ⊤))
    have hl_len : l.length ≤ n ^ 4 := by
      have h1 : l.length ≤ k * (k * (n * n)) := by
        dsimp only [l]
        refine (list_length_flatMap_le (List.finRange k) _ (k * (n * n)) (fun u _ => ?_)).trans
          (by rw [List.length_finRange])
        refine (list_length_flatMap_le _ _ (n * n) (fun u' _ => ?_)).trans
          (Nat.mul_le_mul_right _
            ((List.length_filter_le _ _).trans (by rw [List.length_finRange])))
        refine (list_length_flatMap_le (List.finRange n) _ n (fun v _ => ?_)).trans
          (by rw [List.length_finRange])
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])
      calc l.length ≤ k * (k * (n * n)) := h1
        _ ≤ n * (n * (n * n)) :=
            Nat.mul_le_mul hk_le_n (Nat.mul_le_mul hk_le_n le_rfl)
        _ = n ^ 4 := by ring
    have hsum : (l.map propWeight).sum ≤ l.length * 5 :=
      list_sum_map_le l propWeight 5 (fun φ hφ => by
        rcases List.mem_flatMap.mp hφ with ⟨u, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨u', _, h2⟩
        rcases List.mem_flatMap.mp h2 with ⟨v, _, h3⟩
        rcases List.mem_map.mp h3 with ⟨w, _, rfl⟩
        split_ifs
        · change 5 ≤ 5; omega
        · change 3 ≤ 5; omega)
    have hb := propWeight_balAnd_le l
    change propWeight (balAnd l) ≤ 9 * n ^ 4
    omega
  have hColTot : propWeight (hrubesColorTot n k) ≤ 5 * n ^ 4 := by
    let l := (List.finRange n).map fun v : Fin n =>
      balOr ((List.finRange (k - 1)).map fun c : Fin (k - 1) =>
        Proposition.atom (HrubesAtom.zColor v c))
    have hl_len : l.length = n := by simp [l]
    have hsum : (l.map propWeight).sum ≤ l.length * (2 * n + 1) :=
      list_sum_map_le l propWeight (2 * n + 1) (fun φ hφ => by
        rcases List.mem_map.mp hφ with ⟨v, _, rfl⟩
        let inner := (List.finRange (k - 1)).map fun c : Fin (k - 1) =>
          Proposition.atom (HrubesAtom.zColor v c)
        have hi_len : inner.length ≤ n := by simp [inner]; omega
        have hi_sum : (inner.map propWeight).sum ≤ inner.length * 1 :=
          list_sum_map_le inner propWeight 1 (fun ψ hψ => by
            rcases List.mem_map.mp hψ with ⟨c, _, rfl⟩; rfl)
        have hb := propWeight_balOr_le inner
        change propWeight (balOr inner) ≤ 2 * n + 1
        omega)
    have hb := propWeight_balAnd_le l
    change propWeight (balAnd l) ≤ 5 * n ^ 4
    nlinarith
  have hColProp : propWeight (hrubesColorProper n k) ≤ 9 * n ^ 4 := by
    let l := (List.finRange (k - 1)).flatMap fun c : Fin (k - 1) =>
      (List.finRange n).flatMap fun v : Fin n =>
        (((List.finRange n).filter (fun w => v < w)).map fun w =>
          if h : v ≠ w then
            Proposition.imp (.atom (HrubesAtom.zColor v c))
              (.imp (.atom (HrubesAtom.zColor w c))
                (.atom (HrubesAtom.rEdge (edgeEquiv n (edge h)))))
          else ⊤)
    have hl_len : l.length ≤ n ^ 4 := by
      have h1 : l.length ≤ (k - 1) * (n * n) := by
        dsimp only [l]
        refine (list_length_flatMap_le (List.finRange (k - 1)) _ (n * n) (fun c _ => ?_)).trans
          (by rw [List.length_finRange])
        refine (list_length_flatMap_le (List.finRange n) _ n (fun v _ => ?_)).trans
          (by rw [List.length_finRange])
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])
      have hk1 : k - 1 ≤ n := by omega
      calc l.length ≤ (k - 1) * (n * n) := h1
        _ ≤ n * (n * n) := Nat.mul_le_mul_right _ hk1
        _ = n * n * n := by ring
        _ ≤ n ^ 4 := hn3_le_n4
    have hsum : (l.map propWeight).sum ≤ l.length * 5 :=
      list_sum_map_le l propWeight 5 (fun φ hφ => by
        rcases List.mem_flatMap.mp hφ with ⟨c, _, h1⟩
        rcases List.mem_flatMap.mp h1 with ⟨v, _, h2⟩
        rcases List.mem_map.mp h2 with ⟨w, _, rfl⟩
        split_ifs
        · change 5 ≤ 5; omega
        · change 3 ≤ 5; omega)
    have hb := propWeight_balAnd_le l
    change propWeight (balAnd l) ≤ 9 * n ^ 4
    omega
  simp only [hrubesTau_eq, hrubesClique_eq, hrubesColor_eq, propWeight_imp, propWeight_or,
    propWeight_and, propWeight_bot]
  omega

private theorem mem_subformulas_balAnd {Atom : Type*}
    {l : List (Proposition Atom)} {A : Proposition Atom} (hA : A ∈ l) :
    A ∈ propSubformulas (balAnd l) := by
  classical
  let d0 : Derivation (IPL Atom) {balAnd l} (balAnd l) :=
    Derivation.ass (Finset.mem_singleton_self _)
  let d := derivBalAndElim l d0 hA trivial trivial trivial
  rcases elimChain_conclusion_mem_subformulas d.1 d.2.1 d.2.2.1 d.2.2.2.1 with ⟨B, hB, hmem⟩
  rcases Finset.mem_singleton.mp hB with rfl
  exact hmem

private theorem n_le_statmanStar_hrubesTau_weight {n k : ℕ} (hk : 2 ≤ k) :
    n ≤ (statmanStar (hrubesTau n k)).weight := by
  let u₀ : Fin k := ⟨0, by omega⟩
  let u₁ : Fin k := ⟨1, by omega⟩
  have hu : u₀ < u₁ := by change (0 : ℕ) < 1; omega
  let φ : Fin n → Proposition (HrubesAtom n k) := fun v =>
    Proposition.imp (.atom (.qClique u₀ v)) (.imp (.atom (.qClique u₁ v)) ⊥)
  let ψ : Fin n → ImpFormula (Proposition (HrubesAtom n k)) := fun v =>
    .imp (.atom (φ v))
      (.imp (.atom (.atom (.qClique u₀ v))) (.atom (.imp (.atom (.qClique u₁ v)) ⊥)))
  have hψ_inj : Function.Injective ψ := by
    intro v₁ v₂ hEq
    have h1 : φ v₁ = φ v₂ := by
      injection hEq with hA _
      injection hA
    injection h1 with hA _
    injection hA with hq
    cases hq
    rfl
  have hψ_mem : ∀ v : Fin n,
      ψ v ∈ (statmanAxioms (hrubesTau n k)).toFinset := by
    intro v
    rw [List.mem_toFinset]
    have hφInj : φ v ∈ propSubformulas (hrubesCliqueInj n k) := by
      refine mem_subformulas_balAnd ?_
      rw [List.mem_flatMap]
      refine ⟨u₀, List.mem_finRange u₀, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨u₁, List.mem_filter.mpr ⟨List.mem_finRange u₁, decide_eq_true hu⟩, ?_⟩
      exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
    have hφTau : φ v ∈ propSubformulas (hrubesTau n k) := by
      refine propSubformulas_trans hφInj ?_
      simp only [hrubesTau_eq, hrubesClique_eq, propSubformulas_imp, propSubformulas_or,
        propSubformulas_and, propSubformulas_bot, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl
        (Or.inr (Or.inl (Or.inr (Or.inr (self_mem_propSubformulas _))))))))))
    exact List.mem_flatMap.mpr ⟨φ v, hφTau, by simp [φ, ψ]⟩
  have hcard : n ≤ (statmanAxioms (hrubesTau n k)).toFinset.card := by
    calc
      n = (Finset.univ : Finset (Fin n)).card := by simp
      _ = (Finset.univ.image ψ).card := (Finset.card_image_of_injective _ hψ_inj).symm
      _ ≤ (statmanAxioms (hrubesTau n k)).toFinset.card :=
        Finset.card_le_card (fun z hz => by
          rcases Finset.mem_image.mp hz with ⟨v, _, rfl⟩
          exact hψ_mem v)
  calc
    n ≤ (statmanAxioms (hrubesTau n k)).toFinset.card := hcard
    _ ≤ (statmanAxioms (hrubesTau n k)).length := List.toFinset_card_le _
    _ ≤ (statmanStar (hrubesTau n k)).weight := by
      rw [statmanStar_eq, ImpFormula.weight_imps]; omega

/-! ### 2. Normal Minimal Natural Deduction Proof of `hrubesTau n k` -/

private theorem deriv_ctx_eq_cast {Atom : Type*} [DecidableEq Atom]
    {Γ Δ : Ctx Atom} {A : Proposition Atom}
    (h : Γ = Δ) (d : Derivation (IPL Atom) Γ A) :
    derivIsNormal (h ▸ d) = derivIsNormal d ∧
    derivIsMinimal (h ▸ d) = derivIsMinimal d ∧
    derivHeight (h ▸ d) = derivHeight d := by
  subst h; exact ⟨rfl, rfl, rfl⟩

private def edgeNegAtom {n : ℕ} (k : ℕ) (e : Fin (edgeCount n)) (b : Bool) :
    Proposition (HrubesAtom n k) :=
  if b then .imp (.atom (.rEdge e)) ⊥ else .imp (.atom (.pEdge e)) ⊥

private def edgeSuffixCtx {n : ℕ} (k : ℕ) (m : ℕ) (x : Fin (edgeCount n) → Bool) :
    Ctx (HrubesAtom n k) :=
  (Finset.univ.filter fun e : Fin (edgeCount n) => m ≤ e.val).image
    fun e => edgeNegAtom k e (x e)

private def edgeFullCtx {n : ℕ} (k : ℕ) (x : Fin (edgeCount n) → Bool) :
    Ctx (HrubesAtom n k) :=
  Finset.univ.image fun e => edgeNegAtom k e (x e)

private theorem edgeSuffixCtx_zero {n : ℕ} (k : ℕ) (x : Fin (edgeCount n) → Bool) :
    edgeSuffixCtx k 0 x = edgeFullCtx k x := by
  simp [edgeSuffixCtx, edgeFullCtx]

private theorem edgeSuffixCtx_top {n : ℕ} (k : ℕ) (x : Fin (edgeCount n) → Bool) :
    edgeSuffixCtx k (edgeCount n) x = ∅ := by
  ext φ
  simp only [edgeSuffixCtx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro e he
  omega

private theorem edgeSuffixCtx_update {n k m : ℕ} (hm : m < edgeCount n)
    (x : Fin (edgeCount n) → Bool) (b : Bool) :
    insert (hrubesDisj n k) (edgeSuffixCtx k m (Function.update x ⟨m, hm⟩ b)) =
      insert (edgeNegAtom k ⟨m, hm⟩ b)
        (insert (hrubesDisj n k) (edgeSuffixCtx k (m + 1) x)) := by
  ext φ
  simp only [edgeSuffixCtx, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | ⟨e, he, rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · by_cases hem : e = ⟨m, hm⟩
      · subst hem; rw [Function.update_self]; exact Or.inl rfl
      · have hgt : m + 1 ≤ e.val := by
          have hne : e.val ≠ m := fun h => hem (Fin.ext h)
          omega
        rw [Function.update_of_ne hem]
        exact Or.inr (Or.inr ⟨e, hgt, rfl⟩)
  · rintro (rfl | rfl | ⟨e, he, rfl⟩)
    · refine Or.inr ⟨⟨m, hm⟩, le_rfl, ?_⟩
      rw [Function.update_self]
    · exact Or.inl rfl
    · have hem : e ≠ ⟨m, hm⟩ := fun h => by subst h; simp at he
      refine Or.inr ⟨e, by omega, ?_⟩
      rw [Function.update_of_ne hem]

private def cliqueSuffixCtx {n k : ℕ} (m : ℕ) (f : Fin k → Fin n) :
    Ctx (HrubesAtom n k) :=
  (Finset.univ.filter fun u : Fin k => m ≤ u.val).image
    fun u => Proposition.atom (.qClique u (f u))

private theorem cliqueSuffixCtx_top {n k : ℕ} (f : Fin k → Fin n) :
    cliqueSuffixCtx k f = ∅ := by
  ext φ
  simp only [cliqueSuffixCtx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro u hu; omega

private theorem cliqueSuffixCtx_update {n k m : ℕ} (Γ₁ : Ctx (HrubesAtom n k))
    (hm : m < k) (f : Fin k → Fin n) (v : Fin n) :
    Γ₁ ∪ cliqueSuffixCtx m (Function.update f ⟨m, hm⟩ v) =
      insert (.atom (.qClique ⟨m, hm⟩ v)) (Γ₁ ∪ cliqueSuffixCtx (m + 1) f) := by
  ext φ
  simp only [cliqueSuffixCtx, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hΓ | ⟨u, hu, rfl⟩)
    · exact Or.inr (Or.inl hΓ)
    · by_cases hum : u = ⟨m, hm⟩
      · subst hum; rw [Function.update_self]; exact Or.inl rfl
      · have hgt : m + 1 ≤ u.val := by
          have hne : u.val ≠ m := fun h => hum (Fin.ext h)
          omega
        rw [Function.update_of_ne hum]
        exact Or.inr (Or.inr ⟨u, hgt, rfl⟩)
  · rintro (rfl | hΓ | ⟨u, hu, rfl⟩)
    · refine Or.inr ⟨⟨m, hm⟩, le_rfl, ?_⟩
      rw [Function.update_self]
    · exact Or.inl hΓ
    · have hum : u ≠ ⟨m, hm⟩ := fun h => by subst h; simp at hu
      refine Or.inr ⟨u, by omega, ?_⟩
      rw [Function.update_of_ne hum]

private theorem hrubesCliqueLeaf {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n)
    (x : Fin (edgeCount n) → Bool) (hx : clique n k x = false)
    (f : Fin k → Fin n) :
    ∃ d : Derivation (IPL (HrubesAtom n k))
      (insert (hrubesClique n k) (insert (hrubesDisj n k) (edgeFullCtx k x)) ∪
        cliqueSuffixCtx 0 f) ⊥,
      derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ n ^ 4 + 10 := by
  classical
  let Γ₀ := insert (hrubesDisj n k) (edgeFullCtx k x)
  let Γ₁ := insert (hrubesClique n k) Γ₀
  let Δ := Γ₁ ∪ cliqueSuffixCtx 0 f
  have hk_le_n : k ≤ n := (Nat.le_self_pow (by omega) k).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn3_le_n4 : n * n * n ≤ n ^ 4 := by
    calc n * n * n = n ^ 3 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
  let dCl : Derivation (IPL (HrubesAtom n k)) Δ (hrubesClique n k) :=
    Derivation.ass (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  by_cases hfinj : Function.Injective f
  · let s : Finset (Fin n) := Finset.univ.image f
    have hs_card : s.card = k := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hnot_cont : ¬ Clique.Contains x s := by
      intro hcont
      have htrue : clique n k x = true := decide_eq_true ⟨s, hs_card, hcont⟩
      rw [hx] at htrue; cases htrue
    have hnot_cl : ¬ (graph x).IsClique (s : Set (Fin n)) :=
      fun hcl => hnot_cont (Clique.contains_iff_isClique.mpr hcl)
    have hmiss : ∃ (u₁ u₂ : Fin k) (hne : f u₁ ≠ f u₂),
        u₁ < u₂ ∧ x (edgeEquiv n (edge hne)) = false := by
      by_contra hall
      push Not at hall
      apply hnot_cl
      intro v₁ hv₁ v₂ hv₂ hne
      rcases Finset.mem_image.mp hv₁ with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp hv₂ with ⟨u₂, _, rfl⟩
      have hu_ne : u₁ ≠ u₂ := fun h => hne (congrArg f h)
      rcases lt_or_gt_of_ne hu_ne with hlt | hgt
      · rw [graph_adj hne]
        cases hxe : x (edgeEquiv n (edge hne)) with
        | true => rfl
        | false => exact absurd hxe (hall u₁ u₂ hne hlt)
      · rw [(graph x).adj_comm, graph_adj hne.symm]
        cases hxe : x (edgeEquiv n (edge hne.symm)) with
        | true => rfl
        | false => exact absurd hxe (hall u₂ u₁ hne.symm hgt)
    let u₁ := Classical.choose hmiss
    let u₂ := Classical.choose (Classical.choose_spec hmiss)
    have hne : f u₁ ≠ f u₂ :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec hmiss))
    have hsp := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec hmiss))
    have hlt : u₁ < u₂ := hsp.1
    let eIdx := edgeEquiv n (edge hne)
    have hxe : x eIdx = false := hsp.2
    let dAdj : Derivation (IPL (HrubesAtom n k)) Δ (hrubesCliqueAdj n k) :=
      Derivation.andE₂ dCl
    let listAdj := (List.finRange k).flatMap fun u : Fin k =>
      (((List.finRange k).filter (fun u' => u < u')).flatMap fun u' =>
        (List.finRange n).flatMap fun v : Fin n =>
          (((List.finRange n).filter (fun w => w ≠ v)).map fun w =>
            if h : v ≠ w then
              Proposition.imp (.atom (HrubesAtom.qClique u v))
                (.imp (.atom (HrubesAtom.qClique u' w))
                  (.atom (HrubesAtom.pEdge (edgeEquiv n (edge h)))))
            else ⊤))
    let target : Proposition (HrubesAtom n k) :=
      Proposition.imp (.atom (.qClique u₁ (f u₁)))
        (.imp (.atom (.qClique u₂ (f u₂))) (.atom (.pEdge eIdx)))
    have hmem : target ∈ listAdj := by
      simp only [listAdj, target, List.mem_flatMap]
      refine ⟨u₁, List.mem_finRange u₁, u₂,
        List.mem_filter.mpr ⟨List.mem_finRange u₂, decide_eq_true hlt⟩,
        f u₁, List.mem_finRange _, ?_⟩
      rw [List.mem_map]
      refine ⟨f u₂, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hne.symm⟩, ?_⟩
      split_ifs
      rfl
    let dImp := derivBalAndElim listAdj dAdj hmem ⟨trivial, trivial⟩ trivial trivial
    let dq₁ : Derivation (IPL (HrubesAtom n k)) Δ (.atom (.qClique u₁ (f u₁))) :=
      Derivation.ass (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, rfl⟩))
    let dq₂ : Derivation (IPL (HrubesAtom n k)) Δ (.atom (.qClique u₂ (f u₂))) :=
      Derivation.ass (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, rfl⟩))
    let dp : Derivation (IPL (HrubesAtom n k)) Δ (.atom (.pEdge eIdx)) :=
      Derivation.impE (Derivation.impE dImp.1 dq₁) dq₂
    have hneg_mem : Proposition.imp (.atom (.pEdge eIdx)) ⊥ ∈ Δ := by
      refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
      refine Finset.mem_image.mpr ⟨eIdx, Finset.mem_univ _, ?_⟩
      simp [edgeNegAtom, eIdx, hxe]
    let dneg : Derivation (IPL (HrubesAtom n k)) Δ (.imp (.atom (.pEdge eIdx)) ⊥) :=
      Derivation.ass hneg_mem
    let dBot : Derivation (IPL (HrubesAtom n k)) Δ ⊥ := Derivation.impE dneg dp
    refine ⟨dBot, ?_, ?_, ?_⟩
    · exact ⟨trivial, ⟨⟨dImp.2.1, trivial, dImp.2.2.2.1⟩, trivial, trivial⟩, trivial⟩
    · exact ⟨trivial, ⟨⟨dImp.2.2.1, trivial⟩, trivial⟩⟩
    · have hlen : listAdj.length ≤ n ^ 4 := by
        have h1 : listAdj.length ≤ k * (k * (n * n)) := by
          dsimp only [listAdj]
          refine (list_length_flatMap_le (List.finRange k) _ (k * (n * n)) (fun u _ => ?_)).trans
            (by rw [List.length_finRange])
          refine (list_length_flatMap_le _ _ (n * n) (fun u' _ => ?_)).trans
            (Nat.mul_le_mul_right _
              ((List.length_filter_le _ _).trans (by rw [List.length_finRange])))
          refine (list_length_flatMap_le (List.finRange n) _ n (fun v _ => ?_)).trans
            (by rw [List.length_finRange])
          rw [List.length_map]
          exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])
        calc listAdj.length ≤ k * (k * (n * n)) := h1
          _ ≤ n * (n * (n * n)) := Nat.mul_le_mul hk_le_n (Nat.mul_le_mul hk_le_n le_rfl)
          _ = n ^ 4 := by ring
      have hcl : Nat.clog 2 listAdj.length ≤ n ^ 4 :=
        (clog_two_le _).trans hlen
      have hh : derivHeight dImp.1 ≤ 1 + Nat.clog 2 listAdj.length := dImp.2.2.2.2
      simp only [dBot, dneg, dp, dq₁, dq₂, derivHeight_ass, derivHeight_impE]
      omega
  · have hrep : ∃ u₁ u₂ : Fin k, u₁ < u₂ ∧ f u₁ = f u₂ := by
      unfold Function.Injective at hfinj
      push Not at hfinj
      rcases hfinj with ⟨a, b, hab, hne⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨a, b, hlt, hab⟩
      · exact ⟨b, a, hgt, hab.symm⟩
    let u₁ := Classical.choose hrep
    let u₂ := Classical.choose (Classical.choose_spec hrep)
    have hsp := Classical.choose_spec (Classical.choose_spec hrep)
    have hlt : u₁ < u₂ := hsp.1
    have hfeq : f u₁ = f u₂ := hsp.2
    let dInj : Derivation (IPL (HrubesAtom n k)) Δ (hrubesCliqueInj n k) :=
      Derivation.andE₂ (Derivation.andE₁ dCl)
    let listInj := (List.finRange k).flatMap fun u : Fin k =>
      (((List.finRange k).filter (fun u' => u < u')).flatMap fun u' =>
        (List.finRange n).map fun v : Fin n =>
          Proposition.imp (.atom (HrubesAtom.qClique u v))
            (.imp (.atom (HrubesAtom.qClique u' v)) ⊥))
    let target : Proposition (HrubesAtom n k) :=
      Proposition.imp (.atom (.qClique u₁ (f u₁)))
        (.imp (.atom (.qClique u₂ (f u₁))) ⊥)
    have hmem : target ∈ listInj := by
      simp only [listInj, target, List.mem_flatMap]
      refine ⟨u₁, List.mem_finRange u₁, u₂,
        List.mem_filter.mpr ⟨List.mem_finRange u₂, decide_eq_true hlt⟩, ?_⟩
      exact List.mem_map.mpr ⟨f u₁, List.mem_finRange _, rfl⟩
    let dImp := derivBalAndElim listInj dInj hmem
      ⟨⟨trivial, trivial⟩, trivial⟩ trivial trivial
    let dq₁ : Derivation (IPL (HrubesAtom n k)) Δ (.atom (.qClique u₁ (f u₁))) :=
      Derivation.ass (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, rfl⟩))
    let dq₂ : Derivation (IPL (HrubesAtom n k)) Δ (.atom (.qClique u₂ (f u₁))) :=
      Derivation.ass (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩,
          by rw [hfeq]⟩))
    let dBot : Derivation (IPL (HrubesAtom n k)) Δ ⊥ :=
      Derivation.impE (Derivation.impE dImp.1 dq₁) dq₂
    refine ⟨dBot, ?_, ?_, ?_⟩
    · exact ⟨⟨dImp.2.1, trivial, dImp.2.2.2.1⟩, trivial, trivial⟩
    · exact ⟨⟨dImp.2.2.1, trivial⟩, trivial⟩
    · have hlen : listInj.length ≤ n ^ 4 := by
        have h1 : listInj.length ≤ k * (k * n) := by
          dsimp only [listInj]
          refine (list_length_flatMap_le (List.finRange k) _ (k * n) (fun u _ => ?_)).trans
            (by rw [List.length_finRange])
          refine (list_length_flatMap_le _ _ n (fun u' _ => by
            rw [List.length_map, List.length_finRange])).trans ?_
          exact Nat.mul_le_mul_right n
            ((List.length_filter_le _ _).trans (by rw [List.length_finRange]))
        calc listInj.length ≤ k * (k * n) := h1
          _ ≤ n * (n * n) := Nat.mul_le_mul hk_le_n (Nat.mul_le_mul_right n hk_le_n)
          _ = n * n * n := by ring
          _ ≤ n ^ 4 := hn3_le_n4
      have hcl : Nat.clog 2 listInj.length ≤ n ^ 4 := (clog_two_le _).trans hlen
      have hh : derivHeight dImp.1 ≤ 2 + Nat.clog 2 listInj.length := dImp.2.2.2.2
      simp only [dBot, dq₁, dq₂, derivHeight_ass, derivHeight_impE]
      omega

private theorem buildCliqueTree {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n)
    (x : Fin (edgeCount n) → Bool) (hx : clique n k x = false)
    (m : ℕ) (hm : m ≤ k) (f : Fin k → Fin n) :
    ∃ d : Derivation (IPL (HrubesAtom n k))
      (insert (hrubesClique n k) (insert (hrubesDisj n k) (edgeFullCtx k x)) ∪
        cliqueSuffixCtx m f) ⊥,
      derivIsNormal d ∧ derivIsMinimal d ∧
        derivHeight d ≤ n ^ 4 + 10 + m * (2 * n + 4) := by
  classical
  induction m generalizing f with
  | zero =>
    rcases hrubesCliqueLeaf hk hn x hx f with ⟨d, hn', hm', hh'⟩
    exact ⟨d, hn', hm', by simpa using hh'⟩
  | succ m ih =>
    have hk_le_n : k ≤ n := (Nat.le_self_pow (by omega) k).trans hn
    have hn1 : 1 ≤ n := by omega
    have hmk : m < k := Nat.lt_of_succ_le hm
    let Γ₁ := insert (hrubesClique n k) (insert (hrubesDisj n k) (edgeFullCtx k x))
    let Δ := Γ₁ ∪ cliqueSuffixCtx (m + 1) f
    let dCl : Derivation (IPL (HrubesAtom n k)) Δ (hrubesClique n k) :=
      Derivation.ass (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    let dTot : Derivation (IPL (HrubesAtom n k)) Δ (hrubesCliqueTot n k) :=
      Derivation.andE₁ (Derivation.andE₁ dCl)
    let listTot := (List.finRange k).map fun u : Fin k =>
      balOr ((List.finRange n).map fun v : Fin n =>
        Proposition.atom (HrubesAtom.qClique u v))
    let disjM := (List.finRange n).map fun v : Fin n =>
      Proposition.atom (HrubesAtom.qClique ⟨m, hmk⟩ v)
    have hmemTot : balOr disjM ∈ listTot :=
      List.mem_map.mpr ⟨⟨m, hmk⟩, List.mem_finRange _, rfl⟩
    let dMajor := derivBalAndElim listTot dTot hmemTot
      ⟨⟨trivial, trivial⟩, trivial⟩ trivial trivial
    have hneDisj : disjM ≠ [] := by
      intro heq
      have h0 : (⟨0, hn1⟩ : Fin n) ∈ List.finRange n := List.mem_finRange _
      exact List.ne_nil_of_mem (List.mem_map_of_mem h0) heq
    let bH := n ^ 4 + 10 + m * (2 * n + 4)
    have hbr : ∀ A ∈ disjM, ∃ d : Derivation (IPL (HrubesAtom n k)) (insert A Δ) ⊥,
        derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ bH := by
      intro A hA
      rcases List.mem_map.mp hA with ⟨v, _, rfl⟩
      rcases ih (Nat.le_of_lt hmk) (Function.update f ⟨m, hmk⟩ v) with
        ⟨sub_d, sub_n, sub_m, sub_h⟩
      have hctx : Γ₁ ∪ cliqueSuffixCtx m (Function.update f ⟨m, hmk⟩ v) =
          insert (.atom (.qClique ⟨m, hmk⟩ v)) Δ :=
        cliqueSuffixCtx_update Γ₁ hmk f v
      have hc := deriv_ctx_eq_cast hctx sub_d
      exact ⟨hctx ▸ sub_d, by rw [hc.1]; exact sub_n, by rw [hc.2.1]; exact sub_m,
        by rw [hc.2.2]; exact sub_h⟩
    let branches : ∀ A ∈ disjM, { d : Derivation (IPL (HrubesAtom n k)) (insert A Δ) ⊥ //
        derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ bH } :=
      fun A hA => ⟨Classical.choose (hbr A hA), Classical.choose_spec (hbr A hA)⟩
    let res := derivBalOrElim disjM hneDisj dMajor.1 dMajor.2.1 dMajor.2.2.1 dMajor.2.2.2.1
      bH branches
    refine ⟨res.1, res.2.1, res.2.2.1, ?_⟩
    have hh := res.2.2.2
    have hmajH : derivHeight dMajor.1 ≤ 2 + n := by
      have hm1 : derivHeight dMajor.1 ≤ 2 + Nat.clog 2 listTot.length := dMajor.2.2.2.2
      have hcl : Nat.clog 2 listTot.length ≤ n :=
        (clog_two_le _).trans (by simp [listTot, hk_le_n])
      omega
    have hclDisj : Nat.clog 2 disjM.length ≤ n :=
      (clog_two_le _).trans (by simp [disjM])
    dsimp only [bH] at hh
    have hmul : (m + 1) * (2 * n + 4) = m * (2 * n + 4) + 2 * n + 4 := by ring
    omega

private def colorSuffixCtx {n k : ℕ} (vOf : Fin k → Fin n) (m : ℕ)
    (g : Fin k → Fin (k - 1)) : Ctx (HrubesAtom n k) :=
  (Finset.univ.filter fun u : Fin k => m ≤ u.val).image
    fun u => Proposition.atom (.zColor (vOf u) (g u))

private theorem colorSuffixCtx_top {n k : ℕ} (vOf : Fin k → Fin n)
    (g : Fin k → Fin (k - 1)) : colorSuffixCtx vOf k g = ∅ := by
  ext φ
  simp only [colorSuffixCtx, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_exists, not_and]
  intro u hu; omega

private theorem colorSuffixCtx_update {n k m : ℕ} (Γ₂ : Ctx (HrubesAtom n k))
    (vOf : Fin k → Fin n) (hm : m < k) (g : Fin k → Fin (k - 1)) (c : Fin (k - 1)) :
    Γ₂ ∪ colorSuffixCtx vOf m (Function.update g ⟨m, hm⟩ c) =
      insert (.atom (.zColor (vOf ⟨m, hm⟩) c)) (Γ₂ ∪ colorSuffixCtx vOf (m + 1) g) := by
  ext φ
  simp only [colorSuffixCtx, Finset.mem_union, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (hΓ | ⟨u, hu, rfl⟩)
    · exact Or.inr (Or.inl hΓ)
    · by_cases hum : u = ⟨m, hm⟩
      · subst hum; rw [Function.update_self]; exact Or.inl rfl
      · have hgt : m + 1 ≤ u.val := by
          have hne : u.val ≠ m := fun h => hum (Fin.ext h)
          omega
        rw [Function.update_of_ne hum]
        exact Or.inr (Or.inr ⟨u, hgt, rfl⟩)
  · rintro (rfl | hΓ | ⟨u, hu, rfl⟩)
    · refine Or.inr ⟨⟨m, hm⟩, le_rfl, ?_⟩
      rw [Function.update_self]
    · exact Or.inl hΓ
    · have hum : u ≠ ⟨m, hm⟩ := fun h => by subst h; simp at hu
      refine Or.inr ⟨u, by omega, ?_⟩
      rw [Function.update_of_ne hum]

private theorem hrubesColorLeaf {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n)
    (x : Fin (edgeCount n) → Bool)
    (s : Finset (Fin n)) (hxs : Clique.Contains x s)
    (emb : Fin k ≃ s) (g : Fin k → Fin (k - 1)) :
    ∃ d : Derivation (IPL (HrubesAtom n k))
      (insert (hrubesColor n k) (insert (hrubesDisj n k) (edgeFullCtx k x)) ∪
        colorSuffixCtx (fun u => (emb u).1) 0 g) ⊥,
      derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ n ^ 4 + 10 := by
  classical
  let Γ₀ := insert (hrubesDisj n k) (edgeFullCtx k x)
  let Γ₂ := insert (hrubesColor n k) Γ₀
  let vOf : Fin k → Fin n := fun u => (emb u).1
  let Δ := Γ₂ ∪ colorSuffixCtx vOf 0 g
  have hk_le_n : k ≤ n := (Nat.le_self_pow (by omega) k).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn3_le_n4 : n * n * n ≤ n ^ 4 := by
    calc n * n * n = n ^ 3 := by ring
      _ ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by omega)
  have hlt_card : Fintype.card (Fin (k - 1)) < Fintype.card (Fin k) := by
    simp; omega
  have hpig : ∃ u₁ u₂ : Fin k, u₁ ≠ u₂ ∧ g u₁ = g u₂ :=
    Fintype.exists_ne_map_eq_of_card_lt g hlt_card
  have hord : ∃ u₁ u₂ : Fin k, vOf u₁ < vOf u₂ ∧ g u₁ = g u₂ := by
    rcases hpig with ⟨a, b, hab, hgab⟩
    have hvne : vOf a ≠ vOf b := fun h => hab (emb.injective (Subtype.ext h))
    rcases lt_or_gt_of_ne hvne with hlt | hgt
    · exact ⟨a, b, hlt, hgab⟩
    · exact ⟨b, a, hgt, hgab.symm⟩
  let u₁ := Classical.choose hord
  let u₂ := Classical.choose (Classical.choose_spec hord)
  have hsp := Classical.choose_spec (Classical.choose_spec hord)
  have hlt : vOf u₁ < vOf u₂ := hsp.1
  have hne : vOf u₁ ≠ vOf u₂ := ne_of_lt hlt
  have hgeq : g u₁ = g u₂ := hsp.2
  let c := g u₁
  let eIdx := edgeEquiv n (edge hne)
  have hxe : x eIdx = true := by
    refine hxs (edge hne) ?_
    rw [toFinset_edge, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨(emb u₁).2, (emb u₂).2⟩
  let dCol : Derivation (IPL (HrubesAtom n k)) Δ (hrubesColor n k) :=
    Derivation.ass (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
  let dProp : Derivation (IPL (HrubesAtom n k)) Δ (hrubesColorProper n k) :=
    Derivation.andE₂ dCol
  let listProp := (List.finRange (k - 1)).flatMap fun c₀ : Fin (k - 1) =>
    (List.finRange n).flatMap fun v : Fin n =>
      (((List.finRange n).filter (fun w => v < w)).map fun w =>
        if h : v ≠ w then
          Proposition.imp (.atom (HrubesAtom.zColor v c₀))
            (.imp (.atom (HrubesAtom.zColor w c₀))
              (.atom (HrubesAtom.rEdge (edgeEquiv n (edge h)))))
        else ⊤)
  let target : Proposition (HrubesAtom n k) :=
    Proposition.imp (.atom (.zColor (vOf u₁) c))
      (.imp (.atom (.zColor (vOf u₂) c)) (.atom (.rEdge eIdx)))
  have hmem : target ∈ listProp := by
    simp only [listProp, target, List.mem_flatMap]
    refine ⟨c, List.mem_finRange c, vOf u₁, List.mem_finRange _, ?_⟩
    rw [List.mem_map]
    refine ⟨vOf u₂, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hlt⟩, ?_⟩
    split_ifs
    rfl
  let dImp := derivBalAndElim listProp dProp hmem ⟨trivial, trivial⟩ trivial trivial
  let dz₁ : Derivation (IPL (HrubesAtom n k)) Δ (.atom (.zColor (vOf u₁) c)) :=
    Derivation.ass (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩, rfl⟩))
  let dz₂ : Derivation (IPL (HrubesAtom n k)) Δ (.atom (.zColor (vOf u₂) c)) :=
    Derivation.ass (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩,
        by dsimp only [c]; rw [hgeq]⟩))
  let dr : Derivation (IPL (HrubesAtom n k)) Δ (.atom (.rEdge eIdx)) :=
    Derivation.impE (Derivation.impE dImp.1 dz₁) dz₂
  have hneg_mem : Proposition.imp (.atom (.rEdge eIdx)) ⊥ ∈ Δ := by
    refine Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_))
    refine Finset.mem_image.mpr ⟨eIdx, Finset.mem_univ _, ?_⟩
    simp [edgeNegAtom, eIdx, hxe]
  let dneg : Derivation (IPL (HrubesAtom n k)) Δ (.imp (.atom (.rEdge eIdx)) ⊥) :=
    Derivation.ass hneg_mem
  let dBot : Derivation (IPL (HrubesAtom n k)) Δ ⊥ := Derivation.impE dneg dr
  refine ⟨dBot, ?_, ?_, ?_⟩
  · exact ⟨trivial, ⟨⟨dImp.2.1, trivial, dImp.2.2.2.1⟩, trivial, trivial⟩, trivial⟩
  · exact ⟨trivial, ⟨⟨dImp.2.2.1, trivial⟩, trivial⟩⟩
  · have hlen : listProp.length ≤ n ^ 4 := by
      have h1 : listProp.length ≤ (k - 1) * (n * n) := by
        dsimp only [listProp]
        refine (list_length_flatMap_le (List.finRange (k - 1)) _ (n * n) (fun c₀ _ => ?_)).trans
          (by rw [List.length_finRange])
        refine (list_length_flatMap_le (List.finRange n) _ n (fun v _ => ?_)).trans
          (by rw [List.length_finRange])
        rw [List.length_map]
        exact (List.length_filter_le _ _).trans (by rw [List.length_finRange])
      have hk1 : k - 1 ≤ n := by omega
      calc listProp.length ≤ (k - 1) * (n * n) := h1
        _ ≤ n * (n * n) := Nat.mul_le_mul_right _ hk1
        _ = n * n * n := by ring
        _ ≤ n ^ 4 := hn3_le_n4
    have hcl : Nat.clog 2 listProp.length ≤ n ^ 4 := (clog_two_le _).trans hlen
    have hh : derivHeight dImp.1 ≤ 1 + Nat.clog 2 listProp.length := dImp.2.2.2.2
    simp only [dBot, dneg, dr, dz₁, dz₂, derivHeight_ass, derivHeight_impE]
    omega

private theorem buildColorTree {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n)
    (x : Fin (edgeCount n) → Bool)
    (s : Finset (Fin n)) (hxs : Clique.Contains x s) (emb : Fin k ≃ s)
    (m : ℕ) (hm : m ≤ k) (g : Fin k → Fin (k - 1)) :
    ∃ d : Derivation (IPL (HrubesAtom n k))
      (insert (hrubesColor n k) (insert (hrubesDisj n k) (edgeFullCtx k x)) ∪
        colorSuffixCtx (fun u => (emb u).1) m g) ⊥,
      derivIsNormal d ∧ derivIsMinimal d ∧
        derivHeight d ≤ n ^ 4 + 10 + m * (2 * n + 4) := by
  classical
  induction m generalizing g with
  | zero =>
    rcases hrubesColorLeaf hk hn x s hxs emb g with ⟨d, hn', hm', hh'⟩
    exact ⟨d, hn', hm', by simpa using hh'⟩
  | succ m ih =>
    have hk_le_n : k ≤ n := (Nat.le_self_pow (by omega) k).trans hn
    have hmk : m < k := Nat.lt_of_succ_le hm
    let Γ₂ := insert (hrubesColor n k) (insert (hrubesDisj n k) (edgeFullCtx k x))
    let vOf : Fin k → Fin n := fun u => (emb u).1
    let Δ := Γ₂ ∪ colorSuffixCtx vOf (m + 1) g
    let dCol : Derivation (IPL (HrubesAtom n k)) Δ (hrubesColor n k) :=
      Derivation.ass (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
    let dTot : Derivation (IPL (HrubesAtom n k)) Δ (hrubesColorTot n k) :=
      Derivation.andE₁ dCol
    let listTot := (List.finRange n).map fun v : Fin n =>
      balOr ((List.finRange (k - 1)).map fun c : Fin (k - 1) =>
        Proposition.atom (HrubesAtom.zColor v c))
    let disjM := (List.finRange (k - 1)).map fun c : Fin (k - 1) =>
      Proposition.atom (HrubesAtom.zColor (vOf ⟨m, hmk⟩) c)
    have hmemTot : balOr disjM ∈ listTot :=
      List.mem_map.mpr ⟨vOf ⟨m, hmk⟩, List.mem_finRange _, rfl⟩
    let dMajor := derivBalAndElim listTot dTot hmemTot
      ⟨trivial, trivial⟩ trivial trivial
    have hneDisj : disjM ≠ [] := by
      intro heq
      have h0 : (⟨0, by omega⟩ : Fin (k - 1)) ∈ List.finRange (k - 1) := List.mem_finRange _
      exact List.ne_nil_of_mem (List.mem_map_of_mem h0) heq
    let bH := n ^ 4 + 10 + m * (2 * n + 4)
    have hbr : ∀ A ∈ disjM, ∃ d : Derivation (IPL (HrubesAtom n k)) (insert A Δ) ⊥,
        derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ bH := by
      intro A hA
      rcases List.mem_map.mp hA with ⟨c, _, rfl⟩
      rcases ih (Nat.le_of_lt hmk) (Function.update g ⟨m, hmk⟩ c) with
        ⟨sub_d, sub_n, sub_m, sub_h⟩
      have hctx : Γ₂ ∪ colorSuffixCtx vOf m (Function.update g ⟨m, hmk⟩ c) =
          insert (.atom (.zColor (vOf ⟨m, hmk⟩) c)) Δ :=
        colorSuffixCtx_update Γ₂ vOf hmk g c
      have hc := deriv_ctx_eq_cast hctx sub_d
      exact ⟨hctx ▸ sub_d, by rw [hc.1]; exact sub_n, by rw [hc.2.1]; exact sub_m,
        by rw [hc.2.2]; exact sub_h⟩
    let branches : ∀ A ∈ disjM, { d : Derivation (IPL (HrubesAtom n k)) (insert A Δ) ⊥ //
        derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ bH } :=
      fun A hA => ⟨Classical.choose (hbr A hA), Classical.choose_spec (hbr A hA)⟩
    let res := derivBalOrElim disjM hneDisj dMajor.1 dMajor.2.1 dMajor.2.2.1 dMajor.2.2.2.1
      bH branches
    refine ⟨res.1, res.2.1, res.2.2.1, ?_⟩
    have hh := res.2.2.2
    have hmajH : derivHeight dMajor.1 ≤ 1 + n := by
      have hm1 : derivHeight dMajor.1 ≤ 1 + Nat.clog 2 listTot.length := dMajor.2.2.2.2
      have hcl : Nat.clog 2 listTot.length ≤ n :=
        (clog_two_le _).trans (by simp [listTot])
      omega
    have hclDisj : Nat.clog 2 disjM.length ≤ n :=
      (clog_two_le _).trans (by simp [disjM]; omega)
    dsimp only [bH] at hh
    have hmul : (m + 1) * (2 * n + 4) = m * (2 * n + 4) + 2 * n + 4 := by ring
    omega

private theorem orI₁_impI_spec {Atom : Type*} [DecidableEq Atom]
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (d : Derivation (IPL Atom) (insert A Γ) ⊥) :
    derivIsNormal (Derivation.orI₁ (B := B) (Derivation.impI Γ d)) = derivIsNormal d ∧
    derivIsMinimal (Derivation.orI₁ (B := B) (Derivation.impI Γ d)) = derivIsMinimal d ∧
    derivHeight (Derivation.orI₁ (B := B) (Derivation.impI Γ d)) = derivHeight d + 2 :=
  ⟨rfl, rfl, rfl⟩

private theorem orI₂_impI_spec {Atom : Type*} [DecidableEq Atom]
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (d : Derivation (IPL Atom) (insert B Γ) ⊥) :
    derivIsNormal (Derivation.orI₂ (A := A) (Derivation.impI Γ d)) = derivIsNormal d ∧
    derivIsMinimal (Derivation.orI₂ (A := A) (Derivation.impI Γ d)) = derivIsMinimal d ∧
    derivHeight (Derivation.orI₂ (A := A) (Derivation.impI Γ d)) = derivHeight d + 2 :=
  ⟨rfl, rfl, rfl⟩

private theorem impI_spec {Atom : Type*} [DecidableEq Atom]
    {Γ : Ctx Atom} {A B : Proposition Atom}
    (d : Derivation (IPL Atom) (insert A Γ) B) :
    derivIsNormal (Derivation.impI Γ d) = derivIsNormal d ∧
    derivIsMinimal (Derivation.impI Γ d) = derivIsMinimal d ∧
    derivHeight (Derivation.impI Γ d) = derivHeight d + 1 :=
  ⟨rfl, rfl, rfl⟩

private theorem hrubes_k_n_bounds {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n) :
    k ≤ n ∧ 1 ≤ n ∧ n * n ≤ n ^ 4 := by
  have hk_le_n : k ≤ n := (Nat.le_self_pow (by omega) k).trans hn
  have hn1 : 1 ≤ n := by omega
  refine ⟨hk_le_n, hn1, ?_⟩
  calc n * n = n ^ 2 := by ring
    _ ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by omega)

private theorem hrubesEdgeLeaf {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n)
    (x : Fin (edgeCount n) → Bool) :
    ∃ d : Derivation (IPL (HrubesAtom n k))
      (insert (hrubesDisj n k) (edgeFullCtx k x))
      (Cslib.Logic.HasOr.or (.imp (hrubesClique n k) ⊥) (.imp (hrubesColor n k) ⊥)),
      derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ 7 * n ^ 4 + 25 := by
  classical
  let Γ₀ := insert (hrubesDisj n k) (edgeFullCtx k x)
  rcases hrubes_k_n_bounds hk hn with ⟨hk_le_n, hn1, hn2_le_n4⟩
  have hn_le_n4 : n ≤ n ^ 4 := Nat.le_self_pow (by omega) n
  cases hclq : clique n k x with
  | false =>
    let f₀ : Fin k → Fin n := fun _ => ⟨0, hn1⟩
    rcases buildCliqueTree hk hn x hclq k le_rfl f₀ with ⟨dTree, hdN, hdM, hdH⟩
    have hctx : insert (hrubesClique n k) Γ₀ ∪ cliqueSuffixCtx k f₀ =
        insert (hrubesClique n k) Γ₀ := by
      rw [cliqueSuffixCtx_top, Finset.union_empty]
    have hcast := deriv_ctx_eq_cast hctx dTree
    have hsp := orI₁_impI_spec (B := .imp (hrubesColor n k) ⊥) (hctx ▸ dTree)
    refine ⟨Derivation.orI₁ (Derivation.impI Γ₀ (hctx ▸ dTree)),
      by rw [hsp.1, hcast.1]; exact hdN,
      by rw [hsp.2.1, hcast.2.1]; exact hdM, ?_⟩
    rw [hsp.2.2, hcast.2.2]
    have hk_mul : k * (2 * n + 4) ≤ 2 * (n * n) + 4 * n := by
      calc k * (2 * n + 4) ≤ n * (2 * n + 4) := Nat.mul_le_mul_right _ hk_le_n
        _ = 2 * (n * n) + 4 * n := by ring
    omega
  | true =>
    rcases of_decide_eq_true hclq with ⟨s, hs_card, hs_cont⟩
    have hcard : Fintype.card (Fin k) = Fintype.card s := by
      rw [Fintype.card_fin, Fintype.card_coe, hs_card]
    let emb : Fin k ≃ s := Fintype.equivOfCardEq hcard
    let g₀ : Fin k → Fin (k - 1) := fun _ => ⟨0, by omega⟩
    rcases buildColorTree hk hn x s hs_cont emb k le_rfl g₀ with ⟨dTree, hdN, hdM, hdH⟩
    let vOf : Fin k → Fin n := fun u => (emb u).1
    have hctx : insert (hrubesColor n k) Γ₀ ∪ colorSuffixCtx vOf k g₀ =
        insert (hrubesColor n k) Γ₀ := by
      rw [colorSuffixCtx_top, Finset.union_empty]
    have hcast := deriv_ctx_eq_cast hctx dTree
    have hsp := orI₂_impI_spec (A := .imp (hrubesClique n k) ⊥) (hctx ▸ dTree)
    refine ⟨Derivation.orI₂ (Derivation.impI Γ₀ (hctx ▸ dTree)),
      by rw [hsp.1, hcast.1]; exact hdN,
      by rw [hsp.2.1, hcast.2.1]; exact hdM, ?_⟩
    rw [hsp.2.2, hcast.2.2]
    have hk_mul : k * (2 * n + 4) ≤ 2 * (n * n) + 4 * n := by
      calc k * (2 * n + 4) ≤ n * (2 * n + 4) := Nat.mul_le_mul_right _ hk_le_n
        _ = 2 * (n * n) + 4 * n := by ring
    omega

private theorem buildEdgeTree {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n)
    (m : ℕ) (hm : m ≤ edgeCount n) (x : Fin (edgeCount n) → Bool) :
    ∃ d : Derivation (IPL (HrubesAtom n k))
      (insert (hrubesDisj n k) (edgeSuffixCtx k m x))
      (Cslib.Logic.HasOr.or (.imp (hrubesClique n k) ⊥) (.imp (hrubesColor n k) ⊥)),
      derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ 7 * n ^ 4 + 25 + m := by
  classical
  induction m generalizing x with
  | zero =>
    rcases hrubesEdgeLeaf hk hn x with ⟨dBase, hdN, hdM, hdH⟩
    have hEq : insert (hrubesDisj n k) (edgeFullCtx k x) =
        insert (hrubesDisj n k) (edgeSuffixCtx k 0 x) := by
      rw [edgeSuffixCtx_zero]
    have hc := deriv_ctx_eq_cast hEq dBase
    exact ⟨hEq ▸ dBase, by rw [hc.1]; exact hdN, by rw [hc.2.1]; exact hdM,
      by rw [hc.2.2]; simpa using hdH⟩
  | succ m ih =>
    rcases hrubes_k_n_bounds hk hn with ⟨_, _, hn2_le_n4⟩
    have hme : m < edgeCount n := Nat.lt_of_succ_le hm
    let em : Fin (edgeCount n) := ⟨m, hme⟩
    let Γ := insert (hrubesDisj n k) (edgeSuffixCtx k (m + 1) x)
    let C : Proposition (HrubesAtom n k) :=
      Cslib.Logic.HasOr.or (.imp (hrubesClique n k) ⊥) (.imp (hrubesColor n k) ⊥)
    let dDisj : Derivation (IPL (HrubesAtom n k)) Γ (hrubesDisj n k) :=
      Derivation.ass (Finset.mem_insert_self _ _)
    let listD := (List.finRange (edgeCount n)).map fun e : Fin (edgeCount n) =>
      Proposition.or (.imp (.atom (HrubesAtom.pEdge (k := k) e)) ⊥)
        (.imp (.atom (HrubesAtom.rEdge (k := k) e)) ⊥)
    have hmem : Cslib.Logic.HasOr.or (.imp (.atom (.pEdge em)) ⊥)
        (.imp (.atom (.rEdge em)) ⊥) ∈ listD :=
      List.mem_map.mpr ⟨em, List.mem_finRange em, rfl⟩
    let dMajor := derivBalAndElim listD dDisj hmem trivial trivial trivial
    rcases ih (Nat.le_of_lt hme) (Function.update x em false) with ⟨subF, subFN, subFM, subFH⟩
    rcases ih (Nat.le_of_lt hme) (Function.update x em true) with ⟨subT, subTN, subTM, subTH⟩
    have hctxF : insert (hrubesDisj n k) (edgeSuffixCtx k m (Function.update x em false)) =
        insert (.imp (.atom (.pEdge em)) ⊥) Γ :=
      edgeSuffixCtx_update hme x false
    have hctxT : insert (hrubesDisj n k) (edgeSuffixCtx k m (Function.update x em true)) =
        insert (.imp (.atom (.rEdge em)) ⊥) Γ :=
      edgeSuffixCtx_update hme x true
    have hcF := deriv_ctx_eq_cast hctxF subF
    have hcT := deriv_ctx_eq_cast hctxT subT
    let bF : Derivation (IPL (HrubesAtom n k)) (insert (.imp (.atom (.pEdge em)) ⊥) Γ) C :=
      hctxF ▸ subF
    let bT : Derivation (IPL (HrubesAtom n k)) (insert (.imp (.atom (.rEdge em)) ⊥) Γ) C :=
      hctxT ▸ subT
    refine ⟨Derivation.orE dMajor.1 bF bT,
      ⟨dMajor.2.1, by dsimp only [bF]; rw [hcF.1]; exact subFN,
        by dsimp only [bT]; rw [hcT.1]; exact subTN, dMajor.2.2.2.1⟩,
      ⟨dMajor.2.2.1, by dsimp only [bF]; rw [hcF.2.1]; exact subFM,
        by dsimp only [bT]; rw [hcT.2.1]; exact subTM⟩, ?_⟩
    have hmajH : derivHeight dMajor.1 ≤ n ^ 4 := by
      have hm1 : derivHeight dMajor.1 ≤ 0 + Nat.clog 2 listD.length := dMajor.2.2.2.2
      have hcl : Nat.clog 2 listD.length ≤ n ^ 4 :=
        (clog_two_le _).trans (by
          simp only [listD, List.length_map, List.length_finRange]
          exact (edgeCount_le_sq n).trans hn2_le_n4)
      omega
    have hhF : derivHeight bF ≤ 7 * n ^ 4 + 25 + m := by
      dsimp only [bF]; rw [hcF.2.2]; exact subFH
    have hhT : derivHeight bT ≤ 7 * n ^ 4 + 25 + m := by
      dsimp only [bT]; rw [hcT.2.2]; exact subTH
    simp only [derivHeight_orE]; omega

/-- Normal minimal tree-like intuitionistic ND proof of `hrubesTau n k` (`2 ≤ k`, `k ^ 4 ≤ n`)
of height `≤ 8 * n⁴ + 26`. -/
theorem hrubes_nd_proof {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n) :
    ∃ d : Derivation (IPL (HrubesAtom n k)) ∅ (hrubesTau n k),
      derivIsNormal d ∧ derivIsMinimal d ∧ derivHeight d ≤ 8 * n ^ 4 + 26 := by
  rcases hrubes_k_n_bounds hk hn with ⟨_, _, hn2_le_n4⟩
  let x₀ : Fin (edgeCount n) → Bool := fun _ => false
  rcases buildEdgeTree (n := n) (k := k) hk hn (edgeCount n) le_rfl x₀ with
    ⟨dTree, hdN, hdM, hdH⟩
  have hctx : insert (hrubesDisj n k) (edgeSuffixCtx k (edgeCount n) x₀) =
      insert (hrubesDisj n k) ∅ := by rw [edgeSuffixCtx_top]
  have hcast := deriv_ctx_eq_cast hctx dTree
  have hsp := impI_spec (Γ := ∅) (hctx ▸ dTree)
  let dRoot : Derivation (IPL (HrubesAtom n k)) ∅
      (Cslib.Logic.HasImp.imp (hrubesDisj n k)
        (Cslib.Logic.HasOr.or (.imp (hrubesClique n k) ⊥) (.imp (hrubesColor n k) ⊥))) :=
    Derivation.impI ∅ (hctx ▸ dTree)
  have hN : derivIsNormal dRoot := by dsimp only [dRoot]; rw [hsp.1, hcast.1]; exact hdN
  have hM : derivIsMinimal dRoot := by dsimp only [dRoot]; rw [hsp.2.1, hcast.2.1]; exact hdM
  have hH : derivHeight dRoot ≤ 8 * n ^ 4 + 26 := by
    dsimp only [dRoot]; rw [hsp.2.2, hcast.2.2]
    have hec : edgeCount n ≤ n ^ 4 := (edgeCount_le_sq n).trans hn2_le_n4
    omega
  exact ⟨dRoot, hN, hM, hH⟩

/-- Statman translation of `hrubes_nd_proof` yields a normal tree-like `NM_→`-proof of
`statmanStar (hrubesTau n k)` with `quasiWeight ≤ 142 * |(hrubesTau n k)⋆|⁴`. -/
theorem hrubes_nmTree_exists {n k : ℕ} (hk : 2 ≤ k) (hn : k ^ 4 ≤ n) :
    ∃ t : NMTree (Proposition (HrubesAtom n k)),
      t.conclusion = statmanStar (hrubesTau n k) ∧
      t.IsProof ∧
      t.IsNormal ∧
      t.quasiWeight ≤ 142 * (statmanStar (hrubesTau n k)).weight ^ 4 := by
  let d_nd := hrubes_nd_proof (n := n) (k := k) hk hn
  rcases d_nd with ⟨d, hdn, hdm, hdh⟩
  have hs := statmanTranslateProof_spec d hdn hdm
  set t := statmanTranslateProof d
  set ρ := statmanStar (hrubesTau n k)
  have hk_le_n : k ≤ n := (Nat.le_self_pow (by omega) k).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_le_ρ : n ≤ ρ.weight := n_le_statmanStar_hrubesTau_weight hk
  have hρ_pos : 1 ≤ ρ.weight := le_trans hn1 hn_le_ρ
  have hn4 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n hn1
  have hn4_le_ρ4 : n ^ 4 ≤ ρ.weight ^ 4 := Nat.pow_le_pow_left hn_le_ρ 4
  have hρ2_le_ρ4 : ρ.weight * ρ.weight ≤ ρ.weight ^ 4 := by
    calc ρ.weight * ρ.weight = ρ.weight ^ 2 := by ring
      _ ≤ ρ.weight ^ 4 := Nat.pow_le_pow_right hρ_pos (by omega)
  have hρ1_le_ρ4 : ρ.weight ≤ ρ.weight ^ 4 := Nat.le_self_pow (by omega) ρ.weight
  have hq : t.quasiWeight ≤ 4 * derivHeight d + ρ.weight * ρ.weight + ρ.weight :=
    hs.2.2.2.2.2
  refine ⟨t, hs.1, hs.2.1, hs.2.2.1, ?_⟩
  omega

/-! ### 3. Countable Atom Encoding `Proposition (HrubesAtom n k) → ℕ` -/

private def encHrubesAtom {n k : ℕ} : HrubesAtom n k → ℕ
  | .pEdge e => Nat.pair 0 e.val
  | .rEdge e => Nat.pair 1 e.val
  | .qClique u v => Nat.pair 2 (Nat.pair u.val v.val)
  | .zColor v c => Nat.pair 3 (Nat.pair v.val c.val)

private theorem encHrubesAtom_injective {n k : ℕ} :
    Function.Injective (@encHrubesAtom n k) := by
  intro a₁ a₂ h
  have hu := congrArg Nat.unpair h
  cases a₁ <;> cases a₂ <;>
    simp only [encHrubesAtom, Nat.unpair_pair, Prod.mk.injEq] at hu <;>
    try omega
  · exact congrArg HrubesAtom.pEdge (Fin.ext hu.2)
  · exact congrArg HrubesAtom.rEdge (Fin.ext hu.2)
  · have hp := congrArg Nat.unpair hu.2
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
    exact congrArg₂ HrubesAtom.qClique (Fin.ext hp.1) (Fin.ext hp.2)
  · have hp := congrArg Nat.unpair hu.2
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
    exact congrArg₂ HrubesAtom.zColor (Fin.ext hp.1) (Fin.ext hp.2)

private def encHrubesProp {n k : ℕ} : Proposition (HrubesAtom n k) → ℕ
  | .atom a => Nat.pair 0 (encHrubesAtom a)
  | .falsum => Nat.pair 1 0
  | .and A B => Nat.pair 2 (Nat.pair (encHrubesProp A) (encHrubesProp B))
  | .or A B => Nat.pair 3 (Nat.pair (encHrubesProp A) (encHrubesProp B))
  | .imp A B => Nat.pair 4 (Nat.pair (encHrubesProp A) (encHrubesProp B))

private theorem encHrubesProp_injective {n k : ℕ} :
    Function.Injective (@encHrubesProp n k) := by
  intro φ₁
  induction φ₁ with
  | atom a₁ =>
    intro φ₂ h
    have hu := congrArg Nat.unpair h
    cases φ₂ <;> simp only [encHrubesProp, Nat.unpair_pair, Prod.mk.injEq] at hu <;> try omega
    exact congrArg Proposition.atom (encHrubesAtom_injective hu.2)
  | falsum =>
    intro φ₂ h
    have hu := congrArg Nat.unpair h
    cases φ₂ <;> simp only [encHrubesProp, Nat.unpair_pair, Prod.mk.injEq] at hu <;> try omega
    rfl
  | and A₁ B₁ ihA ihB =>
    intro φ₂ h
    have hu := congrArg Nat.unpair h
    cases φ₂ <;> simp only [encHrubesProp, Nat.unpair_pair, Prod.mk.injEq] at hu <;> try omega
    have hp := congrArg Nat.unpair hu.2
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
    exact congrArg₂ Proposition.and (ihA hp.1) (ihB hp.2)
  | or A₁ B₁ ihA ihB =>
    intro φ₂ h
    have hu := congrArg Nat.unpair h
    cases φ₂ <;> simp only [encHrubesProp, Nat.unpair_pair, Prod.mk.injEq] at hu <;> try omega
    have hp := congrArg Nat.unpair hu.2
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
    exact congrArg₂ Proposition.or (ihA hp.1) (ihB hp.2)
  | imp A₁ B₁ ihA ihB =>
    intro φ₂ h
    have hu := congrArg Nat.unpair h
    cases φ₂ <;> simp only [encHrubesProp, Nat.unpair_pair, Prod.mk.injEq] at hu <;> try omega
    have hp := congrArg Nat.unpair hu.2
    simp only [Nat.unpair_pair, Prod.mk.injEq] at hp
    exact congrArg₂ Proposition.imp (ihA hp.1) (ihB hp.2)

private noncomputable def decHrubesProp {n k : ℕ} : ℕ → Proposition (HrubesAtom n k) :=
  @Function.invFun _ _ ⟨.falsum⟩ encHrubesProp

private theorem decHrubesProp_encHrubesProp {n k : ℕ} (φ : Proposition (HrubesAtom n k)) :
    decHrubesProp (encHrubesProp φ) = φ :=
  @Function.leftInverse_invFun _ _ ⟨.falsum⟩ encHrubesProp encHrubesProp_injective φ

private theorem impFormula_map_leftInverse {α β : Type*} (f : α → β) (g : β → α)
    (hfg : ∀ a, g (f a) = a) (ψ : ImpFormula α) :
    (ψ.map f).map g = ψ := by
  induction ψ with
  | atom a => simp [hfg a]
  | imp A B ihA ihB => simp [ihA, ihB]

/-! ### 4. Polynomial Growth vs. Exponential Lower Bound -/

private theorem poly_eval_bound (q : Polynomial ℕ) :
    ∃ C D : ℕ, ∀ x : ℕ, q.eval x ≤ C * (x + 1) ^ D := by
  refine Polynomial.induction_on' q ?_ ?_
  · rintro p r ⟨C₁, D₁, h₁⟩ ⟨C₂, D₂, h₂⟩
    refine ⟨C₁ + C₂, max D₁ D₂, fun x => ?_⟩
    have hp1 : (x + 1) ^ D₁ ≤ (x + 1) ^ max D₁ D₂ :=
      Nat.pow_le_pow_right (by omega) (le_max_left _ _)
    have hp2 : (x + 1) ^ D₂ ≤ (x + 1) ^ max D₁ D₂ :=
      Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    calc
      (p + r).eval x = p.eval x + r.eval x := Polynomial.eval_add
      _ ≤ C₁ * (x + 1) ^ D₁ + C₂ * (x + 1) ^ D₂ := Nat.add_le_add (h₁ x) (h₂ x)
      _ ≤ C₁ * (x + 1) ^ max D₁ D₂ + C₂ * (x + 1) ^ max D₁ D₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hp1) (Nat.mul_le_mul_left _ hp2)
      _ = (C₁ + C₂) * (x + 1) ^ max D₁ D₂ := by ring
  · intro d a
    refine ⟨a, d, fun x => ?_⟩
    rw [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) d)

private theorem two_mul_le_two_pow : ∀ s : ℕ, 2 ≤ s → 2 * s ≤ 2 ^ s := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    rw [Nat.pow_succ]
    omega

private theorem exp_beats_poly (A B : ℕ) :
    ∃ m : ℕ, 2 ≤ m ∧ A * m ^ B ≤ 2 ^ (2 * m) := by
  let s := A + B + 2
  let r := 2 ^ s
  let m := 2 ^ r
  have hs : 2 ≤ s := by dsimp only [s]; omega
  have hslt : s < r := Nat.lt_two_pow_self
  have hAr : A < r := by dsimp only [s] at hslt; omega
  have hBr : B < r := by dsimp only [s] at hslt; omega
  have hr4 : 4 ≤ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
  have hm2 : 2 ≤ m := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
  have hAB : A + r * B ≤ r * r := by nlinarith
  have hrr : r * r ≤ m := by
    calc r * r = 2 ^ s * 2 ^ s := rfl
      _ = 2 ^ (2 * s) := by rw [← Nat.pow_add, Nat.two_mul]
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (two_mul_le_two_pow s hs)
  have hexp : A + r * B ≤ 2 * m := by omega
  refine ⟨m, hm2, ?_⟩
  calc
    A * m ^ B ≤ 2 ^ A * (2 ^ r) ^ B :=
      Nat.mul_le_mul (Nat.le_of_lt Nat.lt_two_pow_self) le_rfl
    _ = 2 ^ (A + r * B) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by omega) hexp

/-! ### 5. Public Disproof of Theorem 3 (`AddendumHamiltonian1.tex:113-116, 454-459`) -/

/-- **Disproof of Theorem 3 over countable atom alphabet `ℕ`** (`AddendumHamiltonian1.tex:113-116`
and Appendix L454–459): It is false that every quasi-polynomial family of tree-like `NM_→`-proofs
is compressible into polynomial-weight DAG-like `NM_→`-proofs. Proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem not_theorem3_compression_nat : ¬ Theorem3CompressionNat := by
  intro hThm3
  let p₀ : Polynomial ℕ := Polynomial.C 142 * Polynomial.X ^ 4
  rcases hThm3 p₀ with ⟨q, hq⟩
  rcases poly_eval_bound q with ⟨C_q, D_q, hq_bound⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℕ, K₁ = 49 * 60 ^ 3 + 1 := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℕ, E₁ = 96 * D_q + 32 := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K₂ : ℕ, K₂ = C_q * K₁ ^ D_q + 65 := ⟨_, rfl⟩
  obtain ⟨K₃, hK₃⟩ : ∃ K₃ : ℕ, K₃ = 300000 * K₂ ^ 6 + 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 12 * K₃ ^ 3 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = E₁ * 6 * 3 := ⟨_, rfl⟩
  rcases exp_beats_poly A B with ⟨m, hm2, hm_exp⟩
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = m ^ 2 := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℕ, n = m ^ 8 := ⟨_, rfl⟩
  have hm1 : 1 ≤ m := by omega
  have hk2 : 2 ≤ k := by rw [hk_def]; exact hm2.trans (Nat.le_self_pow (by omega) m)
  have hn_eq : k ^ 4 = n := by rw [hk_def, hn_def, ← Nat.pow_mul]
  have hn : k ^ 4 ≤ n := hn_eq.le
  rcases hrubes_nmTree_exists (n := n) (k := k) hk2 hn with
    ⟨t_raw, ht_raw_c, ht_raw_p, _, ht_raw_q⟩
  set τ := hrubesTau n k
  set ρ_raw := statmanStar τ
  let ρ : ImpFormula ℕ := ρ_raw.map encHrubesProp
  have hρ_wt_eq : ρ.weight = ρ_raw.weight := ImpFormula.weight_map encHrubesProp ρ_raw
  let t : NMTree ℕ := t_raw.map encHrubesProp
  have ht_conc : t.conclusion = ρ := by rw [NMTree.conclusion_map, ht_raw_c]
  have ht_prf : t.IsProof := NMTree.isProof_map encHrubesProp ht_raw_p
  have ht_qw : t.quasiWeight ≤ p₀.eval ρ.weight := by
    have hqw_map : t.quasiWeight ≤ t_raw.quasiWeight := by
      simp only [NMTree.quasiWeight_eq, t, NMTree.height_map]
      exact Nat.add_le_add_left (NMTree.distinctFormulaWeight_map_le _ _) _
    have hp_eval : p₀.eval ρ.weight = 142 * ρ_raw.weight ^ 4 := by simp [p₀, hρ_wt_eq]
    rw [hp_eval]; exact hqw_map.trans ht_raw_q
  rcases hq ρ t ht_conc ht_prf ht_qw with ⟨G_nat, hG_conc, hG_prf, hG_wt⟩
  let G : NMDag (Proposition (HrubesAtom n k)) := G_nat.map decHrubesProp
  have hG_isPrf : G.IsProof := NMDag.isProof_map decHrubesProp hG_prf
  have hG_c : G.conclusion = statmanStar τ := by
    rw [NMDag.conclusion_map, hG_conc]
    exact impFormula_map_leftInverse encHrubesProp decHrubesProp decHrubesProp_encHrubesProp ρ_raw
  have hG_w : G.weight ≤ C_q * (ρ.weight + 1) ^ D_q := by
    rw [NMDag.weight_map]
    exact hG_wt.trans (hq_bound ρ.weight)
  rcases statman_back_translate τ G hG_isPrf hG_c with ⟨F₀, hF_sub, hF_pool, hF_len⟩
  rcases hrubes_monotone_circuit_of_pool F₀ hF_sub hF_pool with ⟨C, hC_sz, hC_sep⟩
  have hlow := Cslib.Circuits.Monotone.two_pow_two_mul_sqrt_lt_size_of_separates hk2 hn hC_sep
  have hsqrt : Nat.sqrt k = m := by
    rw [hk_def, sq]; exact Nat.sqrt_eq m
  rw [hsqrt] at hlow
  have hτ_wt : propWeight τ ≤ 60 * m ^ 32 := by
    have h1 := propWeight_hrubesTau_le hk2 hn
    have h2 : n ^ 4 = m ^ 32 := by rw [hn_def, ← Nat.pow_mul]
    rwa [h2] at h1
  have hρ_bound : ρ.weight + 1 ≤ K₁ * m ^ 96 := by
    have hs := statmanStar_weight_le τ
    rw [← hρ_wt_eq] at hs
    have h1 : ρ.weight ≤ 49 * (60 * m ^ 32) ^ 3 :=
      hs.trans (Nat.mul_le_mul_left 49 (Nat.pow_le_pow_left hτ_wt 3))
    have h2 : 49 * (60 * m ^ 32) ^ 3 = (49 * 60 ^ 3) * m ^ 96 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
    have hm96 : 1 ≤ m ^ 96 := Nat.one_le_pow 96 m hm1
    rw [h2] at h1
    calc
      ρ.weight + 1 ≤ (49 * 60 ^ 3) * m ^ 96 + 1 * m ^ 96 :=
        Nat.add_le_add h1 (by simpa using hm96)
      _ = (49 * 60 ^ 3 + 1) * m ^ 96 := (Nat.add_mul _ _ _).symm
      _ = K₁ * m ^ 96 := by rw [← hK₁]
  have hG_bound : G.weight ≤ C_q * K₁ ^ D_q * m ^ (96 * D_q) := by
    calc
      G.weight ≤ C_q * (ρ.weight + 1) ^ D_q := hG_w
      _ ≤ C_q * (K₁ * m ^ 96) ^ D_q :=
        Nat.mul_le_mul_left C_q (Nat.pow_le_pow_left hρ_bound D_q)
      _ = C_q * K₁ ^ D_q * m ^ (96 * D_q) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
  have hM_bound : G.weight + propWeight τ + 5 ≤ K₂ * m ^ E₁ := by
    have hp1 : m ^ (96 * D_q) ≤ m ^ E₁ :=
      Nat.pow_le_pow_right hm1 (by rw [hE₁]; omega)
    have hp2 : m ^ 32 ≤ m ^ E₁ :=
      Nat.pow_le_pow_right hm1 (by rw [hE₁]; omega)
    have hp3 : 1 ≤ m ^ E₁ := Nat.one_le_pow E₁ m hm1
    have h1 : G.weight ≤ C_q * K₁ ^ D_q * m ^ E₁ :=
      hG_bound.trans (Nat.mul_le_mul_left _ hp1)
    have h2 : propWeight τ ≤ 60 * m ^ E₁ :=
      hτ_wt.trans (Nat.mul_le_mul_left 60 hp2)
    have h3 : 5 ≤ 5 * m ^ E₁ := by omega
    calc
      G.weight + propWeight τ + 5
        ≤ C_q * K₁ ^ D_q * m ^ E₁ + 60 * m ^ E₁ + 5 * m ^ E₁ :=
          Nat.add_le_add (Nat.add_le_add h1 h2) h3
      _ = (C_q * K₁ ^ D_q + 65) * m ^ E₁ := by ring
      _ = K₂ * m ^ E₁ := by rw [← hK₂]
  have hF_bound : F₀.length + 1 ≤ K₃ * m ^ (E₁ * 6) := by
    have h1 : F₀.length ≤ 300000 * (K₂ * m ^ E₁) ^ 6 :=
      hF_len.trans (Nat.mul_le_mul_left 300000 (Nat.pow_le_pow_left hM_bound 6))
    have h2 : 300000 * (K₂ * m ^ E₁) ^ 6 = (300000 * K₂ ^ 6) * m ^ (E₁ * 6) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
    have hp : 1 ≤ m ^ (E₁ * 6) := Nat.one_le_pow (E₁ * 6) m hm1
    rw [h2] at h1
    calc
      F₀.length + 1 ≤ (300000 * K₂ ^ 6) * m ^ (E₁ * 6) + 1 * m ^ (E₁ * 6) :=
        Nat.add_le_add h1 (by simpa using hp)
      _ = (300000 * K₂ ^ 6 + 1) * m ^ (E₁ * 6) := (Nat.add_mul _ _ _).symm
      _ = K₃ * m ^ (E₁ * 6) := by rw [← hK₃]
  have hC_bound : C.size ≤ A * m ^ B := by
    calc
      C.size ≤ 12 * (F₀.length + 1) ^ 3 := hC_sz
      _ ≤ 12 * (K₃ * m ^ (E₁ * 6)) ^ 3 :=
        Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hF_bound 3)
      _ = (12 * K₃ ^ 3) * m ^ (E₁ * 6 * 3) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
      _ = A * m ^ B := by rw [← hA, ← hB]
  have hlt_self : 2 ^ (2 * m) < 2 ^ (2 * m) :=
    lt_of_lt_of_le hlow (hC_bound.trans hm_exp)
  exact Nat.lt_irrefl _ hlt_self

/-- **Disproof of Theorem 3** (`AddendumHamiltonian1.tex:113-116` and Appendix L454–459):
Quasi-polynomial tree-like `NM_→`-proofs are *not* polynomially compressible into DAG-like
`NM_→`-proofs. Proved unconditionally under standard Lean axioms. -/
theorem not_theorem3_compression : ¬ Theorem3Compression := by
  intro h
  refine not_theorem3_compression_nat ?_
  intro p
  rcases h p with ⟨q, hq⟩
  exact ⟨q, fun ρ d hc hp hqw => hq ρ d hc hp hqw⟩

/-! ### 6. Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Concrete 3-vertex directed path `0 → 1 → 2` (Hamiltonian). -/
def pathDigraph3 : Digraph (Fin 3) where
  Adj u v := u.val + 1 = v.val

instance instDecidableAdjPathDigraph3 : DecidableRel pathDigraph3.Adj :=
  fun u v => inferInstanceAs (Decidable (u.val + 1 = v.val))

/-- Concrete 3-vertex non-Hamiltonian directed graph with sole arc `0 → 1` and isolated vertex
`2`. -/
def sinkDigraph3 : Digraph (Fin 3) where
  Adj u v := u.val = 0 ∧ v.val = 1

instance instDecidableAdjSinkDigraph3 : DecidableRel sinkDigraph3.Adj :=
  fun u v => inferInstanceAs (Decidable (u.val = 0 ∧ v.val = 1))

/-- Joint non-vacuity witness on non-degenerate 3-vertex directed graphs (`Fintype.card = 3`),
simultaneously inhabiting Definition 6 (`HasHamiltonianPath` and `alphaG` satisfiability on
`pathDigraph3`) and all standing hypotheses of Claim 7, Lemma 4, Lemma 8, Lemma 9, and
Corollary 10 (`¬ HasHamiltonianPath` on `sinkDigraph3`). -/
theorem nonvacuity_hamiltonian_and_non_hamiltonian :
    Fintype.card (Fin 3) = 3 ∧
    HasHamiltonianPath pathDigraph3 ∧
    (∃ σ : HamAtom (Fin 3) → Bool, propEval σ (alphaG pathDigraph3) = true) ∧
    ¬ HasHamiltonianPath sinkDigraph3 ∧
    (∀ σ : HamAtom (Fin 3) → Bool, propEval σ (alphaG sinkDigraph3) = false) ∧
    (∃ d : NMTree (Proposition (HamAtom (Fin 3))),
      d.conclusion = rhoG sinkDigraph3 ∧ d.IsProof ∧ d.IsNormal) ∧
    (∃ d : Derivation (IPL (HamAtom (Fin 3))) ∅ (Cslib.Logic.HasImp.imp (alphaG sinkDigraph3) ⊥),
      derivIsNormal d ∧ derivIsMinimal d) := by
  have hpath : HasHamiltonianPath pathDigraph3 := by
    refine ⟨Equiv.refl (Fin 3), fun i hi => ?_⟩
    rfl
  have hsink : ¬ HasHamiltonianPath sinkDigraph3 := by
    rintro ⟨f, hf⟩
    have h01 : sinkDigraph3.Adj (f ⟨0, by decide⟩) (f ⟨1, by decide⟩) :=
      hf ⟨0, by decide⟩ (by decide)
    have h12 : sinkDigraph3.Adj (f ⟨1, by decide⟩) (f ⟨2, by decide⟩) :=
      hf ⟨1, by decide⟩ (by decide)
    have hf1_eq1 : (f ⟨1, by decide⟩).val = 1 := h01.2
    have hf1_eq0 : (f ⟨1, by decide⟩).val = 0 := h12.1
    omega
  have hsat := (sat_alphaG_iff_hasHamiltonianPath pathDigraph3).mpr hpath
  have hunsat : ∀ σ : HamAtom (Fin 3) → Bool, propEval σ (alphaG sinkDigraph3) = false := by
    intro σ
    by_cases h : propEval σ (alphaG sinkDigraph3) = true
    · exact absurd ((sat_alphaG_iff_hasHamiltonianPath sinkDigraph3).mp ⟨σ, h⟩) hsink
    · exact Bool.eq_false_iff.mpr h
  rcases lemma4_hamiltonian_quasi_poly_proof sinkDigraph3 hsink with
    ⟨d4, hd4_c, hd4_p, hd4_n, _, _, _⟩
  let c10 := corollary10_partial sinkDigraph3 hsink
  exact ⟨rfl, hpath, hsat, hsink, hunsat, ⟨d4, hd4_c, hd4_p, hd4_n⟩,
    ⟨c10.1, c10.2.1, c10.2.2.1⟩⟩

/-- Concrete non-degenerate `NMTree` and `NMDag` proofs of the swap tautology
`(X₀ → (X₁ → X₂)) → (X₁ → (X₀ → X₂))` over 3 distinct propositional atoms `Fin 3`,
witnessing Definitions 1 and 2 (`NMTree.IsProof`, `NMTree.IsNormal`, `NMDag.IsProof`). -/
theorem nonvacuity_nmtree_and_nmdag_proof :
    ∃ (ρ : ImpFormula (Fin 3)) (d : NMTree (Fin 3)) (G : NMDag (Fin 3)),
      3 < ρ.weight ∧
      d.conclusion = ρ ∧ d.IsProof ∧ d.IsNormal ∧
      G.conclusion = ρ ∧ G.IsProof := by
  let x0 : ImpFormula (Fin 3) := .atom 0
  let x1 : ImpFormula (Fin 3) := .atom 1
  let x2 : ImpFormula (Fin 3) := .atom 2
  let f012 : ImpFormula (Fin 3) := .imp x0 (.imp x1 x2)
  let ρ : ImpFormula (Fin 3) := .imp f012 (.imp x1 (.imp x0 x2))
  let d : NMTree (Fin 3) :=
    .impI f012 (.impI x1 (.impI x0
      (.impE (.impE (.leaf f012) (.leaf x0)) (.leaf x1))))
  let G : NMDag (Fin 3) :=
    { numNodes := 8
      root := ⟨7, by decide⟩
      formula := fun
        | ⟨0, _⟩ => f012
        | ⟨1, _⟩ => x0
        | ⟨2, _⟩ => x1
        | ⟨3, _⟩ => .imp x1 x2
        | ⟨4, _⟩ => x2
        | ⟨5, _⟩ => .imp x0 x2
        | ⟨6, _⟩ => .imp x1 (.imp x0 x2)
        | ⟨7, _⟩ => ρ
      rule := fun
        | ⟨0, _⟩ => .leaf
        | ⟨1, _⟩ => .leaf
        | ⟨2, _⟩ => .leaf
        | ⟨3, _⟩ => .impE ⟨0, by decide⟩ ⟨1, by decide⟩ x0 (.imp x1 x2)
        | ⟨4, _⟩ => .impE ⟨3, by decide⟩ ⟨2, by decide⟩ x1 x2
        | ⟨5, _⟩ => .impI ⟨4, by decide⟩ x0 x2
        | ⟨6, _⟩ => .impI ⟨5, by decide⟩ x1 (.imp x0 x2)
        | ⟨7, _⟩ => .impI ⟨6, by decide⟩ f012 (.imp x1 (.imp x0 x2))
      valid := by
        intro u
        fin_cases u <;> simp [x0, x1, x2, f012, ρ]
      acyclic := ⟨fun u => u.val, fun u => by fin_cases u <;> decide⟩ }
  have hd_prf : d.IsProof := by
    refine ⟨?_, ?_⟩
    · simp [d, NMTree.locallyCorrect_impI, NMTree.locallyCorrect_impE, x0, x1, x2, f012]
    · simp [d, NMTree.threadsClosed_impI, NMTree.threadsClosed_impE]
  have hd_norm : d.IsNormal := by
    simp [d, NMTree.isNormal_impI, NMTree.isNormal_impE]
  have hG_prf : G.IsProof := by
    intro A hp
    let allowed : Fin G.numNodes → Prop := fun u =>
      match u.val with
      | 0 => A = f012
      | 1 => A = x0
      | 2 => A = x1
      | 3 => A = f012 ∨ A = x0
      | 4 => A = f012 ∨ A = x0 ∨ A = x1
      | 5 => A = f012 ∨ A = x1
      | 6 => A = f012
      | _ => False
    have hpath : ∀ {u : Fin G.numNodes}, G.UndischargedPath A u → allowed u := by
      intro u hpu
      induction hpu with
      | leaf u hleaf hform =>
        fin_cases u <;> simp only [G] at hleaf hform <;> cases hleaf
        · exact hform.symm
        · exact hform.symm
        · exact hform.symm
      | @impI u p C B hrule hne _ ih =>
        fin_cases u <;> simp only [G] at hrule <;> cases hrule
        · exact ih.elim Or.inl (fun h => h.elim (fun h2 => absurd h2.symm hne) Or.inr)
        · exact ih.elim id (fun h3 => absurd h3.symm hne)
        · exact absurd ih.symm hne
      | @impE_left u maj min C B hrule _ ih =>
        fin_cases u <;> simp only [G] at hrule <;> cases hrule
        · exact Or.inl ih
        · exact ih.elim Or.inl (fun h2 => Or.inr (Or.inl h2))
      | @impE_right u maj min C B hrule _ ih =>
        fin_cases u <;> simp only [G] at hrule <;> cases hrule
        · exact Or.inr ih
        · exact Or.inr (Or.inr ih)
    exact hpath hp
  exact ⟨ρ, d, G, by decide, rfl, hd_prf, hd_norm, rfl, hG_prf⟩

end Papers.arxiv_2011_09262
