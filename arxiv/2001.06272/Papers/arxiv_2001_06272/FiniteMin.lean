module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agnishom Chattopadhyay, Filip Mazowiecki,
   Anca Muscholl, Cristian Riveros, "Pumping lemmas for weighted automata", arXiv:2001.06272,
   https://arxiv.org/abs/2001.06272. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2001_06272.NatSemiring

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith

/-!
# Pumping Lemma for Finite-Min Recognisable Functions

This module formalizes Section 4 of `arXiv:2001.06272`
(*Pumping lemmas for weighted automata*):

* **Lemma 4.2** (`plus_only_pump_strict`, `lemma:plus_only`): simultaneous pumping over a
  subset `S` strictly increases `A.eval (r.pumpWord S i)` iff some single coordinate `k ∈ S`
  strictly increases `A.eval (r.pumpWord {k} i)`.
* **Theorem 4.1** (`pumping_finiteMin`, `theorem:some_min`): pumping lemma for finite-min
  recognisable functions (including all finitely-ambiguous functions over `ℕ_{min,+}` via
  `finitelyAmbiguous_minPlus_isFiniteMin`).
-/

public section

namespace Papers.arxiv_2001_06272

section FiniteMinPumping

variable {α : Type*}

private theorem finMin_enat_sum_ne_top {ι : Type*} {s : Finset ι} {f : ι → ENat}
    (h : ∀ i ∈ s, f i ≠ ⊤) : ∑ i ∈ s, f i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    intro htop
    rcases ENat.add_eq_top.mp htop with h1 | h2
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi)) h2

private theorem finMin_enat_mul_ne_top {a b : ENat} (ha : a ≠ ⊤) (hb : b ≠ ⊤) : a * b ≠ ⊤ := by
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp ha
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hb
  rw [← ENat.natCast_mul]
  exact ENat.natCast_ne_top _

private theorem finMin_mat_mul_fin {Q : Type*} [Fintype Q] {A B : Matrix Q Q ENat}
    (hA : ∀ p q, A p q ≠ ⊤) (hB : ∀ p q, B p q ≠ ⊤) :
    ∀ p q, (A * B) p q ≠ ⊤ := by
  intro p q
  rw [Matrix.mul_apply]
  exact finMin_enat_sum_ne_top fun r _ ↦ finMin_enat_mul_ne_top (hA p r) (hB r q)

private theorem finMin_mat_pow_fin {Q : Type*} [Fintype Q] [DecidableEq Q]
    {D : Matrix Q Q ENat} (hD : ∀ p q, D p q ≠ ⊤) (i : ℕ) :
    ∀ p q, (D ^ i) p q ≠ ⊤ := by
  induction i with
  | zero =>
    intro p q
    simp only [pow_zero, Matrix.one_apply]
    split_ifs
    · exact ENat.one_ne_top
    · exact ENat.zero_ne_top
  | succ i ih =>
    rw [pow_succ]
    exact finMin_mat_mul_fin ih hD

/-- Left prefix matrix of `pumpWordMulti exp` strictly before index `k : Fin n`. -/
private def leftMatrix {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) {n : ℕ} (r : PumpingRep α n)
    (exp : Fin n → ℕ) (k : Fin n) : Matrix Q Q ENat :=
  A.wordMatrix (r.u 0) *
    (((List.finRange n).take k.1).map
      fun j ↦ A.wordMatrix (r.v j) ^ exp j * A.wordMatrix (r.u j.succ)).prod

/-- Right suffix matrix of `pumpWordMulti exp` strictly after index `k : Fin n`. -/
private def rightMatrix {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) {n : ℕ} (r : PumpingRep α n)
    (exp : Fin n → ℕ) (k : Fin n) : Matrix Q Q ENat :=
  A.wordMatrix (r.u k.succ) *
    (((List.finRange n).drop (k.1 + 1)).map
      fun j ↦ A.wordMatrix (r.v j) ^ exp j * A.wordMatrix (r.u j.succ)).prod

private theorem wordMatrix_pumpWordMulti_split {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) {n : ℕ} (r : PumpingRep α n)
    (exp : Fin n → ℕ) (k : Fin n) :
    A.wordMatrix (r.pumpWordMulti exp) =
      leftMatrix A r exp k * A.wordMatrix (r.v k) ^ exp k * rightMatrix A r exp k := by
  rw [PumpingRep.wordMatrix_pumpWordMulti]
  simp only [leftMatrix, rightMatrix]
  have hfin_split : List.finRange n =
      (List.finRange n).take k.1 ++ [k] ++ (List.finRange n).drop (k.1 + 1) := by
    have hlt : k.1 < (List.finRange n).length := by simp
    have hget : (List.finRange n)[k.1]'hlt = k := by simp
    have h1 := List.take_append_drop k.1 (List.finRange n)
    have h2 : (List.finRange n).drop k.1 = k :: (List.finRange n).drop (k.1 + 1) := by
      have h3 := (List.cons_getElem_drop_succ (l := List.finRange n) (n := k.1) (h := hlt)).symm
      rwa [hget] at h3
    rw [h2] at h1
    simpa [List.append_assoc] using h1.symm
  conv_lhs => rw [hfin_split]
  simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton, mul_assoc]

private theorem leftMatrix_update_same {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) {n : ℕ} (r : PumpingRep α n)
    (exp : Fin n → ℕ) (k : Fin n) (val : ℕ) :
    leftMatrix A r (Function.update exp k val) k = leftMatrix A r exp k := by
  unfold leftMatrix
  congr 2
  refine List.map_congr_left fun j hj ↦ ?_
  have hne : j ≠ k := by
    have hjlt : j.1 < k.1 := by
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
      rw [List.length_take, List.length_finRange] at hidx
      rw [List.getElem_take, List.getElem_finRange] at hget
      have h1 : j.1 = idx := by simpa using congrArg Fin.val hget.symm
      omega
    exact fun h ↦ by subst h; exact lt_irrefl _ hjlt
  simp [Function.update_of_ne hne]

private theorem rightMatrix_update_same {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) {n : ℕ} (r : PumpingRep α n)
    (exp : Fin n → ℕ) (k : Fin n) (val : ℕ) :
    rightMatrix A r (Function.update exp k val) k = rightMatrix A r exp k := by
  unfold rightMatrix
  congr 2
  refine List.map_congr_left fun j hj ↦ ?_
  have hne : j ≠ k := by
    have hjgt : k.1 < j.1 := by
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hj
      rw [List.getElem_drop, List.getElem_finRange] at hget
      have h1 : j.1 = k.1 + 1 + idx := by simpa using congrArg Fin.val hget.symm
      omega
    exact fun h ↦ by subst h; exact lt_irrefl _ hjgt
  simp [Function.update_of_ne hne]

private theorem equivBoolInfMat_leftMatrix {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) {n : ℕ} (r : PumpingRep α n)
    (hIdem : ∀ j : Fin n, IsIdempotentNatInf (A.wordMatrix (r.v j)))
    {exp : Fin n → ℕ} (hexp : ∀ j, 1 ≤ exp j) (k : Fin n) :
    EquivBoolInfMat (leftMatrix A r exp k) (leftMatrix A r (fun _ ↦ 1) k) := by
  rw [equivBoolInfMat_mapMatrix_iff]
  simp only [leftMatrix, map_mul, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_def, map_mul, map_pow, pow_one]
  rw [IsIdempotentElem.pow_eq ((isIdempotentNatInf_iff _).mp (hIdem j)) (hexp j)]

private theorem equivBoolInfMat_rightMatrix {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) {n : ℕ} (r : PumpingRep α n)
    (hIdem : ∀ j : Fin n, IsIdempotentNatInf (A.wordMatrix (r.v j)))
    {exp : Fin n → ℕ} (hexp : ∀ j, 1 ≤ exp j) (k : Fin n) :
    EquivBoolInfMat (rightMatrix A r exp k) (rightMatrix A r (fun _ ↦ 1) k) := by
  rw [equivBoolInfMat_mapMatrix_iff]
  simp only [rightMatrix, map_mul, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_def, map_mul, map_pow, pow_one]
  rw [IsIdempotentElem.pow_eq ((isIdempotentNatInf_iff _).mp (hIdem j)) (hexp j)]

private theorem equivBoolInfMat_pumpWordMulti {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) {n : ℕ} (r : PumpingRep α n)
    (hIdem : ∀ j : Fin n, IsIdempotentNatInf (A.wordMatrix (r.v j)))
    {exp : Fin n → ℕ} (hexp : ∀ j, 1 ≤ exp j) :
    EquivBoolInfMat (A.wordMatrix (r.pumpWordMulti exp)) (A.wordMatrix r.word) := by
  rw [equivBoolInfMat_mapMatrix_iff, PumpingRep.wordMatrix_pumpWordMulti,
    PumpingRep.wordMatrix_word]
  simp only [map_mul, map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun j _ ↦ ?_
  simp only [Function.comp_def, map_mul, map_pow]
  rw [IsIdempotentElem.pow_eq ((isIdempotentNatInf_iff _).mp (hIdem j)) (hexp j)]

private theorem wordMatrix_fin_of_trans_fin {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) (hT : ∀ a p q, A.trans a p q ≠ ⊤) (w : List α) :
    ∀ p q, A.wordMatrix w p q ≠ ⊤ := by
  induction w with
  | nil =>
    intro p q
    simp only [WeightedAutomaton.wordMatrix_nil, Matrix.one_apply]
    split_ifs
    · exact ENat.one_ne_top
    · exact ENat.zero_ne_top
  | cons a w ih =>
    rw [WeightedAutomaton.wordMatrix_cons]
    exact finMin_mat_mul_fin (hT a) ih

private theorem leftMatrix_fin {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat) (hT : ∀ a p q, A.trans a p q ≠ ⊤) {n : ℕ}
    (r : PumpingRep α n) (exp : Fin n → ℕ) (k : Fin n) :
    ∀ p q, leftMatrix A r exp k p q ≠ ⊤ := by
  unfold leftMatrix
  refine finMin_mat_mul_fin (wordMatrix_fin_of_trans_fin A hT (r.u 0)) ?_
  have hprod : ∀ L : List (Fin n), ∀ p q,
      (L.map fun j ↦ A.wordMatrix (r.v j) ^ exp j * A.wordMatrix (r.u j.succ)).prod p q ≠ ⊤ := by
    intro L
    induction L with
    | nil =>
      intro p q
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
      split_ifs
      · exact ENat.one_ne_top
      · exact ENat.zero_ne_top
    | cons j js ih =>
      simp only [List.map_cons, List.prod_cons]
      exact finMin_mat_mul_fin
        (finMin_mat_mul_fin (finMin_mat_pow_fin (wordMatrix_fin_of_trans_fin A hT (r.v j)) (exp j))
          (wordMatrix_fin_of_trans_fin A hT (r.u j.succ)))
        ih
  exact hprod _

/-- Single-coordinate step equivalence under `𝔹_∞`-idempotency. -/
private theorem single_coord_step_dichotomy {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat)
    (hI : ∀ q, A.init q ≠ ⊤) (hT : ∀ a p q, A.trans a p q ≠ ⊤)
    {n : ℕ} (r : PumpingRep α n)
    (hIdem : ∀ j : Fin n, IsIdempotentNatInf (A.wordMatrix (r.v j)))
    (k : Fin n) :
    let x₁ := Matrix.vecMul A.init (leftMatrix A r (fun _ ↦ 1) k)
    let D := A.wordMatrix (r.v k)
    let y₁ := (rightMatrix A r (fun _ ↦ 1) k).mulVec A.final
    (∀ i ≥ Fintype.card Q, A.eval (r.pumpWord {k} i) = dotProduct x₁ ((D ^ i).mulVec y₁)) ∧
    ((∀ i ≥ Fintype.card Q, A.eval (r.pumpWord {k} i) = A.eval (r.pumpWord {k} (i + 1))) →
      ∀ (exp : Fin n → ℕ), (∀ j, 1 ≤ exp j) → Fintype.card Q ≤ exp k →
        A.eval (r.pumpWordMulti exp) =
          A.eval (r.pumpWordMulti (Function.update exp k (exp k + 1)))) ∧
    ((∀ i ≥ Fintype.card Q, A.eval (r.pumpWord {k} i) < A.eval (r.pumpWord {k} (i + 1))) →
      ∀ (exp : Fin n → ℕ), (∀ j, 1 ≤ exp j) → Fintype.card Q ≤ exp k →
        A.eval (r.pumpWordMulti exp) <
          A.eval (r.pumpWordMulti (Function.update exp k (exp k + 1)))) := by
  intro x₁ D y₁
  have hx_fin : ∀ (exp : Fin n → ℕ) (q : Q),
      Matrix.vecMul A.init (leftMatrix A r exp k) q ≠ ⊤ := fun exp q ↦
    finMin_enat_sum_ne_top fun p _ ↦ finMin_enat_mul_ne_top (hI p) (leftMatrix_fin A hT r exp k p q)
  have heval_split : ∀ (exp : Fin n → ℕ),
      A.eval (r.pumpWordMulti exp) =
        dotProduct (Matrix.vecMul A.init (leftMatrix A r exp k))
          ((D ^ exp k).mulVec ((rightMatrix A r exp k).mulVec A.final)) := by
    intro exp
    rw [WeightedAutomaton.eval_eq_dotProduct, wordMatrix_pumpWordMulti_split A r exp k]
    simp only [D]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
  have heval_single : ∀ i : ℕ, A.eval (r.pumpWord {k} i) = dotProduct x₁ ((D ^ i).mulVec y₁) := by
    intro i
    rw [PumpingRep.pumpWord_eq_pumpWordMulti]
    have hupd : (fun j : Fin n ↦ if j ∈ ({k} : Finset (Fin n)) then i else 1) =
        Function.update (fun _ : Fin n ↦ 1) k i := by
      funext j
      by_cases h : j = k <;> simp [h]
    rw [hupd, heval_split, leftMatrix_update_same, rightMatrix_update_same, Function.update_self]
  have hequiv_x : ∀ (exp : Fin n → ℕ), (∀ j, 1 ≤ exp j) →
      EquivBoolInfVec (Matrix.vecMul A.init (leftMatrix A r exp k)) x₁ := by
    intro exp hexp
    rw [equivBoolInfVec_iff]
    intro q
    have hmat := equivBoolInfMat_leftMatrix A r hIdem hexp k
    rw [equivBoolInfMat_iff] at hmat
    simp only [x₁, Matrix.vecMul, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hmat p q]
  have hequiv_y : ∀ (exp : Fin n → ℕ), (∀ j, 1 ≤ exp j) →
      EquivBoolInfVec ((rightMatrix A r exp k).mulVec A.final) y₁ := by
    intro exp hexp
    rw [equivBoolInfVec_iff]
    intro p
    have hmat := equivBoolInfMat_rightMatrix A r hIdem hexp k
    rw [equivBoolInfMat_iff] at hmat
    simp only [y₁, Matrix.mulVec, dotProduct, map_sum, map_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [hmat p q]
  have hD_fin : ∀ p q, D p q ≠ ⊤ := wordMatrix_fin_of_trans_fin A hT (r.v k)
  refine ⟨fun i _ ↦ heval_single i, ?_, ?_⟩
  · intro heq_k exp hexp hk
    rw [heval_split exp, heval_split (Function.update exp k (exp k + 1)),
      leftMatrix_update_same, rightMatrix_update_same, Function.update_self]
    have hdich := nat_idempotent_dichotomy hD_fin (hIdem k) (hx_fin exp)
      ((rightMatrix A r exp k).mulVec A.final)
    rcases hdich with hconst | hstrict
    · exact hconst (exp k) hk
    · exfalso
      have hstrict1 := (nat_idempotent_dichotomy_invariance hD_fin (hIdem k)
        (hx_fin exp) (hx_fin _) (hequiv_x exp hexp) (hequiv_y exp hexp)).mp hstrict
      have h1 := hstrict1 (Fintype.card Q) le_rfl
      rw [← heval_single, ← heval_single] at h1
      exact absurd (heq_k (Fintype.card Q) le_rfl) (ne_of_lt h1)
  · intro hlt_k exp hexp hk
    rw [heval_split exp, heval_split (Function.update exp k (exp k + 1)),
      leftMatrix_update_same, rightMatrix_update_same, Function.update_self]
    have hstrict1 : ∀ i ≥ Fintype.card Q,
        dotProduct x₁ ((D ^ i).mulVec y₁) < dotProduct x₁ ((D ^ (i + 1)).mulVec y₁) := by
      intro i hi
      rw [← heval_single i, ← heval_single (i + 1)]
      exact hlt_k i hi
    have hstrict := (nat_idempotent_dichotomy_invariance hD_fin (hIdem k)
      (hx_fin exp) (hx_fin _) (hequiv_x exp hexp) (hequiv_y exp hexp)).mpr hstrict1
    exact hstrict (exp k) hk

/-- **Lemma 4.2 (`lemma:plus_only`)**: For a finite-init/finite-trans WA `A` over `ℕ_{+,×}` and
an `n`-pumping representation `r` whose factors `r.v k` are all `𝔹_∞`-idempotent for `A`, pumping
a subset `S` strictly increases `A.eval (r.pumpWord S i)` for every `i ≥ N` (with `N ≥ |Q|`)
if and only if some `k ∈ S` strictly increases `A.eval (r.pumpWord {k} i)` for every `i ≥ N`.
Moreover, in the complementary case, `A.eval (r.pumpWord S i) = A.eval (r.pumpWord S (i + 1))`
for every `i ≥ N`. -/
theorem plus_only_pump_strict {Q : Type*} [Fintype Q] [DecidableEq Q]
    (A : WeightedAutomaton Q α ENat)
    (hI : ∀ q, A.init q ≠ ⊤) (hT : ∀ a p q, A.trans a p q ≠ ⊤)
    {n : ℕ} (r : PumpingRep α n)
    (hIdem : ∀ k : Fin n, IsIdempotentNatInf (A.wordMatrix (r.v k)))
    {N : ℕ} (hNQ : Fintype.card Q ≤ N) (hNpos : 1 ≤ N)
    (S : Finset (Fin n)) :
    ((∀ i ≥ N, A.eval (r.pumpWord S i) < A.eval (r.pumpWord S (i + 1))) ↔
      ∃ k ∈ S, ∀ i ≥ N, A.eval (r.pumpWord {k} i) < A.eval (r.pumpWord {k} (i + 1))) ∧
    ((∀ i ≥ N, A.eval (r.pumpWord S i) = A.eval (r.pumpWord S (i + 1))) ∨
     (∀ i ≥ N, A.eval (r.pumpWord S i) < A.eval (r.pumpWord S (i + 1)))) := by
  classical
  have hsingle_dich : ∀ k : Fin n,
      (∀ i ≥ Fintype.card Q, A.eval (r.pumpWord {k} i) = A.eval (r.pumpWord {k} (i + 1))) ∨
      (∀ i ≥ Fintype.card Q, A.eval (r.pumpWord {k} i) < A.eval (r.pumpWord {k} (i + 1))) := by
    intro k
    have hsc := (single_coord_step_dichotomy A hI hT r hIdem k).1
    have hx_fin : ∀ q : Q, Matrix.vecMul A.init (leftMatrix A r (fun _ ↦ 1) k) q ≠ ⊤ := fun q ↦
      finMin_enat_sum_ne_top fun p _ ↦ finMin_enat_mul_ne_top (hI p) (leftMatrix_fin A hT r _ k p q)
    rcases nat_idempotent_dichotomy (wordMatrix_fin_of_trans_fin A hT (r.v k)) (hIdem k) hx_fin
        ((rightMatrix A r (fun _ ↦ 1) k).mulVec A.final) with heq | hlt
    · exact Or.inl fun i hi ↦ by rw [hsc i hi, hsc (i + 1) (by omega)]; exact heq i hi
    · exact Or.inr fun i hi ↦ by rw [hsc i hi, hsc (i + 1) (by omega)]; exact hlt i hi
  have htelescope : ∀ (i : ℕ), N ≤ i → ∀ (T : Finset (Fin n)), T ⊆ S →
      let exp0 : Fin n → ℕ := fun j ↦ if j ∈ S then i else 1
      let expT : Fin n → ℕ := fun j ↦ if j ∈ T then i + 1 else if j ∈ S then i else 1
      ((∀ k ∈ T, ∀ j ≥ Fintype.card Q,
          A.eval (r.pumpWord {k} j) = A.eval (r.pumpWord {k} (j + 1))) →
        A.eval (r.pumpWordMulti exp0) = A.eval (r.pumpWordMulti expT)) ∧
      ((∃ k ∈ T, ∀ j ≥ Fintype.card Q,
          A.eval (r.pumpWord {k} j) < A.eval (r.pumpWord {k} (j + 1))) →
        A.eval (r.pumpWordMulti exp0) < A.eval (r.pumpWordMulti expT)) := by
    intro i hi T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, ↓reduceIte, false_and, exists_false, IsEmpty.forall_iff,
        implies_true, and_self]
    | insert k T hkT ih =>
      intro hsub
      have hTsub : T ⊆ S := Finset.Subset.trans (Finset.subset_insert k T) hsub
      have hkS : k ∈ S := hsub (Finset.mem_insert_self k T)
      obtain ⟨ih_eq, ih_lt⟩ := ih hTsub
      let exp0 : Fin n → ℕ := fun j ↦ if j ∈ S then i else 1
      let expT : Fin n → ℕ := fun j ↦ if j ∈ T then i + 1 else if j ∈ S then i else 1
      let expIns : Fin n → ℕ := fun j ↦
        if j ∈ insert k T then i + 1 else if j ∈ S then i else 1
      have hupd : expIns = Function.update expT k (expT k + 1) := by
        funext j
        by_cases hjk : j = k
        · subst hjk
          simp [expIns, expT, hkT, hkS]
        · simp [expIns, expT, hjk]
      have hexpT_pos : ∀ j, 1 ≤ expT j := fun j ↦ by
        simp only [expT]
        split_ifs <;> omega
      have hexpT_k : Fintype.card Q ≤ expT k := by
        simp only [expT, hkT, hkS, ↓reduceIte]; omega
      have hsc := single_coord_step_dichotomy A hI hT r hIdem k
      have hT_le : A.eval (r.pumpWordMulti exp0) ≤ A.eval (r.pumpWordMulti expT) := by
        by_cases hex : ∃ m ∈ T, ∀ j ≥ Fintype.card Q,
            A.eval (r.pumpWord {m} j) < A.eval (r.pumpWord {m} (j + 1))
        · exact le_of_lt (ih_lt hex)
        · have hall : ∀ m ∈ T, ∀ j ≥ Fintype.card Q,
              A.eval (r.pumpWord {m} j) = A.eval (r.pumpWord {m} (j + 1)) := by
            intro m hm
            rcases hsingle_dich m with he | hl
            · exact he
            · exact absurd ⟨m, hm, hl⟩ hex
          exact le_of_eq (ih_eq hall)
      constructor
      · intro hall
        have hk_eq := hsc.2.1 (hall k (Finset.mem_insert_self k T)) expT hexpT_pos hexpT_k
        have hT_eq := ih_eq fun m hm ↦ hall m (Finset.mem_insert_of_mem hm)
        change A.eval (r.pumpWordMulti exp0) = A.eval (r.pumpWordMulti expIns)
        rw [hupd, hT_eq, hk_eq]
      · rintro ⟨m, hm, hmlt⟩
        change A.eval (r.pumpWordMulti exp0) < A.eval (r.pumpWordMulti expIns)
        rw [hupd]
        rcases Finset.mem_insert.mp hm with rfl | hmT
        · exact lt_of_le_of_lt hT_le (hsc.2.2 hmlt expT hexpT_pos hexpT_k)
        · have h1 := ih_lt ⟨m, hmT, hmlt⟩
          rcases hsingle_dich k with hke | hkl
          · rw [← hsc.2.1 hke expT hexpT_pos hexpT_k]; exact h1
          · exact lt_trans h1 (hsc.2.2 hkl expT hexpT_pos hexpT_k)
  have hS_step : ∀ i ≥ N,
      ((∀ k ∈ S, ∀ j ≥ Fintype.card Q,
          A.eval (r.pumpWord {k} j) = A.eval (r.pumpWord {k} (j + 1))) →
        A.eval (r.pumpWord S i) = A.eval (r.pumpWord S (i + 1))) ∧
      ((∃ k ∈ S, ∀ j ≥ Fintype.card Q,
          A.eval (r.pumpWord {k} j) < A.eval (r.pumpWord {k} (j + 1))) →
        A.eval (r.pumpWord S i) < A.eval (r.pumpWord S (i + 1))) := by
    intro i hi
    have h := htelescope i hi S Finset.Subset.rfl
    have he0 : r.pumpWord S i = r.pumpWordMulti (fun j ↦ if j ∈ S then i else 1) :=
      r.pumpWord_eq_pumpWordMulti S i
    have he1 : r.pumpWord S (i + 1) =
        r.pumpWordMulti (fun j ↦ if j ∈ S then i + 1 else if j ∈ S then i else 1) := by
      rw [r.pumpWord_eq_pumpWordMulti]
      congr 1; funext j; by_cases hj : j ∈ S <;> simp [hj]
    rw [he0, he1]
    exact h
  by_cases hex : ∃ k ∈ S, ∀ j ≥ Fintype.card Q,
      A.eval (r.pumpWord {k} j) < A.eval (r.pumpWord {k} (j + 1))
  · have hstrict : ∀ i ≥ N, A.eval (r.pumpWord S i) < A.eval (r.pumpWord S (i + 1)) :=
      fun i hi ↦ (hS_step i hi).2 hex
    refine ⟨⟨fun _ ↦ ?_, fun _ ↦ hstrict⟩, Or.inr hstrict⟩
    obtain ⟨k, hkS, hklt⟩ := hex
    exact ⟨k, hkS, fun i hi ↦ hklt i (le_trans hNQ hi)⟩
  · have hall : ∀ k ∈ S, ∀ j ≥ Fintype.card Q,
        A.eval (r.pumpWord {k} j) = A.eval (r.pumpWord {k} (j + 1)) := by
      intro k hkS
      rcases hsingle_dich k with hke | hkl
      · exact hke
      · exact absurd ⟨k, hkS, hkl⟩ hex
    have hconst : ∀ i ≥ N, A.eval (r.pumpWord S i) = A.eval (r.pumpWord S (i + 1)) :=
      fun i hi ↦ (hS_step i hi).1 hall
    refine ⟨⟨fun hlt ↦ absurd (hconst N le_rfl) (ne_of_lt (hlt N le_rfl)), ?_⟩, Or.inl hconst⟩
    rintro ⟨k, hkS, hklt⟩
    exact absurd (hall k hkS N hNQ) (ne_of_lt (hklt N le_rfl))

private theorem enat_strictMono_ge {g : ℕ → ENat} {N : ℕ}
    (h : ∀ i ≥ N, g i < g (i + 1)) : ∀ d : ℕ, (d : ENat) ≤ g (N + d) := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have hlt : g (N + d) < g (N + d + 1) := h (N + d) (by omega)
    have hle : (d : ENat) < g (N + d + 1) := lt_of_le_of_lt ih hlt
    cases hval : g (N + d + 1) using ENat.recTopCoe with
    | top => simp
    | coe c =>
      rw [hval] at hle
      have hdc : d < c := by exact_mod_cast hle
      exact_mod_cast Nat.succ_le_of_lt hdc

/-- **Theorem 4.1 (`theorem:some_min`)**: Pumping lemma for finite-min recognisable functions.
There exists `N > 0` such that every `n`-pumping representation `r` whose pumping factors all have
length `≥ N` admits a refinement `ref` such that for any `k ≥ N` non-empty pairwise distinct
subsets `S₁, …, S_k ⊆ Fin n`, either some `f(w(S_j, i))` is eventually strictly increasing, or
some union `S_{j₁} ∪ S_{j₂}` (`j₁ ≠ j₂`) makes `f(w(S_{j₁} ∪ S_{j₂}, i))` eventually constant. -/
theorem pumping_finiteMin {f : List α → ENat} (hf : IsFiniteMinRecognisable f) :
    ∃ N : ℕ, 0 < N ∧ ∀ {n : ℕ} (r : PumpingRep α n),
      (∀ i : Fin n, N ≤ (r.v i).length) →
      ∃ ref : PumpingRefinement r,
        ∀ {k : ℕ} (S : Fin k → Finset (Fin n)),
          N ≤ k → (∀ j, (S j).Nonempty) → Function.Injective S →
          (∃ j : Fin k, ∃ i₀ : ℕ, ∀ i ≥ i₀,
              f (ref.pumpWord (S j) i) < f (ref.pumpWord (S j) (i + 1))) ∨
          (∃ j₁ j₂ : Fin k, j₁ ≠ j₂ ∧ ∃ i₀ : ℕ, ∀ i ≥ i₀,
              f (ref.pumpWord (S j₁ ∪ S j₂) i) = f (ref.pumpWord (S j₁ ∪ S j₂) (i + 1))) := by
  classical
  obtain ⟨m, hmpos, fs, hfs_rec, hf_eq⟩ := (isFiniteMinRecognisable_iff f).mp hf
  have hnorm : ∀ j : Fin m, ∃ (q : ℕ) (B : WeightedAutomaton (Fin q) α ENat),
      (∀ s, B.init s ≠ ⊤) ∧ (∀ a s t, B.trans a s t ≠ ⊤) ∧ ∀ w, fs j w = B.eval w := by
    intro j
    obtain ⟨q₀, A₀, hA₀⟩ := (isRecognisableNatInf_iff (fs j)).mp (hfs_rec j)
    obtain ⟨q, B, hI, hT, hB⟩ := exists_finite_init_trans_natInf A₀
    exact ⟨q, B, hI, hT, fun w ↦ (hA₀ w).trans (hB w).symm⟩
  choose q B hBI hBT hBeval using hnorm
  let Q := Σ j : Fin m, Fin (q j)
  let U : α → Matrix Q Q ENat := fun a s t ↦
    if h : s.1 = t.1 then (B s.1).trans a s.2 (h ▸ t.2) else 0
  let Bj : Fin m → WeightedAutomaton Q α ENat := fun j ↦
    { trans := U
      init := fun s ↦ if h : s.1 = j then (B j).init (h ▸ s.2) else 0
      final := fun s ↦ if h : s.1 = j then (B j).final (h ▸ s.2) else 0 }
  have hU_word : ∀ (w : List α) (j : Fin m) (s t : Fin (q j)),
      (Bj j).wordMatrix w ⟨j, s⟩ ⟨j, t⟩ = (B j).wordMatrix w s t := by
    intro w j
    induction w with
    | nil =>
      intro s t
      simp only [WeightedAutomaton.wordMatrix_nil, Matrix.one_apply, Sigma.mk.inj_iff, heq_eq_eq,
        true_and]
    | cons a w ih =>
      intro s t
      rw [WeightedAutomaton.wordMatrix_cons, WeightedAutomaton.wordMatrix_cons,
        Matrix.mul_apply, Matrix.mul_apply]
      have hzero : ∀ r : Q, r.1 ≠ j →
          (Bj j).trans a ⟨j, s⟩ r * (Bj j).wordMatrix w r ⟨j, t⟩ = 0 := by
        intro r hr
        have hne : j ≠ r.1 := hr.symm
        simp [Bj, U, hne]
      rw [← Finset.sum_filter_of_ne (p := fun r : Q ↦ r.1 = j) (fun r _ hr ↦ by
        by_contra h; exact hr (hzero r h))]
      refine Finset.sum_bij (fun r hr ↦ (Finset.mem_filter.mp hr).2 ▸ r.2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro r₁ hr₁ r₂ hr₂ h
        have h1 := (Finset.mem_filter.mp hr₁).2
        have h2 := (Finset.mem_filter.mp hr₂).2
        rcases r₁ with ⟨j₁, s₁⟩
        rcases r₂ with ⟨j₂, s₂⟩
        dsimp only at h1 h2 h
        subst h1; subst h2
        exact Sigma.ext rfl (heq_of_eq h)
      · intro r _
        refine ⟨⟨j, r⟩, by simp, rfl⟩
      · intro r hr
        have h1 := (Finset.mem_filter.mp hr).2
        rcases r with ⟨j', s'⟩
        dsimp only at h1 ⊢
        subst h1
        simp only [Bj, U, ↓reduceDIte]
        rw [ih s' t]
  have hU_off : ∀ (w : List α) (j : Fin m) (s t : Q),
      s.1 ≠ t.1 → (Bj j).wordMatrix w s t = 0 := by
    intro w j
    induction w with
    | nil =>
      intro s t hne
      simp only [WeightedAutomaton.wordMatrix_nil, Matrix.one_apply]
      split_ifs with heq
      · exact absurd (congrArg Sigma.fst heq) hne
      · rfl
    | cons a w ih =>
      intro s t hne
      rw [WeightedAutomaton.wordMatrix_cons, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hsr : s.1 = r.1
      · rw [ih r t (hsr ▸ hne), mul_zero]
      · simp [Bj, U, hsr]
  have hBj_eval : ∀ (j : Fin m) (w : List α), (Bj j).eval w = fs j w := by
    intro j w
    rw [hBeval j w, WeightedAutomaton.eval_eq_dotProduct, WeightedAutomaton.eval_eq_dotProduct]
    simp only [dotProduct, Matrix.mulVec]
    have hleft_zero : ∀ s : Q, s.1 ≠ j →
        (Bj j).init s * ∑ t : Q, (Bj j).wordMatrix w s t * (Bj j).final t = 0 := by
      intro s hs
      simp [Bj, hs]
    rw [← Finset.sum_filter_of_ne (p := fun s : Q ↦ s.1 = j) (fun s _ hs ↦ by
      by_contra h; exact hs (hleft_zero s h))]
    refine Finset.sum_bij (fun s hs ↦ (Finset.mem_filter.mp hs).2 ▸ s.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro s₁ h₁ s₂ h₂ h
      have hs1 := (Finset.mem_filter.mp h₁).2
      have hs2 := (Finset.mem_filter.mp h₂).2
      rcases s₁ with ⟨j₁, p₁⟩; rcases s₂ with ⟨j₂, p₂⟩
      dsimp only at hs1 hs2 h; subst hs1; subst hs2
      exact Sigma.ext rfl (heq_of_eq h)
    · intro p _; exact ⟨⟨j, p⟩, by simp, rfl⟩
    · intro s hs
      have hs1 := (Finset.mem_filter.mp hs).2
      rcases s with ⟨j', p⟩
      dsimp only at hs1 ⊢; subst hs1
      simp only [Bj, ↓reduceDIte]
      congr 1
      have hright_zero : ∀ t : Q, t.1 ≠ j' →
          (Bj j').wordMatrix w ⟨j', p⟩ t * (Bj j').final t = 0 := by
        intro t ht
        rw [hU_off w j' ⟨j', p⟩ t ht.symm, zero_mul]
      rw [← Finset.sum_filter_of_ne (p := fun t : Q ↦ t.1 = j') (fun t _ ht ↦ by
        by_contra h; exact ht (hright_zero t h))]
      refine Finset.sum_bij (fun t ht ↦ (Finset.mem_filter.mp ht).2 ▸ t.2)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro t₁ h₁ t₂ h₂ h
        have ht1 := (Finset.mem_filter.mp h₁).2
        have ht2 := (Finset.mem_filter.mp h₂).2
        rcases t₁ with ⟨j₁, p₁⟩; rcases t₂ with ⟨j₂, p₂⟩
        dsimp only at ht1 ht2 h; subst ht1; subst ht2
        exact Sigma.ext rfl (heq_of_eq h)
      · intro p' _; exact ⟨⟨j', p'⟩, by simp, rfl⟩
      · intro t ht
        have ht1 := (Finset.mem_filter.mp ht).2
        rcases t with ⟨j₂, p₂⟩
        dsimp only at ht1 ⊢; subst ht1
        simp only [↓reduceDIte]
        rw [hU_word w j₂ p p₂]
  have hBjI : ∀ j s, (Bj j).init s ≠ ⊤ := fun j s ↦ by
    simp only [Bj]
    split_ifs with h
    · exact hBI j _
    · exact ENat.zero_ne_top
  have hBjT : ∀ j a s t, (Bj j).trans a s t ≠ ⊤ := fun j a s t ↦ by
    simp only [Bj, U]
    split_ifs with h
    · exact hBT s.1 a s.2 _
    · exact ENat.zero_ne_top
  obtain ⟨K, hKpos, hRamsey⟩ := exists_idempotent_word_factor
    (M := Matrix Q Q BoolInf) (fun a ↦ natInfToBoolInf.mapMatrix (U a))
  let N := max K (max (Fintype.card Q) (max (m + 1) 2))
  have hN_ge_K : K ≤ N := le_max_left _ _
  have hN_ge_Q : Fintype.card Q ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_ge_m : m + 1 ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hN_ge_2 : 2 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨N, by omega, fun {n} r hr ↦ ?_⟩
  have hfac : ∀ i : Fin n, ∃ x y z : List α,
      x ++ y ++ z = r.v i ∧ y ≠ [] ∧
        IsIdempotentElem ((y.map fun a ↦ natInfToBoolInf.mapMatrix (U a)).prod) := by
    intro i
    obtain ⟨x, y, z, hxyz, hyne, _, hidem⟩ := hRamsey (r.v i) (le_trans hN_ge_K (hr i))
    exact ⟨x, y, z, hxyz, hyne, hidem⟩
  choose x y z hxyz hyne hidem using hfac
  let ref : PumpingRefinement r := ⟨x, y, z, hyne, hxyz⟩
  refine ⟨ref, fun {k} S hk hSne _ ↦ ?_⟩
  have hBj_idem : ∀ (j : Fin m) (i : Fin n),
      IsIdempotentNatInf ((Bj j).wordMatrix (ref.toPumpingRep.v i)) := by
    intro j i
    rw [isIdempotentNatInf_iff, mapMatrix_wordMatrix, PumpingRefinement.toPumpingRep_v]
    exact hidem i
  have htop_inv : ∀ (j : Fin m) (T : Finset (Fin n)) (i : ℕ), 1 ≤ i →
      (fs j (ref.pumpWord T i) = ⊤ ↔ fs j r.word = ⊤) := by
    intro j T i hi
    rw [← hBj_eval j, ← hBj_eval j, ← ref.toPumpingRep_word, PumpingRefinement.pumpWord_eq,
      PumpingRep.pumpWord_eq_pumpWordMulti]
    rw [WeightedAutomaton.eval_eq_dotProduct, WeightedAutomaton.eval_eq_dotProduct]
    refine equivBoolInf_eq_top_iff_full
      ((equivBoolInfVec_iff _ _).mpr fun _ ↦ rfl) ?_
      ((equivBoolInfVec_iff _ _).mpr fun _ ↦ rfl)
    refine equivBoolInfMat_pumpWordMulti (Bj j) ref.toPumpingRep (hBj_idem j) fun l ↦ ?_
    split_ifs <;> omega
  let Jfin : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ fs j r.word ≠ ⊤)
  by_cases hJfin : Jfin.Nonempty
  · have hf_eq_inf' : ∀ (T : Finset (Fin n)) (i : ℕ), 1 ≤ i →
        f (ref.pumpWord T i) = Jfin.inf' hJfin (fun j ↦ fs j (ref.pumpWord T i)) := by
      intro T i hi
      rw [hf_eq]
      apply le_antisymm
      · refine Finset.le_inf' hJfin _ fun j _ ↦ iInf_le _ j
      · refine le_iInf fun j ↦ ?_
        by_cases hj : j ∈ Jfin
        · exact Finset.inf'_le _ hj
        · have hjt : fs j r.word = ⊤ := by
            by_contra hne
            exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          rw [(htop_inv j T i hi).mpr hjt]
          exact le_top
    by_cases hfirst : ∃ l : Fin k, ∀ j ∈ Jfin, ∀ i ≥ N,
        fs j (ref.pumpWord (S l) i) < fs j (ref.pumpWord (S l) (i + 1))
    · obtain ⟨l, hl⟩ := hfirst
      refine Or.inl ⟨l, N, fun i hi ↦ ?_⟩
      rw [hf_eq_inf' (S l) i (by omega), hf_eq_inf' (S l) (i + 1) (by omega)]
      obtain ⟨jstar, hjstar, hjstar_eq⟩ :=
        Finset.exists_mem_eq_inf' hJfin (fun j ↦ fs j (ref.pumpWord (S l) (i + 1)))
      rw [hjstar_eq]
      exact lt_of_le_of_lt (Finset.inf'_le (fun j ↦ fs j (ref.pumpWord (S l) i)) hjstar)
        (hl jstar hjstar i hi)
    · push Not at hfirst
      have hpick : ∀ l : Fin k, ∃ j ∈ Jfin, ∀ i ≥ N,
          fs j (ref.pumpWord (S l) i) = fs j (ref.pumpWord (S l) (i + 1)) := by
        intro l
        obtain ⟨j, hj, i', hi', hnotlt⟩ := hfirst l
        refine ⟨j, hj, ?_⟩
        have hd := (plus_only_pump_strict (Bj j) (hBjI j) (hBjT j) ref.toPumpingRep
          (hBj_idem j) hN_ge_Q (by omega) (S l)).2
        simp_rw [hBj_eval j, ← PumpingRefinement.pumpWord_eq] at hd
        rcases hd with heq | hlt
        · exact heq
        · exact absurd (hlt i' hi') (not_lt.mpr hnotlt)
      choose pick hpick_mem hpick_eq using hpick
      have hcard_lt : Fintype.card (Fin m) < Fintype.card (Fin k) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨l₁, l₂, hlne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt pick hcard_lt
      let j₀ : Fin m := pick l₁
      have hj₀_mem : j₀ ∈ Jfin := hpick_mem l₁
      let Uset : Finset (Fin n) := S l₁ ∪ S l₂
      have hj₀_const_U : ∀ i ≥ N,
          fs j₀ (ref.pumpWord Uset i) = fs j₀ (ref.pumpWord Uset (i + 1)) := by
        have h1 : ∀ i ≥ N, fs j₀ (ref.pumpWord (S l₁) i) = fs j₀ (ref.pumpWord (S l₁) (i + 1)) :=
          hpick_eq l₁
        have h2 : ∀ i ≥ N, fs j₀ (ref.pumpWord (S l₂) i) = fs j₀ (ref.pumpWord (S l₂) (i + 1)) := by
          simpa only [j₀, hpeq] using hpick_eq l₂
        have hpoU := plus_only_pump_strict (Bj j₀) (hBjI j₀) (hBjT j₀) ref.toPumpingRep
          (hBj_idem j₀) hN_ge_Q (by omega) Uset
        simp_rw [hBj_eval j₀, ← PumpingRefinement.pumpWord_eq] at hpoU
        rcases hpoU.2 with hconst | hstrict
        · exact hconst
        · exfalso
          obtain ⟨s, hsU, hslt⟩ := hpoU.1.mp hstrict
          rcases Finset.mem_union.mp hsU with hs1 | hs2
          · have hpo1 := (plus_only_pump_strict (Bj j₀) (hBjI j₀) (hBjT j₀) ref.toPumpingRep
              (hBj_idem j₀) hN_ge_Q (by omega) (S l₁)).1
            simp_rw [hBj_eval j₀, ← PumpingRefinement.pumpWord_eq] at hpo1
            exact absurd (h1 N le_rfl) (ne_of_lt (hpo1.mpr ⟨s, hs1, hslt⟩ N le_rfl))
          · have hpo2 := (plus_only_pump_strict (Bj j₀) (hBjI j₀) (hBjT j₀) ref.toPumpingRep
              (hBj_idem j₀) hN_ge_Q (by omega) (S l₂)).1
            simp_rw [hBj_eval j₀, ← PumpingRefinement.pumpWord_eq] at hpo2
            exact absurd (h2 N le_rfl) (ne_of_lt (hpo2.mpr ⟨s, hs2, hslt⟩ N le_rfl))
      have hj₀_fin_N : fs j₀ (ref.pumpWord Uset N) ≠ ⊤ := by
        intro ht
        exact (Finset.mem_filter.mp hj₀_mem).2 ((htop_inv j₀ Uset N (by omega)).mp ht)
      obtain ⟨M₀, hM₀⟩ := ENat.ne_top_iff_exists.mp hj₀_fin_N
      let Jeq : Finset (Fin m) := Jfin.filter fun j ↦
        ∀ i ≥ N, fs j (ref.pumpWord Uset i) = fs j (ref.pumpWord Uset (i + 1))
      have hJeq_ne : Jeq.Nonempty :=
        ⟨j₀, Finset.mem_filter.mpr ⟨hj₀_mem, hj₀_const_U⟩⟩
      have hJeq_val : ∀ j ∈ Jeq, ∀ i ≥ N,
          fs j (ref.pumpWord Uset i) = fs j (ref.pumpWord Uset N) := by
        intro j hj i hi
        have hconst := (Finset.mem_filter.mp hj).2
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
        induction d with
        | zero => simp
        | succ d ih =>
          rw [← Nat.add_assoc, ← hconst (N + d) (by omega), ih (by omega)]
      have hf_const : ∀ i ≥ N + M₀ + 1,
          f (ref.pumpWord Uset i) = Jeq.inf' hJeq_ne (fun j ↦ fs j (ref.pumpWord Uset N)) := by
        intro i hi
        rw [hf_eq_inf' Uset i (by omega)]
        apply le_antisymm
        · refine Finset.le_inf' hJeq_ne _ fun j hj ↦ ?_
          rw [← hJeq_val j hj i (by omega)]
          exact Finset.inf'_le _ (Finset.mem_filter.mp hj).1
        · refine Finset.le_inf' hJfin _ fun j hj ↦ ?_
          by_cases hje : j ∈ Jeq
          · rw [hJeq_val j hje i (by omega)]
            exact Finset.inf'_le _ hje
          · have hstrict : ∀ t ≥ N,
                fs j (ref.pumpWord Uset t) < fs j (ref.pumpWord Uset (t + 1)) := by
              have hd := (plus_only_pump_strict (Bj j) (hBjI j) (hBjT j) ref.toPumpingRep
                (hBj_idem j) hN_ge_Q (by omega) Uset).2
              simp_rw [hBj_eval j, ← PumpingRefinement.pumpWord_eq] at hd
              rcases hd with hconst | hlt
              · exact absurd (Finset.mem_filter.mpr ⟨hj, hconst⟩) hje
              · exact hlt
            have hge := enat_strictMono_ge hstrict (i - N)
            have hi_eq : N + (i - N) = i := by omega
            rw [hi_eq] at hge
            have hM0_le : (M₀ : ENat) ≤ fs j (ref.pumpWord Uset i) :=
              le_trans (by exact_mod_cast (show M₀ ≤ i - N by omega)) hge
            exact le_trans (Finset.inf'_le (fun j ↦ fs j (ref.pumpWord Uset N))
              (Finset.mem_filter.mpr ⟨hj₀_mem, hj₀_const_U⟩)) (hM₀.symm ▸ hM0_le)
      refine Or.inr ⟨l₁, l₂, hlne, N + M₀ + 1, fun i hi ↦ ?_⟩
      rw [hf_const i hi, hf_const (i + 1) (by omega)]
  · have hall_top : ∀ (j : Fin m) (T : Finset (Fin n)) (i : ℕ), 1 ≤ i →
        fs j (ref.pumpWord T i) = ⊤ := by
      intro j T i hi
      have hjt : fs j r.word = ⊤ := by
        by_contra hne
        exact hJfin ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩⟩
      exact (htop_inv j T i hi).mpr hjt
    have hf_top : ∀ (T : Finset (Fin n)) (i : ℕ), 1 ≤ i → f (ref.pumpWord T i) = ⊤ := by
      intro T i hi
      rw [hf_eq]
      exact iInf_eq_top.mpr fun j ↦ hall_top j T i hi
    have hk2 : 2 ≤ k := le_trans hN_ge_2 hk
    refine Or.inr ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      fun h ↦ by have h1 := congrArg Fin.val h; simp at h1, 1, fun i hi ↦ ?_⟩
    rw [hf_top _ i hi, hf_top _ (i + 1) (by omega)]

end FiniteMinPumping

end Papers.arxiv_2001_06272
