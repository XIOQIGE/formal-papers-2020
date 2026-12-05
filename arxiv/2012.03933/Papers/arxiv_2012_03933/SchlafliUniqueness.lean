module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Nasmith, "An Exceptional
   Combinatorial Sequence and Standard Model Particles", arXiv:2012.03933,
   https://arxiv.org/abs/2012.03933. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2012_03933.StronglyRegularModels

import PaperLib.Combinatorics.BlockDesign.GeneralizedQuadrangle
import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Mathlib.LinearAlgebra.Matrix.Trace
import Papers.arxiv_2012_03933.GeneralizedQuadrangles

/-!
# Uniqueness of the Schläfli Graph Complement `srg(27, 16, 10, 8)`

Formalization of the Seidel–Cameron–Goethals uniqueness proof for `srg(27, 16, 10, 8)` in
Theorem 2.2(e) of Nasmith (arXiv:2012.03933):

1. `even5ToSchlafli` embeds the 16 even-weight words of `(Fin 5 → Bool)` into `SchlafliVert`,
   mapping Hamming distance `4` to `schlafliGraph`-adjacency.
2. `srg27_gram_identity` establishes the rank-6 projection / Gram identity
   `12 * R(a, b) = 3 * R(x₀, a) * R(x₀, b) + ∑ i, (R(yᵢ, a) - R(zᵢ, a)) * (R(yᵢ, b) - R(zᵢ, b))`
   for any `srg(27, 10, 1, 5)` via `(P - Q)² = P - Q` and `trace (P - Q) = 0`.
3. `srg27_code_props` and `srg27_iso_schlafli` identify the 16 non-neighbors of `x₀` with the
   even-weight binary `5`-code, yielding `srg_27_16_10_8_unique`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2012_03933

open SimpleGraph BlockIncidence

/-! ### Uniqueness of `srg(27, 16, 10, 8)` -/

section SchlafliUniqueness

private def isoCompl {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Gᶜ ≃g Hᶜ :=
  ⟨e.toEquiv, by simp [SimpleGraph.compl_adj, e.injective.eq_iff, e.map_rel_iff]⟩

private def even5ToSchlafli
    (w : {w : Fin 5 → Bool // hammingWeightBool w % 2 = 0}) : SchlafliVert :=
  let S := (Finset.univ.filter fun i : Fin 5 ↦ w.1 i = true).image Fin.castSucc
  if h2 : S.card = 2 then Sum.inr (Sum.inr ⟨S, h2⟩) else if S.card = 0 then Sum.inr (Sum.inl 5)
  else Sum.inl (if !w.1 0 then 0 else if !w.1 1 then 1 else if !w.1 2 then 2
    else if !w.1 3 then 3 else 4)

private def schlafliAdjPred (u v : SchlafliVert) : Bool :=
  match u, v with
  | Sum.inl i, Sum.inr (Sum.inl j) | Sum.inr (Sum.inl j), Sum.inl i => decide (i ≠ j)
  | Sum.inl i, Sum.inr (Sum.inr s) | Sum.inr (Sum.inr s), Sum.inl i => decide (i ∈ s.1)
  | Sum.inr (Sum.inl i), Sum.inr (Sum.inr s) | Sum.inr (Sum.inr s), Sum.inr (Sum.inl i) =>
      decide (i ∈ s.1)
  | Sum.inr (Sum.inr s), Sum.inr (Sum.inr t) => decide (Disjoint s.1 t.1)
  | _, _ => false

private lemma schlafliGraph_adj_eq_pred (u v : SchlafliVert) :
    schlafliGraph.Adj u v ↔ schlafliAdjPred u v = true := by
  rw [schlafliGraph_adj_iff]
  rcases u with i | i | s <;> rcases v with j | j | t <;> simp [schlafliAdjPred]

private lemma even5ToSchlafli_props :
    (∀ w₁ w₂, even5ToSchlafli w₁ = even5ToSchlafli w₂ → w₁ = w₂) ∧
    (∀ w₁ w₂, w₁ ≠ w₂ → (hammingDist w₁.1 w₂.1 = 4 ↔
      schlafliGraph.Adj (even5ToSchlafli w₁) (even5ToSchlafli w₂))) ∧
    (∀ w (k : Fin 5),
      (schlafliGraph.Adj (even5ToSchlafli w) (Sum.inr (Sum.inl k.castSucc)) ↔ w.1 k = true) ∧
      (schlafliGraph.Adj (even5ToSchlafli w) (Sum.inr (Sum.inr
        ⟨{k.castSucc, (5 : Fin 6)}, Finset.card_pair (Fin.castSucc_ne_last k)⟩)) ↔
        w.1 k = false)) ∧
    (∀ w, ¬ schlafliGraph.Adj (even5ToSchlafli w) (Sum.inl (5 : Fin 6)) ∧
      even5ToSchlafli w ≠ Sum.inl (5 : Fin 6) ∧
      (∀ k : Fin 5, even5ToSchlafli w ≠ Sum.inr (Sum.inl k.castSucc)) ∧
      (∀ k : Fin 5, even5ToSchlafli w ≠ Sum.inr (Sum.inr
        ⟨{k.castSucc, (5 : Fin 6)}, Finset.card_pair (Fin.castSucc_ne_last k)⟩))) := by
  simp only [schlafliGraph_adj_eq_pred]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private lemma even5_parity_xor (a b : Fin 5 → Bool) :
    (hammingWeightBool a + hammingWeightBool b) % 2 = hammingDist a b % 2 := by
  revert a b; decide

private lemma even5_flip0_parity (a : Fin 5 → Bool) :
    hammingWeightBool (fun i ↦ if i = 0 then !a 0 else a i) % 2 ≠ hammingWeightBool a % 2 := by
  revert a; decide

private lemma even5_flip0_dist (a b : Fin 5 → Bool) :
    hammingDist (fun i ↦ if i = 0 then !a 0 else a i) (fun i ↦ if i = 0 then !b 0 else b i) =
      hammingDist a b := by
  revert a b; decide

private noncomputable def srg27R {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] : Matrix V V ℝ :=
  (3 : ℝ) • 1 - (3 : ℝ) • H.adjMatrix ℝ + Matrix.of fun _ _ ↦ 1

private lemma srg27R_symm {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (a b : V) : srg27R H a b = srg27R H b a := by
  simp only [srg27R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, SimpleGraph.adjMatrix_apply, smul_eq_mul, eq_comm, H.adj_comm]

private lemma srg27R_diag {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (a : V) : srg27R H a a = 4 := by
  simp [srg27R, SimpleGraph.adjMatrix_apply]; norm_num

private lemma srg27R_adj {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {a b : V} (h : H.Adj a b) : srg27R H a b = -2 := by
  simp [srg27R, SimpleGraph.adjMatrix_apply, h, h.ne]; norm_num

private lemma srg27R_nadj {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {a b : V} (hne : a ≠ b) (hna : ¬ H.Adj a b) : srg27R H a b = 1 := by
  simp [srg27R, SimpleGraph.adjMatrix_apply, hne, hna]

private lemma srg27_gram_identity {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.IsSRGWith 27 10 1 5) (x₀ : V) (y z : Fin 5 → V)
    (hadj_x₀y : ∀ i, H.Adj x₀ (y i)) (hadj_x₀z : ∀ i, H.Adj x₀ (z i))
    (hadj_yz : ∀ i, H.Adj (y i) (z i))
    (hna_cross : ∀ {i j : Fin 5}, i ≠ j →
      (y i ≠ y j ∧ ¬ H.Adj (y i) (y j)) ∧ (y i ≠ z j ∧ ¬ H.Adj (y i) (z j)) ∧
      (z i ≠ y j ∧ ¬ H.Adj (z i) (y j)) ∧ (z i ≠ z j ∧ ¬ H.Adj (z i) (z j))) :
    ∀ a b : V, 12 * srg27R H a b = 3 * srg27R H x₀ a * srg27R H x₀ b +
      ∑ i : Fin 5, (srg27R H (y i) a - srg27R H (z i) a) *
        (srg27R H (y i) b - srg27R H (z i) b) := by
  classical
  let A : Matrix V V ℝ := H.adjMatrix ℝ; let J : Matrix V V ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hAJ : A * J = (10 : ℝ) • J := by
    ext a b; simp only [A, J, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      mul_one, SimpleGraph.adjMatrix_apply, Finset.sum_boole]
    rw [show (Finset.univ.filter fun x ↦ H.Adj a x) = H.neighborFinset a by ext; simp,
      card_neighborFinset_eq_degree, hH.regular a]; norm_num
  have hJA : J * A = (10 : ℝ) • J := by
    have hJt : J.transpose = J := by ext; rfl
    have h1 := congrArg Matrix.transpose hAJ
    rwa [Matrix.transpose_mul, H.transpose_adjMatrix, hJt, Matrix.transpose_smul, hJt] at h1
  have hJJ : J * J = (27 : ℝ) • J := by ext a b; simp [J, Matrix.mul_apply, hH.card]
  have hA2 : A * A = (5 : ℝ) • 1 - (4 : ℝ) • A + (5 : ℝ) • J := by
    have hAc : Hᶜ.adjMatrix ℝ = J - 1 - A := by
      ext a b; simp only [A, J, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply,
        SimpleGraph.adjMatrix_apply, SimpleGraph.compl_adj]
      by_cases hab : a = b; · subst hab; simp
      · by_cases hadj : H.Adj a b <;> simp [hab, hadj]
    have hm := hH.matrix_eq (α := ℝ); rw [sq, hAc] at hm; rw [hm]; ext a b
    simp only [A, J, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.one_apply]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
    by_cases hab : a = b <;> simp only [hab, ↓reduceIte] <;> ring
  have hR2 : srg27R H * srg27R H = (18 : ℝ) • srg27R H := by
    have hR : srg27R H = (3 : ℝ) • 1 - (3 : ℝ) • A + J := rfl
    have hmul : ((3 : ℝ) • (1 : Matrix V V ℝ) - (3 : ℝ) • A + J) *
        ((3 : ℝ) • 1 - (3 : ℝ) • A + J) = (9 : ℝ) • 1 - (18 : ℝ) • A + (9 : ℝ) • (A * A) +
          (6 : ℝ) • J - (3 : ℝ) • (A * J) - (3 : ℝ) • (J * A) + J * J := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hR, hmul, hA2, hAJ, hJA, hJJ]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hR_dot (a b) : ∑ x, srg27R H a x * srg27R H b x = 18 * srg27R H a b := by
    have h := congrFun (congrFun hR2 a) b
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
    exact (Finset.sum_congr rfl fun x _ ↦ by rw [srg27R_symm H b x]).trans h
  let P : Matrix V V ℝ := (1 / 18 : ℝ) • srg27R H
  let w : Option (Fin 5) → V → ℝ :=
    fun o a ↦ Option.elim o (srg27R H x₀ a) (fun i ↦ srg27R H (y i) a - srg27R H (z i) a)
  let c : Option (Fin 5) → ℝ := fun o ↦ Option.elim o (1 / 72) (fun _ ↦ 1 / 216)
  have hc_ne : ∀ o, c o ≠ 0 := fun o ↦ by cases o <;> norm_num [c]
  have hw_dot : ∀ i j, ∑ x, w i x * w j x = if i = j then (c i)⁻¹ else 0 := fun i j ↦ by
    rcases i with _ | i <;> rcases j with _ | j
    · simp only [w, c, Option.elim_none, ↓reduceIte, hR_dot]; rw [srg27R_diag H x₀]; norm_num
    · simp only [w, Option.elim_none, Option.elim_some, mul_sub, Finset.sum_sub_distrib, hR_dot]
      rw [srg27R_symm H x₀ (y j), srg27R_symm H x₀ (z j), srg27R_symm H (y j) x₀,
        srg27R_symm H (z j) x₀, srg27R_adj H (hadj_x₀y j), srg27R_adj H (hadj_x₀z j)]; norm_num
    · simp only [w, Option.elim_some, Option.elim_none, sub_mul, Finset.sum_sub_distrib, hR_dot]
      rw [srg27R_adj H (hadj_x₀y i).symm, srg27R_adj H (hadj_x₀z i).symm]; norm_num
    · have hlin : ∑ x, (srg27R H (y i) x - srg27R H (z i) x) *
            (srg27R H (y j) x - srg27R H (z j) x) = 18 * (srg27R H (y i) (y j) -
            srg27R H (y i) (z j) - srg27R H (z i) (y j) + srg27R H (z i) (z j)) := by
        simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hR_dot]; ring
      simp only [w, Option.elim_some, hlin]; by_cases hij : i = j
      · subst hij; simp only [c, ↓reduceIte, Option.elim_some]
        rw [srg27R_diag H, srg27R_diag H, srg27R_adj H (hadj_yz i),
          srg27R_adj H (hadj_yz i).symm]; norm_num
      · obtain ⟨h1, h2, h3, h4⟩ := hna_cross hij
        rw [srg27R_nadj H h1.1 h1.2, srg27R_nadj H h2.1 h2.2, srg27R_nadj H h3.1 h3.2,
          srg27R_nadj H h4.1 h4.2, ite_eq_right_iff.mpr (by simp [hij])]; norm_num
  let Q : Matrix V V ℝ := Matrix.of fun a b ↦ ∑ o : Option (Fin 5), c o * w o a * w o b
  have hPw : ∀ o a, ∑ x, P a x * w o x = w o a := fun o a ↦ by
    cases o with
    | none =>
      simp only [P, w, Option.elim_none, Matrix.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum, hR_dot a x₀]; rw [srg27R_symm H a x₀]; ring
    | some k =>
      simp only [P, w, Option.elim_some, Matrix.smul_apply, smul_eq_mul, mul_assoc,
        ← Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, hR_dot]
      rw [srg27R_symm H a (y k), srg27R_symm H a (z k)]; ring
  have hPQ : P * Q = Q := by
    ext a b
    simp only [Matrix.mul_apply, Q, Matrix.of_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    have hpull : ∑ x, P a x * (c o * w o x * w o b) = c o * (∑ x, P a x * w o x) * w o b := by
      rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    change ∑ x, P a x * (c o * w o x * w o b) = c o * w o a * w o b; rw [hpull, hPw o a]
  have hPsymm : P.transpose = P := by
    ext a b; simp only [Matrix.transpose_apply, P, Matrix.smul_apply, smul_eq_mul, srg27R_symm H]
  have hQsymm : Q.transpose = Q := by
    ext a b; simp only [Matrix.transpose_apply, Q, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQP : Q * P = Q := by
    have h := congrArg Matrix.transpose hPQ; rwa [Matrix.transpose_mul, hPsymm, hQsymm] at h
  have hQ2 : Q * Q = Q := by
    ext a b; simp only [Matrix.mul_apply, Q, Matrix.of_apply]
    have hswap : (∑ x, (∑ i, c i * w i a * w i x) * (∑ j, c j * w j x * w j b)) =
        ∑ i, ∑ j, (c i * w i a * (c j * w j b)) * ∑ x, w i x * w j x := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hswap]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [hw_dot]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hc_ne i]
  have hP2 : P * P = P := by
    simp only [P, Matrix.smul_mul, Matrix.mul_smul, hR2, smul_smul]; norm_num
  have hPtr : P.trace = 6 := by
    simp only [P, Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul]
    simp_rw [srg27R_diag H]; simp [hH.card]; norm_num
  have hQtr : Q.trace = 6 := by
    simp only [Matrix.trace, Matrix.diag, Q, Matrix.of_apply]; rw [Finset.sum_comm]
    trans ∑ o : Option (Fin 5), c o * ∑ a, w o a * w o a
    · exact Finset.sum_congr rfl fun o _ ↦
        by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · have hself (o) : c o * ∑ a, w o a * w o a = 1 := by
        rw [hw_dot o o, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_inv_cancel₀ (hc_ne o)]
      simp_rw [hself]; simp
  have htr0 : ((P - Q) * (P - Q)).trace = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP2, hPQ, hQP, hQ2,
      show P - Q - (Q - Q) = P - Q by abel, Matrix.trace_sub, hPtr, hQtr, sub_self]
  have hsum0 : ∑ a, ∑ b, (P a b - Q a b) ^ 2 = 0 := by
    rw [← htr0, Matrix.trace]; refine Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ ?_
    have hp := congrFun (congrFun hPsymm a) b; have hq := congrFun (congrFun hQsymm a) b
    simp only [Matrix.transpose_apply] at hp hq
    simp only [Matrix.sub_apply]; rw [← hp, ← hq]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
  have hPQ_eq : P = Q := Matrix.ext fun a b ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hall a (Finset.mem_univ a)) b (Finset.mem_univ b)))
  intro a b; have h := congrArg (216 * ·) (congrFun (congrFun hPQ_eq a) b)
  simp only [P, Q, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fintype.sum_option] at h
  rw [mul_add, Finset.mul_sum,
    show ∑ i : Fin 5, 216 * (c (some i) * w (some i) a * w (some i) b) =
      ∑ i : Fin 5, w (some i) a * w (some i) b from
      Finset.sum_congr rfl fun _ _ ↦ by simp only [c, Option.elim_some]; ring] at h
  simp only [c, w, Option.elim_none, Option.elim_some] at h; linear_combination h

private lemma srg27_code_props {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] (hH : H.IsSRGWith 27 10 1 5) (x₀ : V) (y z : Fin 5 → V)
    (hadj_x₀y : ∀ i, H.Adj x₀ (y i)) (hadj_x₀z : ∀ i, H.Adj x₀ (z i))
    (hadj_yz : ∀ i, H.Adj (y i) (z i))
    (hR_id : ∀ a b : V, 12 * srg27R H a b = 3 * srg27R H x₀ a * srg27R H x₀ b +
      ∑ i : Fin 5, (srg27R H (y i) a - srg27R H (z i) a) *
        (srg27R H (y i) b - srg27R H (z i) b)) :
    let M : Finset V := Finset.univ.filter fun w ↦ w ≠ x₀ ∧ ¬ H.Adj x₀ w
    let σ₀ : V → Fin 5 → Bool := fun w i ↦ decide (H.Adj (z i) w)
    M.card = 16 ∧
    (∀ w ∈ M, ∀ i, (H.Adj w (z i) ↔ σ₀ w i = true) ∧ (H.Adj w (y i) ↔ σ₀ w i = false)) ∧
    (∀ a ∈ M, ∀ b ∈ M, a ≠ b →
      (H.Adj a b ↔ hammingDist (σ₀ a) (σ₀ b) = 4) ∧
      (¬ H.Adj a b → hammingDist (σ₀ a) (σ₀ b) = 2)) ∧
    Set.InjOn σ₀ M := by
  classical
  intro M σ₀
  have hM_card : M.card = 16 := by
    have hsub : H.neighborFinset x₀ ⊆ Finset.univ.erase x₀ := fun w hw ↦
      Finset.mem_erase.mpr ⟨((mem_neighborFinset H x₀ w).mp hw).ne.symm, Finset.mem_univ _⟩
    rw [show M = (Finset.univ.erase x₀) \ H.neighborFinset x₀ by ext; simp [M],
      Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hH.card, card_neighborFinset_eq_degree, hH.regular x₀]
  have hM_not_yz : ∀ w ∈ M, ∀ i, w ≠ y i ∧ w ≠ z i := fun w hw i ↦ by
    obtain ⟨_, _, hna⟩ := Finset.mem_filter.mp hw
    exact ⟨fun h ↦ hna (h ▸ hadj_x₀y i), fun h ↦ hna (h ▸ hadj_x₀z i)⟩
  have hM_not_both : ∀ w ∈ M, ∀ i, ¬ (H.Adj (y i) w ∧ H.Adj (z i) w) :=
    fun w hw i ⟨hyw, hzw⟩ ↦ by
      have h1 := hH.of_adj (y i) (z i) (hadj_yz i)
      have h2 : 2 ≤ Fintype.card (H.commonNeighbors (y i) (z i)) := by
        rw [← Set.toFinset_card]; exact Finset.one_lt_card.mpr
          ⟨x₀, Set.mem_toFinset.mpr
            (H.mem_commonNeighbors.mpr ⟨(hadj_x₀y i).symm, (hadj_x₀z i).symm⟩),
           w, Set.mem_toFinset.mpr (H.mem_commonNeighbors.mpr ⟨hyw, hzw⟩),
           (Finset.mem_filter.mp hw).2.1.symm⟩
      omega
  let v : Fin 5 → V → ℝ := fun i a ↦ srg27R H (y i) a - srg27R H (z i) a
  have hM_vi_sq : ∀ w ∈ M, ∀ i, (v i w) ^ 2 ≤ 9 := fun w hw i ↦ by
    obtain ⟨hwy, hwz⟩ := hM_not_yz w hw i
    by_cases h1 : H.Adj (y i) w <;> by_cases h2 : H.Adj (z i) w
    · exact absurd ⟨h1, h2⟩ (hM_not_both w hw i)
    · simp only [v, srg27R_adj H h1, srg27R_nadj H hwz.symm h2]; norm_num
    · simp only [v, srg27R_nadj H hwy.symm h1, srg27R_adj H h2]; norm_num
    · simp only [v, srg27R_nadj H hwy.symm h1, srg27R_nadj H hwz.symm h2]; norm_num
  have hM_vi_pm3 : ∀ w ∈ M, ∀ i, v i w = 3 ∨ v i w = -3 := fun w hw i ↦ by
    have hsum45 : ∑ k : Fin 5, (v k w) ^ 2 = 45 := by
      have hid := hR_id w w; obtain ⟨_, hne, hna⟩ := Finset.mem_filter.mp hw
      rw [srg27R_diag H w, srg27R_nadj H hne.symm hna] at hid
      have hsq : ∑ k : Fin 5, v k w * v k w = ∑ k : Fin 5, (v k w) ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      change 12 * 4 = 3 * 1 * 1 + ∑ k : Fin 5, v k w * v k w at hid; linarith
    have hzero : ∑ k : Fin 5, (9 - (v k w) ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hsum45]; norm_num
    have hall :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hM_vi_sq w hw k)).mp hzero
    rcases mul_eq_zero.mp (by nlinarith [hall i (Finset.mem_univ i)] :
        (v i w - 3) * (v i w + 3) = 0) with h | h <;>
      [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have hM_adj_yz : ∀ w ∈ M, ∀ i,
      (H.Adj w (z i) ↔ σ₀ w i = true) ∧ (H.Adj w (y i) ↔ σ₀ w i = false) := fun w hw i ↦ by
    obtain ⟨hwy, hwz⟩ := hM_not_yz w hw i
    have hne : H.Adj (y i) w ∨ H.Adj (z i) w := by
      by_contra hno; push Not at hno
      rcases hM_vi_pm3 w hw i with h | h <;>
        simp [v, srg27R_nadj H hwy.symm hno.1, srg27R_nadj H hwz.symm hno.2] at h
    have hnb := hM_not_both w hw i; simp only [σ₀, H.adj_comm w]
    by_cases hz : H.Adj (z i) w <;> simp [hz] <;> tauto
  have hσ₀_v : ∀ w ∈ M, ∀ i, v i w = if σ₀ w i then 3 else -3 := fun w hw i ↦ by
    obtain ⟨hwy, hwz⟩ := hM_not_yz w hw i; by_cases hz : H.Adj (z i) w
    · simp [σ₀, hz, v, srg27R_nadj H hwy.symm (fun h ↦ hM_not_both w hw i ⟨h, hz⟩),
        srg27R_adj H hz]; norm_num
    · have hy : H.Adj (y i) w := ((hM_adj_yz w hw i).2.mpr (by simp [σ₀, hz])).symm
      simp [σ₀, hz, v, srg27R_adj H hy, srg27R_nadj H hwz.symm hz]; norm_num
  have hM_dist : ∀ a ∈ M, ∀ b ∈ M,
      12 * srg27R H a b = 48 - 18 * (hammingDist (σ₀ a) (σ₀ b) : ℝ) := fun a ha b hb ↦ by
    have hid := hR_id a b
    obtain ⟨_, hnea, hnaa⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, hneb, hnab⟩ := Finset.mem_filter.mp hb
    have hsum : ∑ i : Fin 5, v i a * v i b = 45 - 18 * (hammingDist (σ₀ a) (σ₀ b) : ℝ) := by
      have hterm (i : Fin 5) : v i a * v i b = 9 - if σ₀ a i ≠ σ₀ b i then 18 else 0 := by
        rw [hσ₀_v a ha i, hσ₀_v b hb i]; cases σ₀ a i <;> cases σ₀ b i <;> norm_num
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      change 5 * (9 : ℝ) - (hammingDist (σ₀ a) (σ₀ b) : ℝ) * 18 = _; ring
    rw [srg27R_nadj H hnea.symm hnaa, srg27R_nadj H hneb.symm hnab] at hid
    change 12 * srg27R H a b = 3 * 1 * 1 + ∑ i : Fin 5, v i a * v i b at hid; linarith
  refine ⟨hM_card, hM_adj_yz, fun a ha b hb hne ↦ ?_, fun a ha b hb heq ↦ by_contra fun hne ↦ by
    have hd := hM_dist a ha b hb; rw [heq, hammingDist_self] at hd
    by_cases hadj : H.Adj a b <;> [rw [srg27R_adj H hadj] at hd;
      rw [srg27R_nadj H hne hadj] at hd] <;> norm_num at hd⟩
  have hd := hM_dist a ha b hb; by_cases hadj : H.Adj a b
  · rw [srg27R_adj H hadj] at hd
    exact ⟨by simp [hadj, Nat.cast_injective (R := ℝ)
      (by linarith : ((hammingDist (σ₀ a) (σ₀ b) : ℕ) : ℝ) = 4)], fun h ↦ absurd hadj h⟩
  · rw [srg27R_nadj H hne hadj] at hd
    have h2 : hammingDist (σ₀ a) (σ₀ b) = 2 :=
      Nat.cast_injective (R := ℝ) (by push_cast; linarith)
    exact ⟨by simp [hadj, h2], fun _ ↦ h2⟩

private lemma srg27_iso_schlafli {V : Type*} [Fintype V] {H : SimpleGraph V}
    (hHcard : Fintype.card V = 27) (x₀ : V) (y z : Fin 5 → V) (M : Finset V)
    (σ : V → Fin 5 → Bool)
    (hpart : ∀ a : V, a = x₀ ∨ (∃ k, a = y k) ∨ (∃ k, a = z k) ∨ a ∈ M)
    (hy_ne : ∀ i, y i ≠ x₀) (hz_ne : ∀ i, z i ≠ x₀) (hyz_ne : ∀ i, y i ≠ z i)
    (hM_x₀ : ∀ w ∈ M, w ≠ x₀ ∧ ¬ H.Adj x₀ w) (hadj_x₀y : ∀ i, H.Adj x₀ (y i))
    (hadj_x₀z : ∀ i, H.Adj x₀ (z i)) (hadj_yz : ∀ i, H.Adj (y i) (z i))
    (hcross : ∀ {i j : Fin 5}, i ≠ j → (y i ≠ y j ∧ ¬ H.Adj (y i) (y j)) ∧
      (y i ≠ z j ∧ ¬ H.Adj (y i) (z j)) ∧ (z i ≠ z j ∧ ¬ H.Adj (z i) (z j)))
    (hσ_even : ∀ w ∈ M, hammingWeightBool (σ w) % 2 = 0)
    (hσ_adj_yz : ∀ w ∈ M, ∀ k, (H.Adj w (z k) ↔ σ w k = true) ∧ (H.Adj w (y k) ↔ σ w k = false))
    (hM_hd_adj : ∀ a ∈ M, ∀ b ∈ M, a ≠ b → (H.Adj a b ↔ hammingDist (σ a) (σ b) = 4))
    (hM_inj : Set.InjOn σ M) : Nonempty (H ≃g schlafliGraph) := by
  classical
  obtain ⟨hE_inj, hE_adj, hE_yz, hE_disj⟩ := even5ToSchlafli_props
  let yVert : Fin 5 → SchlafliVert := fun k ↦
    Sum.inr (Sum.inr ⟨{k.castSucc, (5 : Fin 6)}, Finset.card_pair (Fin.castSucc_ne_last k)⟩)
  let zVert : Fin 5 → SchlafliVert := fun k ↦ Sum.inr (Sum.inl k.castSucc)
  let f : V → SchlafliVert := fun a ↦
    if _ : a = x₀ then Sum.inl (5 : Fin 6)
    else if hy : ∃ k, a = y k then yVert hy.choose
    else if hz : ∃ k, a = z k then zVert hz.choose
    else even5ToSchlafli ⟨σ a, hσ_even a (by rcases hpart a with h | h | h | h <;> simp_all)⟩
  have hf_x₀ : f x₀ = Sum.inl (5 : Fin 6) := by simp [f]
  have hy_inj : Function.Injective y := fun i j h ↦ by_contra fun hij ↦ (hcross hij).1.1 h
  have hz_inj : Function.Injective z := fun i j h ↦ by_contra fun hij ↦ (hcross hij).2.2.1 h
  have hyz_disj : ∀ i j, y i ≠ z j := fun i j ↦
    if hij : i = j then hij ▸ hyz_ne i else (hcross hij).2.1.1
  have hf_y : ∀ k, f (y k) = yVert k := fun k ↦ by
    have hex : ∃ j, y k = y j := ⟨k, rfl⟩
    simp only [f, hy_ne k, ↓reduceDIte, hex]; exact congrArg yVert (hy_inj hex.choose_spec).symm
  have hf_z : ∀ k, f (z k) = zVert k := fun k ↦ by
    have hny : ¬ ∃ j, z k = y j := fun ⟨j, hj⟩ ↦ hyz_disj j k hj.symm
    have hex : ∃ j, z k = z j := ⟨k, rfl⟩
    simp only [f, hz_ne k, hny, ↓reduceDIte, hex]
    exact congrArg zVert (hz_inj hex.choose_spec).symm
  have hf_M : ∀ w (hw : w ∈ M), f w = even5ToSchlafli ⟨σ w, hσ_even w hw⟩ := fun w hw ↦ by
    have hny : ¬ ∃ k, w = y k := fun ⟨k, hk⟩ ↦ (hM_x₀ w hw).2 (hk ▸ hadj_x₀y k)
    have hnz : ¬ ∃ k, w = z k := fun ⟨k, hk⟩ ↦ (hM_x₀ w hw).2 (hk ▸ hadj_x₀z k)
    simp only [f, (hM_x₀ w hw).1, hny, hnz, ↓reduceDIte]
  have hne5 : ∀ k : Fin 5, k.castSucc ≠ (5 : Fin 6) := Fin.castSucc_ne_last
  have hfinj : Function.Injective f := fun a b hab ↦ by
    rcases hpart a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ha <;>
      rcases hpart b with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | hb <;>
      try (simp only [hf_x₀, hf_y, hf_z] at hab; cases hab)
    · rfl
    · rw [hf_x₀, hf_M b hb] at hab; exact absurd hab.symm (hE_disj _).2.1
    · rw [hf_y, hf_y] at hab
      have hset : ({i.castSucc, (5 : Fin 6)} : Finset (Fin 6)) = {j.castSucc, 5} := by
        simpa [yVert] using hab
      have him : i.castSucc ∈ ({j.castSucc, (5 : Fin 6)} : Finset (Fin 6)) := hset ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at him
      exact congrArg y (Fin.castSucc_injective 5 (him.resolve_right (hne5 i)))
    · rw [hf_y, hf_M b hb] at hab; exact absurd hab.symm ((hE_disj _).2.2.2 i)
    · rw [hf_z, hf_z] at hab
      exact congrArg z (Fin.castSucc_injective 5 (by simpa [zVert] using hab))
    · rw [hf_z, hf_M b hb] at hab; exact absurd hab.symm ((hE_disj _).2.2.1 i)
    · rw [hf_M a ha, hf_x₀] at hab; exact absurd hab (hE_disj _).2.1
    · rw [hf_M a ha, hf_y] at hab; exact absurd hab ((hE_disj _).2.2.2 j)
    · rw [hf_M a ha, hf_z] at hab; exact absurd hab ((hE_disj _).2.2.1 j)
    · rw [hf_M a ha, hf_M b hb] at hab
      exact hM_inj ha hb (congrArg Subtype.val (hE_inj _ _ hab))
  let eV : V ≃ SchlafliVert := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [hHcard, isSRGWith_schlafliGraph.card]⟩)
  have hsym : ∀ {a b}, (schlafliGraph.Adj (f a) (f b) ↔ H.Adj a b) →
      (schlafliGraph.Adj (f b) (f a) ↔ H.Adj b a) := fun h ↦ by
    rwa [schlafliGraph.adj_comm, H.adj_comm]
  have h_xy (k) : schlafliGraph.Adj (f x₀) (f (y k)) ↔ H.Adj x₀ (y k) := by
    rw [hf_x₀, hf_y]; simp [yVert, hadj_x₀y k]
  have h_xz (k) : schlafliGraph.Adj (f x₀) (f (z k)) ↔ H.Adj x₀ (z k) := by
    rw [hf_x₀, hf_z]; simp [zVert, hadj_x₀z k, (hne5 k).symm]
  have h_xm (w) (hw : w ∈ M) : schlafliGraph.Adj (f w) (f x₀) ↔ H.Adj w x₀ := by
    rw [hf_M w hw, hf_x₀]; have hna : ¬ H.Adj w x₀ := fun h ↦ (hM_x₀ w hw).2 h.symm
    simp [hna, (hE_disj _).1]
  have h_yz (i j) : schlafliGraph.Adj (f (y i)) (f (z j)) ↔ H.Adj (y i) (z j) := by
    rw [hf_y, hf_z]; by_cases hij : i = j
    · subst hij; simp [yVert, zVert, hadj_yz i]
    · simp [yVert, zVert, (Fin.castSucc_injective 5).ne (Ne.symm hij), hne5 j, (hcross hij).2.1.2]
  have h_ym (w) (hw : w ∈ M) (k) : schlafliGraph.Adj (f w) (f (y k)) ↔ H.Adj w (y k) := by
    rw [hf_M w hw, hf_y]; exact (hE_yz _ k).2.trans (hσ_adj_yz w hw k).2.symm
  have h_zm (w) (hw : w ∈ M) (k) : schlafliGraph.Adj (f w) (f (z k)) ↔ H.Adj w (z k) := by
    rw [hf_M w hw, hf_z]; exact (hE_yz _ k).1.trans (hσ_adj_yz w hw k).1.symm
  refine ⟨{ toEquiv := eV, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  rcases hpart a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ha <;>
    rcases hpart b with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | hb <;>
    simp only [eV, Equiv.ofBijective_apply]
  · rw [hf_x₀]; simp
  · exact h_xy j
  · exact h_xz j
  · exact hsym (h_xm b hb)
  · exact hsym (h_xy i)
  · rw [hf_y, hf_y]; by_cases hij : i = j
    · subst hij; simp [yVert]
    · simp [yVert, (hne5 i).symm, hne5 j, (hcross hij).1.2]
  · exact h_yz i j
  · exact hsym (h_ym b hb i)
  · exact hsym (h_xz i)
  · exact hsym (h_yz j i)
  · rw [hf_z, hf_z]; by_cases hij : i = j
    · subst hij; simp [zVert]
    · simp [zVert, (hcross hij).2.2.2]
  · exact hsym (h_zm b hb i)
  · exact h_xm a ha
  · exact h_ym a ha j
  · exact h_zm a ha j
  · rw [hf_M a ha, hf_M b hb]; by_cases hab : a = b; · subst hab; simp
    · have hne_w : (⟨σ a, hσ_even a ha⟩ :
          {w : Fin 5 → Bool // hammingWeightBool w % 2 = 0}) ≠ ⟨σ b, hσ_even b hb⟩ :=
        fun h ↦ hab (hM_inj ha hb (congrArg Subtype.val h))
      rw [← hE_adj _ _ hne_w]; exact (hM_hd_adj a ha b hb hab).symm

/-- Uniqueness of `srg(27, 16, 10, 8)`: every strongly regular graph with parameters
`(27, 16, 10, 8)` is isomorphic to `schlafliGraphᶜ`. -/
theorem srg_27_16_10_8_unique {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsSRGWith 27 16 10 8) : Nonempty (G ≃g schlafliGraphᶜ) := by
  classical
  let H := Gᶜ; have hH : H.IsSRGWith 27 10 1 5 := by simpa using hG.compl
  obtain ⟨hQ, hcol, _⟩ := isGeneralizedQuadrangle_triangles_of_isSRGWith (t := 4) hH
  let blocks : {T : Finset V // H.IsNClique 3 T} → Finset V := Subtype.val
  have _ : IsGeneralizedQuadrangle blocks 2 4 := hQ
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by rw [hH.card]; omega : 0 < Fintype.card V)
  let ePen : Fin 5 ≃ {L // L ∈ pointPencil blocks x₀} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hQ.card_pointPencil x₀])).symm
  have hpair_ex : ∀ i : Fin 5, ∃ y z : V, y ≠ z ∧ (ePen i).1.1.erase x₀ = {y, z} := fun i ↦
    Finset.card_eq_two.mp (by
      rw [Finset.card_erase_of_mem ((mem_pointPencil blocks).mp (ePen i).2),
        hQ.card_lines (ePen i).1])
  let y₀ : Fin 5 → V := fun i ↦ (hpair_ex i).choose
  let z₀ : Fin 5 → V := fun i ↦ (hpair_ex i).choose_spec.choose
  have hyz_er0 (i) := (hpair_ex i).choose_spec.choose_spec
  have hy_in0 : ∀ i, y₀ i ≠ x₀ ∧ y₀ i ∈ (ePen i).1.1 :=
    fun i ↦ Finset.mem_erase.mp ((hyz_er0 i).2 ▸ Finset.mem_insert_self _ _)
  have hz_in0 : ∀ i, z₀ i ≠ x₀ ∧ z₀ i ∈ (ePen i).1.1 := fun i ↦
    Finset.mem_erase.mp ((hyz_er0 i).2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hadj_x₀y0 (i) : H.Adj x₀ (y₀ i) :=
    (ePen i).1.2.isClique ((mem_pointPencil blocks).mp (ePen i).2) (hy_in0 i).2 (hy_in0 i).1.symm
  have hadj_x₀z0 (i) : H.Adj x₀ (z₀ i) :=
    (ePen i).1.2.isClique ((mem_pointPencil blocks).mp (ePen i).2) (hz_in0 i).2 (hz_in0 i).1.symm
  have hadj_yz0 (i) : H.Adj (y₀ i) (z₀ i) :=
    (ePen i).1.2.isClique (hy_in0 i).2 (hz_in0 i).2 (hyz_er0 i).1
  have hdisj_pen : ∀ {i j : Fin 5}, i ≠ j →
      Disjoint ((ePen i).1.1.erase x₀) ((ePen j).1.1.erase x₀) := fun {i j} hij ↦ by
    rw [Finset.disjoint_left]; intro w hwi hwj; rw [Finset.mem_erase] at hwi hwj
    exact hwi.1 (hQ.inter_lines_subsingleton (fun h ↦ hij (ePen.injective (Subtype.ext h)))
      ⟨hwi.2, hwj.2⟩
      ⟨(mem_pointPencil blocks).mp (ePen i).2, (mem_pointPencil blocks).mp (ePen j).2⟩)
  have hna_cross : ∀ {i j : Fin 5} {a b : V}, i ≠ j → a ∈ (ePen i).1.1.erase x₀ →
      b ∈ (ePen j).1.1.erase x₀ → a ≠ b ∧ ¬ H.Adj a b := fun {i j a b} hij ha hb ↦ by
    refine ⟨fun h ↦ Finset.disjoint_left.mp (hdisj_pen hij) ha (h ▸ hb), fun hadj ↦ ?_⟩
    rw [Finset.mem_erase] at ha hb
    have hb_in : b ∈ (ePen i).1.1 := IsGeneralizedQuadrangle.mem_line_of_collinear_of_collinear
      (blocks := blocks) (s := 2) (t := 4) ha.1.symm ((mem_pointPencil blocks).mp (ePen i).2) ha.2
      ⟨(ePen j).1, hb.2, (mem_pointPencil blocks).mp (ePen j).2⟩
      ((collinearityGraph_adj blocks b a).mp (hcol.symm ▸ hadj.symm)).2
    exact Finset.disjoint_left.mp (hdisj_pen hij) (Finset.mem_erase.mpr ⟨hb.1, hb_in⟩)
      (Finset.mem_erase.mpr hb)
  have hR_id := srg27_gram_identity hH x₀ y₀ z₀ hadj_x₀y0 hadj_x₀z0 hadj_yz0 fun hij ↦
    ⟨hna_cross hij (Finset.mem_erase.mpr (hy_in0 _)) (Finset.mem_erase.mpr (hy_in0 _)),
     hna_cross hij (Finset.mem_erase.mpr (hy_in0 _)) (Finset.mem_erase.mpr (hz_in0 _)),
     hna_cross hij (Finset.mem_erase.mpr (hz_in0 _)) (Finset.mem_erase.mpr (hy_in0 _)),
     hna_cross hij (Finset.mem_erase.mpr (hz_in0 _)) (Finset.mem_erase.mpr (hz_in0 _))⟩
  let M : Finset V := Finset.univ.filter fun w ↦ w ≠ x₀ ∧ ¬ H.Adj x₀ w
  let σ₀ : V → Fin 5 → Bool := fun w i ↦ decide (H.Adj (z₀ i) w)
  obtain ⟨hM_card, hσ₀_adj_yz, hM_hd_adj0, hM_inj0⟩ :=
    srg27_code_props hH x₀ y₀ z₀ hadj_x₀y0 hadj_x₀z0 hadj_yz0 hR_id
  obtain ⟨u₀, hu₀M⟩ := Finset.card_pos.mp (by rw [hM_card]; omega)
  have hpart0 : ∀ a : V, a = x₀ ∨ (∃ k, a = y₀ k) ∨ (∃ k, a = z₀ k) ∨ a ∈ M := fun a ↦ by
    by_cases hx : a = x₀; · exact Or.inl hx
    by_cases hadj : H.Adj x₀ a
    · obtain ⟨L, ⟨hxL, haL⟩, _⟩ := IsGeneralizedQuadrangle.existsUnique_line_of_adj
        (blocks := blocks) (s := 2) (t := 4) (hcol.symm ▸ hadj)
      let k := ePen.symm ⟨L, (mem_pointPencil blocks).mpr hxL⟩
      have ha_er : a ∈ (ePen k).1.1.erase x₀ := Finset.mem_erase.mpr ⟨hx, by simpa [k] using haL⟩
      rw [(hyz_er0 k).2, Finset.mem_insert, Finset.mem_singleton] at ha_er
      rcases ha_er with rfl | rfl
      exacts [Or.inr (Or.inl ⟨k, rfl⟩), Or.inr (Or.inr (Or.inl ⟨k, rfl⟩))]
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hadj⟩)))
  have hpar0 : ∀ w ∈ M, hammingWeightBool (σ₀ w) % 2 = hammingWeightBool (σ₀ u₀) % 2 :=
    fun w hw ↦ by
      by_cases h : w = u₀; · rw [h]
      have hev : hammingDist (σ₀ w) (σ₀ u₀) % 2 = 0 := by
        by_cases hadj : H.Adj w u₀
        · rw [(hM_hd_adj0 w hw u₀ hu₀M h).1.mp hadj]
        · rw [(hM_hd_adj0 w hw u₀ hu₀M h).2 hadj]
      have := even5_parity_xor (σ₀ w) (σ₀ u₀); omega
  let sw : Bool := decide (hammingWeightBool (σ₀ u₀) % 2 ≠ 0)
  let y : Fin 5 → V := fun i ↦ if sw && i == 0 then z₀ 0 else y₀ i
  let z : Fin 5 → V := fun i ↦ if sw && i == 0 then y₀ 0 else z₀ i
  let σ : V → Fin 5 → Bool := fun w i ↦ if sw && i == 0 then !σ₀ w 0 else σ₀ w i
  have hpart : ∀ a : V, a = x₀ ∨ (∃ k, a = y k) ∨ (∃ k, a = z k) ∨ a ∈ M := fun a ↦ by
    rcases hpart0 a with h | ⟨k, hk⟩ | ⟨k, hk⟩ | h; · exact Or.inl h
    · by_cases hs : sw ∧ k = 0
      · exact Or.inr (Or.inr (Or.inl ⟨0, by simp [z, hs.1, hs.2, hk]⟩))
      · exact Or.inr (Or.inl ⟨k, by simp [y, hk]; tauto⟩)
    · by_cases hs : sw ∧ k = 0
      · exact Or.inr (Or.inl ⟨0, by simp [y, hs.1, hs.2, hk]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨k, by simp [z, hk]; tauto⟩))
    · exact Or.inr (Or.inr (Or.inr h))
  have hy_in (i) : y i ∈ (ePen i).1.1.erase x₀ := by
    cases hsw : sw <;> fin_cases i <;>
      simp [y, hsw, Finset.mem_erase.mpr (hy_in0 _), Finset.mem_erase.mpr (hz_in0 _)]
  have hz_in (i) : z i ∈ (ePen i).1.1.erase x₀ := by
    cases hsw : sw <;> fin_cases i <;>
      simp [z, hsw, Finset.mem_erase.mpr (hy_in0 _), Finset.mem_erase.mpr (hz_in0 _)]
  obtain ⟨eH⟩ : Nonempty (H ≃g schlafliGraph) := srg27_iso_schlafli hH.card x₀ y z M σ hpart
    (fun i ↦ (Finset.mem_erase.mp (hy_in i)).1) (fun i ↦ (Finset.mem_erase.mp (hz_in i)).1)
    (fun i ↦ by
      cases hsw : sw <;> fin_cases i <;> simp only [y, z, hsw]
      exacts [(hyz_er0 _).1, (hyz_er0 _).1, (hyz_er0 _).1, (hyz_er0 _).1, (hyz_er0 _).1,
        (hyz_er0 0).1.symm, (hyz_er0 _).1, (hyz_er0 _).1, (hyz_er0 _).1, (hyz_er0 _).1])
    (fun w hw ↦ (Finset.mem_filter.mp hw).2)
    (fun i ↦ by cases hsw : sw <;> fin_cases i <;> simp [y, hsw, hadj_x₀y0, hadj_x₀z0 0])
    (fun i ↦ by cases hsw : sw <;> fin_cases i <;> simp [z, hsw, hadj_x₀z0, hadj_x₀y0 0])
    (fun i ↦ by cases hsw : sw <;> fin_cases i <;>
      simp [y, z, hsw, hadj_yz0, (hadj_yz0 0).symm])
    (fun hij ↦ ⟨hna_cross hij (hy_in _) (hy_in _), hna_cross hij (hy_in _) (hz_in _),
      hna_cross hij (hz_in _) (hz_in _)⟩)
    (fun w hw ↦ by
      have hp := hpar0 w hw; cases hsw : sw
      · have h0 : hammingWeightBool (σ₀ u₀) % 2 = 0 := by
          simpa [sw, decide_eq_false_iff_not] using hsw
        simpa [σ, hsw] using hp.trans h0
      · have h1 := even5_flip0_parity (σ₀ w)
        have h2 : hammingWeightBool (σ w) % 2 ≠ hammingWeightBool (σ₀ w) % 2 := by
          simpa [σ, hsw] using h1
        have hne0 : hammingWeightBool (σ₀ u₀) % 2 ≠ 0 := by simpa [sw] using hsw
        omega)
    (fun w hw k ↦ by
      by_cases hk : k = 0
      · subst hk; cases hsw : sw <;> simp only [y, z, σ, hsw, Bool.false_and, Bool.true_and,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.not_eq_false']
        · exact hσ₀_adj_yz w hw 0
        · exact ⟨(hσ₀_adj_yz w hw 0).2, (hσ₀_adj_yz w hw 0).1⟩
      · have hbe : (k == 0) = false := beq_eq_false_iff_ne.mpr hk
        simp only [y, z, σ, hbe, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hσ₀_adj_yz w hw k)
    (fun a ha b hb hne ↦ by
      have hdist : hammingDist (σ a) (σ b) = hammingDist (σ₀ a) (σ₀ b) := by
        cases hsw : sw <;> simp [σ, hsw, even5_flip0_dist]
      rw [hdist]; exact (hM_hd_adj0 a ha b hb hne).1)
    (fun a ha b hb hab ↦ hM_inj0 ha hb (funext fun i ↦ by
      have hi := congrFun hab i
      by_cases h0 : sw = true ∧ i = 0
      · rcases h0 with ⟨hs, rfl⟩; simp only [σ, hs, Bool.true_and, beq_self_eq_true, ↓reduceIte,
          Bool.not_inj_iff] at hi; exact hi
      · have hcond : (sw && i == 0) = false := by
          by_cases hs : sw = true; · simp [hs, show i ≠ 0 from fun h ↦ h0 ⟨hs, h⟩]
          · simp [hs]
        change (if (sw && i == 0) = true then !σ₀ a 0 else σ₀ a i) =
          (if (sw && i == 0) = true then !σ₀ b 0 else σ₀ b i) at hi
        rwa [hcond, ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true,
          ite_eq_right_iff.mpr fun h ↦ absurd h Bool.false_ne_true] at hi))
  have eG : Gᶜᶜ ≃g schlafliGraphᶜ := isoCompl eH
  rw [compl_compl] at eG; exact ⟨eG⟩

end SchlafliUniqueness

end Papers.arxiv_2012_03933
