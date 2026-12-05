module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takashi Komatsu, Norio Konno, Iwao Sato, "A
   Characteristic Polynomial for The Transition Probability Matrix of A Correlated Random Walk
   on A Graph", arXiv:2012.09619, https://arxiv.org/abs/2012.09619v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2012_09619.IharaEulerProduct
public import Papers.arxiv_2012_09619.RegularCRW
public import Papers.arxiv_2012_09619.SemiregularCRW

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Stochasticity, Case-1 Source Discrepancy Counterexamples, and Non-Vacuity Witnesses

Formalizes three companion components for `arXiv:2012.09619`:

1. **Stochasticity of Section 7 transition matrices**: entrywise nonnegativity and column sums of
   `cycleSecondCRWMatrix`, and entrywise nonnegativity and row/column sums (doubly stochastic) of
   `regularUniformCRWMatrix`.
2. **Concrete counterexamples for minor source discrepancies (`arXiv:2012.09619v1`)**:
   - Section 4 (`main.tex:375`): `P = J₀ R` fails on `K₃` and `P₃`, while `P = R J₀` holds.
   - Section 6 (`main.tex:614–617`): Theorem 6 with printed `-` signs evaluates on `C₄` at
     `u = 1/2` to `-63 / 256 ≠ 225 / 256 = det (I₈ - (1/2) P)`.
   - Section 5 (`main.tex:583`): the `2m × 2m` global Grover matrix of `K₅` (`4`-regular) is not
     normalized Hadamard, while the `4 × 4` local Grover coin `localGroverCoin 4` is.
   - Section 3 Corollary 1 (`main.tex:336`) and Section 6 Corollary 5 (`main.tex:934`): tree
     boundary cases `K₂` (`|E| = 1 < 2 = |V|`) and `K₁,₂` (`|E| = 2 < 3 = |V|`).
   - Section 7 Corollary 8 (`main.tex:1324`) and proof typos (`main.tex:1150, 1173, 1177`):
     `2(m - n) = 0 ≠ 3 = 2m - n` on `C₃`, and explicit `[0, 1]` stochastic parameters falsifying
     the misprinted algebraic factors.
3. **Unconditional non-degenerate joint-hypothesis witnesses**: concrete graph instantiations on
   `K₃` (Theorems 1–4 & Corollary 1), `K₅` (Theorem 5 & Corollaries 2–3), `K₂,₃` with `m < n`
   (Theorem 6 & Corollaries 4–5), and `C₅` with asymmetric parameters (Theorem 7 & Corollaries 6–7).
-/

public section

open Finset Matrix Polynomial SimpleGraph

namespace Papers.arxiv_2012_09619

/-! ### 1. Stochasticity of Section 7 Transition Matrices -/

section Section7Stochasticity

/-- Entrywise nonnegativity of the second-type CRW matrix `cycleSecondCRWMatrix` on `C_n` when
`0 ≤ a, b, c, d`. -/
theorem cycleSecondCRWMatrix_nonneg {n : ℕ} [NeZero n] {R : Type*} [Zero R] [Preorder R]
    {a b c d : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (e f : (SimpleGraph.cycleGraph n).Dart) :
    0 ≤ cycleSecondCRWMatrix n a b c d e f := by
  rw [cycleSecondCRWMatrix_apply]
  split_ifs <;> first | exact ha | exact hb | exact hc | exact hd | exact le_refl 0

private lemma sum_cycleShiftMatrix_col {n : ℕ} [NeZero n] {R : Type*} [CommRing R] (j : Fin n) :
    ∑ i : Fin n, cycleShiftMatrix n R i j = 1 := by
  have hj : (∑ i : Fin n, if j = i + 1 then (1 : R) else 0) =
      if j = (j - 1) + 1 then (1 : R) else 0 := by
    refine Finset.sum_eq_single (j - 1) ?_ ?_
    · intro i _ hi
      have hne : j ≠ i + 1 := fun h ↦ hi (eq_sub_of_add_eq h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  simp only [cycleShiftMatrix_apply]
  rw [hj]
  exact ite_eq_left_of_eq_true _ _ (eq_true (sub_add_cancel j 1).symm)

private lemma sum_transpose_cycleShiftMatrix_col {n : ℕ} [NeZero n] {R : Type*} [CommRing R]
    (j : Fin n) :
    ∑ i : Fin n, (cycleShiftMatrix n R)ᵀ i j = 1 := by
  have hj : (∑ i : Fin n, if i = j + 1 then (1 : R) else 0) =
      if j + 1 = j + 1 then (1 : R) else 0 :=
    Finset.sum_eq_single (j + 1) (fun i _ hi ↦ by simp only [hi, ↓reduceIte])
      (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
  simp only [Matrix.transpose_apply, cycleShiftMatrix_apply]
  rw [hj]
  simp only [↓reduceIte]

/-- Column-stochasticity of `cycleSecondCRWMatrix`: for `3 ≤ n`, `a + c = 1`, and `b + d = 1`,
every column sum of `cycleSecondCRWMatrix n a b c d` equals `1`. -/
theorem sum_cycleSecondCRWMatrix_col {n : ℕ} (hn : 3 ≤ n) {R : Type*} [CommRing R]
    {a b c d : R} (hac : a + c = 1) (hbd : b + d = 1) (f : (SimpleGraph.cycleGraph n).Dart) :
    ∑ e : (SimpleGraph.cycleGraph n).Dart, cycleSecondCRWMatrix n a b c d e f = 1 := by
  have hne : NeZero n := ⟨by omega⟩
  let φ := cycleDartEquiv n hn
  let y := φ.symm f
  have hf : f = φ y := (φ.apply_symm_apply f).symm
  rw [hf, ← Equiv.sum_comp φ]
  have hblock (x : Fin n ⊕ Fin n) :
      cycleSecondCRWMatrix n a b c d (φ x) (φ y) = cycleSecondCRWBlockMatrix n a b c d x y := by
    have h := congrFun (congrFun
      (cycleSecondCRWMatrix_reindex_cycleDartEquiv hn (R := R) a b c d) x) y
    simpa [Matrix.reindex_apply, φ] using h
  simp_rw [hblock, Fintype.sum_sum_type]
  rcases y with j | j
  · simp only [cycleSecondCRWBlockMatrix_apply_inl_inl, cycleSecondCRWBlockMatrix_apply_inr_inl,
      Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_transpose_cycleShiftMatrix_col,
      mul_one]
    have h1 : (∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) R) i j) = 1 := by
      simp [Matrix.one_apply]
    rw [h1, mul_one, add_comm]
    exact hbd
  · simp only [cycleSecondCRWBlockMatrix_apply_inl_inr, cycleSecondCRWBlockMatrix_apply_inr_inr,
      Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, sum_cycleShiftMatrix_col, mul_one]
    have h1 : (∑ i : Fin n, (1 : Matrix (Fin n) (Fin n) R) i j) = 1 := by
      simp [Matrix.one_apply]
    rw [h1, mul_one, add_comm]
    exact hac

/-- Entrywise nonnegativity of `regularUniformCRWMatrix G d ℝ`. -/
theorem regularUniformCRWMatrix_nonneg {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    (d : ℕ) (e f : G.Dart) :
    0 ≤ regularUniformCRWMatrix G d ℝ e f := by
  rw [regularUniformCRWMatrix_apply]
  split_ifs
  · positivity
  · rfl

private lemma card_dart_filter_fst_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun f : G.Dart ↦ f.fst = v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun f _ ↦ f.snd) ?_ ?_ ?_
  · intro f hf
    rw [Finset.mem_filter] at hf
    exact (G.mem_neighborFinset v f.snd).mpr (hf.2 ▸ f.adj)
  · intro f₁ hf₁ f₂ hf₂ h
    rw [Finset.mem_filter] at hf₁ hf₂
    exact SimpleGraph.Dart.ext _ _ (Prod.ext (hf₁.2.trans hf₂.2.symm) h)
  · intro w hw
    exact ⟨⟨(v, w), (G.mem_neighborFinset v w).mp hw⟩, by simp, rfl⟩

private lemma card_dart_filter_snd_eq {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    (Finset.univ.filter fun e : G.Dart ↦ e.snd = v).card = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun e _ ↦ e.fst) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he
    exact (G.mem_neighborFinset v e.fst).mpr ((he.2 ▸ e.adj).symm)
  · intro e₁ he₁ e₂ he₂ h
    rw [Finset.mem_filter] at he₁ he₂
    exact SimpleGraph.Dart.ext _ _ (Prod.ext h (he₁.2.trans he₂.2.symm))
  · intro w hw
    exact ⟨⟨(w, v), ((G.mem_neighborFinset v w).mp hw).symm⟩, by simp, rfl⟩

/-- Row-stochasticity of `regularUniformCRWMatrix`: for a `d`-regular finite graph with
`(d : R) ≠ 0`, every row sum of `regularUniformCRWMatrix G d R` equals `1`. -/
theorem sum_regularUniformCRWMatrix_row {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (R : Type*) [Field R] (hdR : (d : R) ≠ 0) (e : G.Dart) :
    ∑ f : G.Dart, regularUniformCRWMatrix G d R e f = 1 := by
  have hfilt : (Finset.univ.filter fun f : G.Dart ↦ e.snd = f.fst) =
      Finset.univ.filter fun f : G.Dart ↦ f.fst = e.snd :=
    Finset.filter_congr fun _ _ ↦ eq_comm
  have hsum : (∑ f : G.Dart, regularUniformCRWMatrix G d R e f) =
      ((Finset.univ.filter fun f : G.Dart ↦ f.fst = e.snd).card : R) * (d : R)⁻¹ := by
    simp only [regularUniformCRWMatrix_apply]
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, card_dart_filter_fst_eq, hreg e.snd, mul_inv_cancel₀ hdR]

/-- Column-stochasticity of `regularUniformCRWMatrix`: for a `d`-regular finite graph with
`(d : R) ≠ 0`, every column sum of `regularUniformCRWMatrix G d R` equals `1`, making
`regularUniformCRWMatrix` doubly stochastic. -/
theorem sum_regularUniformCRWMatrix_col {V : Type*} (G : SimpleGraph V) [Fintype V]
    [DecidableEq V] [DecidableRel G.Adj] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (R : Type*) [Field R] (hdR : (d : R) ≠ 0) (f : G.Dart) :
    ∑ e : G.Dart, regularUniformCRWMatrix G d R e f = 1 := by
  have hsum : (∑ e : G.Dart, regularUniformCRWMatrix G d R e f) =
      ((Finset.univ.filter fun e : G.Dart ↦ e.snd = f.fst).card : R) * (d : R)⁻¹ := by
    simp only [regularUniformCRWMatrix_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, card_dart_filter_snd_eq, hreg f.fst, mul_inv_cancel₀ hdR]

end Section7Stochasticity

/-! ### 2. Case-1 Counterexamples for Source Discrepancies (`arXiv:2012.09619v1`) -/

section Counterexamples

/-- Simple path graph `P₃` on `Fin 3` (`0 — 1 — 2`), with vertex degrees `1, 2, 1`. -/
def path3Graph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by intro u v h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨by intro u h; rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp at h⟩

instance : DecidableRel path3Graph.Adj := fun u v ↦
  inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

/-- **Section 4 factor-order counterexample on `K₃`** (`main.tex:375`): the printed formula
`P = J₀ R` is false even on `K₃`, whereas `P = R J₀` holds. -/
theorem counterexample_groverCRW_eq_dartReversal_mul_reflect_top_fin3 :
    let G := (⊤ : SimpleGraph (Fin 3))
    groverCRWMatrix G ℝ ≠ G.dartReversal * groverCRWReflectMatrix G ℝ ∧
      groverCRWMatrix G ℝ = groverCRWReflectMatrix G ℝ * G.dartReversal := by
  intro G
  have hmap : G.dartReversal.map (algebraMap ℝ ℝ) = G.dartReversal := by
    ext e f; simp
  refine ⟨?_, ?_⟩
  · intro heq
    let e : G.Dart := ⟨(0, 1), by decide⟩
    let f : G.Dart := ⟨(2, 0), by decide⟩
    have hentry := congrFun (congrFun heq e) f
    have hP : groverCRWMatrix G ℝ e f = 1 := by
      have hdeg : G.degree (0 : Fin 3) = 2 := by decide
      have hfe : f ≠ e.symm := by decide
      have hfba : f.snd = e.fst := rfl
      rw [groverCRWMatrix_apply]
      simp only [hfe, hfba, ↓reduceIte]
      change 4 / (G.degree (0 : Fin 3) : ℝ) ^ 2 = 1
      rw [hdeg]; norm_num
    have hJR : (G.dartReversal * groverCRWReflectMatrix G ℝ) e f = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single e.symm]
      · have hfe : f ≠ e.symm := by decide
        have hfst : e.symm.fst ≠ f.fst := by decide
        simp only [G.dartReversal_apply, Dart.symm_symm, ↓reduceIte, one_mul]
        rw [groverCRWReflectMatrix_apply]
        simp only [hfe, hfst, ↓reduceIte]
      · intro g _ hge
        have hne : e ≠ g.symm := fun h ↦ hge (by simp [h])
        simp only [G.dartReversal_apply, hne, ↓reduceIte, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hP, hJR] at hentry
    norm_num at hentry
  · simpa [hmap] using groverCRWMatrix_eq_reflect_mul_dartReversal G ℝ

/-- **Section 4 factor-order counterexample on `P₃`** (`main.tex:375`): `P = J₀ R` also fails on
the irregular connected path graph `P₃` (vertex degrees `1, 2, 1`), while `P = R J₀` holds. -/
theorem counterexample_groverCRW_eq_dartReversal_mul_reflect_path3 :
    groverCRWMatrix path3Graph ℝ ≠ path3Graph.dartReversal * groverCRWReflectMatrix path3Graph ℝ ∧
      groverCRWMatrix path3Graph ℝ =
        groverCRWReflectMatrix path3Graph ℝ * path3Graph.dartReversal := by
  have hmap : path3Graph.dartReversal.map (algebraMap ℝ ℝ) = path3Graph.dartReversal := by
    ext e f; simp
  refine ⟨?_, ?_⟩
  · intro heq
    let e : path3Graph.Dart := ⟨(1, 0), by simp [path3Graph]⟩
    let f : path3Graph.Dart := ⟨(2, 1), by simp [path3Graph]⟩
    have hentry := congrFun (congrFun heq e) f
    have hP : groverCRWMatrix path3Graph ℝ e f = 1 := by
      have hdeg : path3Graph.degree (1 : Fin 3) = 2 := by
        rw [← path3Graph.card_neighborFinset_eq_degree]
        have hs : path3Graph.neighborFinset (1 : Fin 3) = {0, 2} := by
          ext x; rw [path3Graph.mem_neighborFinset]; fin_cases x <;> simp [path3Graph]
        rw [hs]; decide
      have hfe : f ≠ e.symm := by
        intro h; have h1 := congrArg (fun d : path3Graph.Dart ↦ d.fst) h; simp [e, f] at h1
      have hfba : f.snd = e.fst := rfl
      rw [groverCRWMatrix_apply]
      simp only [hfe, hfba, ↓reduceIte]
      change 4 / (path3Graph.degree (1 : Fin 3) : ℝ) ^ 2 = 1
      rw [hdeg]; norm_num
    have hJR : (path3Graph.dartReversal * groverCRWReflectMatrix path3Graph ℝ) e f = 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single e.symm]
      · have hfe : f ≠ e.symm := by
          intro h; have h1 := congrArg (fun d : path3Graph.Dart ↦ d.fst) h; simp [e, f] at h1
        have hfst : e.symm.fst ≠ f.fst := by simp [e, f]
        simp only [path3Graph.dartReversal_apply, Dart.symm_symm, ↓reduceIte, one_mul]
        rw [groverCRWReflectMatrix_apply]
        simp only [hfe, hfst, ↓reduceIte]
      · intro g _ hge
        have hne : e ≠ g.symm := fun h ↦ hge (by simp [h])
        simp only [path3Graph.dartReversal_apply, hne, ↓reduceIte, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    rw [hP, hJR] at hentry
    norm_num at hentry
  · simpa [hmap] using groverCRWMatrix_eq_reflect_mul_dartReversal path3Graph ℝ

/-- **Section 6 Theorem 6 sign counterexample on `C₄`** (`main.tex:614–617`): on the connected
`(2, 2)`-semiregular bipartite graph `C₄` (`m = n = 2`, `ν = ε = 4`) at `u = 1 / 2`, the true
determinant `det (I₈ - (1 / 2) P) = 225 / 256` whereas the printed `-`-sign RHS evaluates to
`-63 / 256`. -/
theorem counterexample_thm6_minus_sign_cycle4 :
    let G := SimpleGraph.cycleGraph 4
    let A : Finset (Fin 4) := {0, 2}
    let B : Finset (Fin 4) := {1, 3}
    let lam : Fin A.card → ℝ := ![2, 0] ∘ finCongr (by decide : A.card = 2)
    G.Connected ∧ IsSemiregularBipartite G A B 2 2 ∧ A.card ≤ B.card ∧
      Fintype.card (Fin 4) ≤ G.edgeFinset.card ∧
      (G.adjMatrix ℝ).charpoly.roots =
        Multiset.replicate (B.card - A.card) (0 : ℝ) +
          (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)) ∧
      (1 - (1 / 2 : ℂ) • groverCRWMatrix G ℂ).det = 225 / 256 ∧
      ((1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1) * (4 / 2 - 1)) ^
          (G.edgeFinset.card - Fintype.card (Fin 4)) *
        (1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1)) ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          ((1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1)) * (1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1)) -
            16 * ((lam j : ℂ) ^ 2 / (2 ^ 2 * 2 ^ 2)) * (1 / 2 : ℂ) ^ 2)) = -63 / 256 ∧
      (1 - (1 / 2 : ℂ) • groverCRWMatrix G ℂ).det ≠
        ((1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1) * (4 / 2 - 1)) ^
            (G.edgeFinset.card - Fintype.card (Fin 4)) *
          (1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1)) ^ (B.card - A.card) *
          ∏ j : Fin A.card,
            ((1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1)) * (1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1)) -
              16 * ((lam j : ℂ) ^ 2 / (2 ^ 2 * 2 ^ 2)) * (1 / 2 : ℂ) ^ 2)) := by
  intro G A B lam
  have h01 : G.Adj 0 1 := by decide
  have h12 : G.Adj 1 2 := by decide
  have h03 : G.Adj 0 3 := by decide
  have h21 : G.Adj 2 1 := by decide
  have h23 : G.Adj 2 3 := by decide
  have hconn : G.Connected := ⟨fun u v ↦ by
    have h0 : ∀ x : Fin 4, G.Reachable 0 x := fun x ↦ by
      fin_cases x
      · rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h03.reachable
    exact (h0 u).symm.trans (h0 v)⟩
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hbip : G.IsBipartiteWith (A : Set (Fin 4)) (B : Set (Fin 4)) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_coe]; decide
    · intro u v hadj
      fin_cases u <;> fin_cases v <;> simp only [Finset.mem_coe] <;>
        first | exact absurd hadj (by decide) | (left; decide) | (right; decide)
  have huniv_set : A ∪ B = Finset.univ := by decide
  have hsr : IsSemiregularBipartite G A B 2 2 :=
    (isSemiregularBipartite_iff G A B 2 2).mpr ⟨hbip, huniv_set, fun v _ ↦ hreg v, fun w _ ↦ hreg w⟩
  have hAcard : A.card = 2 := by decide
  have hBcard : B.card = 2 := by decide
  have hEcard : G.edgeFinset.card = 4 := by
    have := hsr.card_mul_left_eq_card_edgeFinset; omega
  have hVcard : Fintype.card (Fin 4) = 4 := by decide
  have hle : A.card ≤ B.card := by omega
  have hcard : Fintype.card (Fin 4) ≤ G.edgeFinset.card := by omega
  let eA : A ≃ Fin 2 :=
    { toFun := fun x ↦ if x.1 = 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨0, by decide⟩ else ⟨2, by decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have hx' : x = 0 ∨ x = 2 := by simpa [A] using hx
        rcases hx' with rfl | rfl <;> simp
      right_inv := fun i ↦ by fin_cases i <;> simp }
  have hEE : (biadjMatrix G A B ℝ * (biadjMatrix G A B ℝ)ᵀ).reindex eA eA =
      Matrix.of ![![(2 : ℝ), 2], ![2, 2]] := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, biadjMatrix_apply, Matrix.of_apply]
    have hB0 : ∀ w : B, (if G.Adj (eA.symm i).1 w.1 then (1 : ℝ) else 0) *
        (if G.Adj (eA.symm j).1 w.1 then (1 : ℝ) else 0) = 1 := fun ⟨w, hw⟩ ↦ by
      have hw' : w = 1 ∨ w = 3 := by simpa [B] using hw
      rcases hw' with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        simp [eA, h01, h03, h21, h23]
    rw [Finset.sum_congr rfl fun w _ ↦ hB0 w]
    fin_cases i <;> fin_cases j <;> simp [hBcard]
  have hcpEE : (biadjMatrix G A B ℝ * (biadjMatrix G A B ℝ)ᵀ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 4) := by
    rw [← Matrix.charpoly_reindex eA, hEE]
    apply Polynomial.funext; intro t
    rw [Matrix.eval_charpoly]
    have hM : Matrix.scalar (Fin 2) t - Matrix.of ![![(2 : ℝ), 2], ![2, 2]] =
        Matrix.of ![![t - 2, -2], ![-2, t - 2]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hM, Matrix.det_fin_two_of]
    simp; ring
  have hcpG : (G.adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C 2) * (Polynomial.X - Polynomial.C (-2)) *
        Polynomial.X * Polynomial.X := by
    rw [bipartite_adjMatrix_charpoly_factor G hbip huniv_set hle, hBcard, hAcard, Nat.sub_self,
      pow_zero, one_mul, hcpEE]
    simp only [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.C_comp]
    have h4 : (Polynomial.C (4 : ℝ) : Polynomial ℝ) = Polynomial.C (2 * 2) := by norm_num
    rw [h4, map_mul, map_neg]
    ring
  have hrootsG : (G.adjMatrix ℝ).charpoly.roots = {2, -2, 0, 0} := by
    have h01' : Polynomial.X - Polynomial.C (2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero 2
    have h02' : Polynomial.X - Polynomial.C (-2 : ℝ) ≠ 0 := Polynomial.X_sub_C_ne_zero (-2)
    have h03' : (Polynomial.X : Polynomial ℝ) ≠ 0 := Polynomial.X_ne_zero
    rw [hcpG,
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h01' h02') h03') h03'),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h01' h02') h03'),
      Polynomial.roots_mul (mul_ne_zero h01' h02'),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  let fA : Fin 2 ≃ Fin A.card := finCongr hAcard.symm
  have huniv : (Finset.univ : Finset (Fin A.card)).val =
      (Finset.univ : Finset (Fin 2)).val.map fA := by
    have hset : (Finset.univ : Finset (Fin A.card)) =
        (Finset.univ : Finset (Fin 2)).map fA.toEmbedding := by
      ext x; simp
    rw [hset]; rfl
  have hfin2 : (Finset.univ : Finset (Fin 2)).val = {0} + {1} := by decide
  have hlam0 : lam (fA 0) = 2 := by simp [lam, fA]
  have hlam1 : lam (fA 1) = 0 := by simp [lam, fA]
  have hBA0 : B.card - A.card = 0 := by omega
  have hEV0 : G.edgeFinset.card - Fintype.card (Fin 4) = 0 := by omega
  have hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)) := by
    rw [hBA0, Multiset.replicate_zero, zero_add, hrootsG, huniv,
      Multiset.bind_map, hfin2, Multiset.add_bind, Multiset.singleton_bind,
      Multiset.singleton_bind, hlam0, hlam1]
    simp only [Multiset.insert_eq_cons, neg_zero, ← Multiset.singleton_add]
    abel
  have hdet_true : (1 - (1 / 2 : ℂ) • groverCRWMatrix G ℂ).det = 225 / 256 := by
    rw [thm_semiregular_crw_det G hsr (by decide) (by decide) hle hcard lam hspec (1 / 2),
      hEV0, hBA0, pow_zero, pow_zero, one_mul, one_mul,
      ← Equiv.prod_comp fA, Fin.prod_univ_two, hlam0, hlam1]
    norm_num
  have hdet_bad :
      ((1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1) * (4 / 2 - 1)) ^
          (G.edgeFinset.card - Fintype.card (Fin 4)) *
        (1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1)) ^ (B.card - A.card) *
        ∏ j : Fin A.card,
          ((1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1)) * (1 - (1 / 2 : ℂ) ^ 2 * (4 / 2 - 1)) -
            16 * ((lam j : ℂ) ^ 2 / (2 ^ 2 * 2 ^ 2)) * (1 / 2 : ℂ) ^ 2)) = -63 / 256 := by
    rw [hEV0, hBA0, pow_zero, pow_zero, one_mul, one_mul,
      ← Equiv.prod_comp fA, Fin.prod_univ_two, hlam0, hlam1]
    norm_num
  refine ⟨hconn, hsr, hle, hcard, hspec, hdet_true, hdet_bad, ?_⟩
  rw [hdet_true, hdet_bad]
  norm_num

/-- **Section 5 Hadamard clarification on `K₅`** (`main.tex:583`): the `20 × 20` global Grover
matrix of `K₅` (`4`-regular) is not normalized Hadamard, whereas `localGroverCoin 4` is. -/
theorem counterexample_groverMatrix_not_hadamard_K5 :
    let G := (⊤ : SimpleGraph (Fin 5))
    G.Connected ∧ G.IsRegularOfDegree 4 ∧ ¬ IsNormalizedHadamard G.groverMatrix ∧
      IsNormalizedHadamard (localGroverCoin 4) := by
  intro G
  have hconn : G.Connected := ⟨fun u v ↦ by
    by_cases h : u = v
    · subst h; rfl
    · exact SimpleGraph.Adj.reachable h⟩
  have hreg := not_isNormalizedHadamard_groverMatrix_top_fin_five
  have hloc := (localGroverCoin_isNormalizedHadamard_iff_of_two_le (by decide : 2 ≤ 4)).mpr rfl
  exact ⟨hconn, hreg.1, hreg.2, hloc⟩

/-- **Section 3 Corollary 1 tree boundary on `K₂`** (`main.tex:336`): for `K₂`, `G` is connected
with positive vertex degrees, yet `|E(K₂)| = 1 < 2 = |V(K₂)|` and `|D(K₂)| = 2 < 2 |V(K₂)| = 4`. -/
theorem counterexample_cor1_tree_K2 :
    let G := (⊤ : SimpleGraph (Fin 2))
    G.Connected ∧ (∀ v : Fin 2, 0 < G.degree v) ∧
      G.edgeFinset.card = 1 ∧ Fintype.card (Fin 2) = 2 ∧
      G.edgeFinset.card < Fintype.card (Fin 2) ∧
        Fintype.card G.Dart < 2 * Fintype.card (Fin 2) := by
  intro G
  have hconn : G.Connected := ⟨fun u v ↦ by
    by_cases h : u = v
    · subst h; rfl
    · exact SimpleGraph.Adj.reachable h⟩
  have hdeg : ∀ v : Fin 2, 0 < G.degree v := fun v ↦ by fin_cases v <;> decide
  have hE : G.edgeFinset.card = 1 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  have hV : Fintype.card (Fin 2) = 2 := by decide
  have hD : Fintype.card G.Dart = 2 := by rw [G.dart_card_eq_twice_card_edges, hE]
  exact ⟨hconn, hdeg, hE, hV, by omega, by omega⟩

/-- Constructive decidability of adjacency on `completeBipartiteGraph α β`. -/
@[instance_reducible]
def completeBipartiteDecRel (α β : Type*) : DecidableRel (completeBipartiteGraph α β).Adj
  | Sum.inl _, Sum.inr _ => isTrue (by simp)
  | Sum.inr _, Sum.inl _ => isTrue (by simp)
  | Sum.inl _, Sum.inl _ => isFalse (by simp)
  | Sum.inr _, Sum.inr _ => isFalse (by simp)

/-- **Section 6 Corollary 5 tree boundary on `K₁,₂`** (`main.tex:934`): the tree `K₁,₂` is
connected and `(2, 1)`-semiregular bipartite with `m = 1 ≤ 2 = n`, yet `ε = 2 < 3 = ν`. -/
theorem counterexample_cor5_tree_K12 :
    let G := completeBipartiteGraph (Fin 1) (Fin 2)
    let A : Finset (Fin 1 ⊕ Fin 2) := Finset.univ.image Sum.inl
    let B : Finset (Fin 1 ⊕ Fin 2) := Finset.univ.image Sum.inr
    ∃ (_ : DecidableRel G.Adj),
      G.Connected ∧ IsSemiregularBipartite G A B 2 1 ∧ A.card = 1 ∧ B.card = 2 ∧
        G.edgeFinset.card = 2 ∧ Fintype.card (Fin 1 ⊕ Fin 2) = 3 ∧
        G.edgeFinset.card < Fintype.card (Fin 1 ⊕ Fin 2) := by
  intro G A B
  let _inst : DecidableRel G.Adj := completeBipartiteDecRel (Fin 1) (Fin 2)
  have hconn : G.Connected := ⟨fun u v ↦ by
    have h0 : ∀ a : Fin 1, ∀ b : Fin 2, G.Adj (Sum.inl a) (Sum.inr b) := fun _ _ ↦ by simp [G]
    have h1 : ∀ b : Fin 2, ∀ a : Fin 1, G.Adj (Sum.inr b) (Sum.inl a) := fun _ _ ↦ by simp [G]
    rcases u with a | b <;> rcases v with a' | b'
    · exact (h0 a 0).reachable.trans (h1 0 a').reachable
    · exact (h0 a b').reachable
    · exact (h1 b a').reachable
    · exact (h1 b 0).reachable.trans (h0 0 b').reachable⟩
  have hdeg_inl (a : Fin 1) : G.degree (Sum.inl a) = 2 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hs : G.neighborFinset (Sum.inl a) = B := by
      ext x; rcases x with a' | b' <;> simp [G, B]
    rw [hs, Finset.card_image_of_injective _ Sum.inr_injective]; decide
  have hdeg_inr (b : Fin 2) : G.degree (Sum.inr b) = 1 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hs : G.neighborFinset (Sum.inr b) = A := by
      ext x; rcases x with a' | b' <;> simp [G, A, Fin.eq_zero]
    rw [hs, Finset.card_image_of_injective _ Sum.inl_injective]; decide
  have hsr : IsSemiregularBipartite G A B 2 1 := by
    refine (isSemiregularBipartite_iff G A B 2 1).mpr ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [Finset.disjoint_coe]; decide
    · rintro (a | b) (a' | b') hadj <;> simp [G, A, B, Fin.eq_zero] at hadj ⊢
    · ext (a | b) <;> simp [A, B, Fin.eq_zero]
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
      exact hdeg_inl a
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
      exact hdeg_inr b
  have hAcard : A.card = 1 := by rw [Finset.card_image_of_injective _ Sum.inl_injective]; decide
  have hBcard : B.card = 2 := by rw [Finset.card_image_of_injective _ Sum.inr_injective]; decide
  have hEcard : G.edgeFinset.card = 2 := by
    have := hsr.card_mul_left_eq_card_edgeFinset; omega
  have hVcard : Fintype.card (Fin 1 ⊕ Fin 2) = 3 := by decide
  exact ⟨inferInstance, hconn, hsr, hAcard, hBcard, hEcard, hVcard, by omega⟩

/-- **Section 7 Corollary 8 multiplicity counterexample on `C₃`** (`main.tex:1324`):
for `C₃` (`n = 3, m = 3, d = 2`), `2(m - n) = 0 ≠ 3 = 2m - n`, and `0` genuinely has
multiplicity `3` in `(regularUniformCRWMatrix (cycleGraph 3) 2 ℂ).charpoly.roots`. -/
theorem counterexample_cor8_mult_cycle3 :
    let G := SimpleGraph.cycleGraph 3
    G.IsRegularOfDegree 2 ∧
      2 * (G.edgeFinset.card - Fintype.card (Fin 3)) = 0 ∧
      2 * G.edgeFinset.card - Fintype.card (Fin 3) = 3 ∧
      2 * (G.edgeFinset.card - Fintype.card (Fin 3)) ≠
        2 * G.edgeFinset.card - Fintype.card (Fin 3) ∧
      Multiset.count (0 : ℂ) (regularUniformCRWMatrix G 2 ℂ).charpoly.roots = 3 := by
  intro G
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hV : Fintype.card (Fin 3) = 3 := by decide
  have hE : G.edgeFinset.card = 3 := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hdeg : (∑ v : Fin 3, G.degree v) = 6 := by
      rw [Finset.sum_congr rfl fun v _ ↦ hreg v]; decide
    omega
  have h01 : 2 * (G.edgeFinset.card - Fintype.card (Fin 3)) = 0 := by omega
  have h02 : 2 * G.edgeFinset.card - Fintype.card (Fin 3) = 3 := by omega
  have hdetA : ((0 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - G.adjMatrix ℂ).det ≠ 0 := by
    rw [Matrix.det_fin_three]
    have h00 : ¬ G.Adj 0 0 := by decide
    have h01 : G.Adj 0 1 := by decide
    have h02 : G.Adj 0 2 := by decide
    have h10 : G.Adj 1 0 := by decide
    have h11 : ¬ G.Adj 1 1 := by decide
    have h12 : G.Adj 1 2 := by decide
    have h20 : G.Adj 2 0 := by decide
    have h21 : G.Adj 2 1 := by decide
    have h22 : ¬ G.Adj 2 2 := by decide
    simp only [Matrix.sub_apply, zero_smul, Matrix.zero_apply, zero_sub,
      SimpleGraph.adjMatrix_apply, h00, h01, h02, h10, h11, h12, h20, h21, h22, ↓reduceIte]
    norm_num
  have h0_not_mem : (0 : ℂ) ∉
      ((G.adjMatrix ℂ).charpoly.roots.map fun μ ↦ μ / ((2 : ℕ) : ℂ)) := by
    intro hmem
    rcases Multiset.mem_map.mp hmem with ⟨μ, hμ, hdiv⟩
    have hμ0 : μ = 0 := by
      have : μ / ((2 : ℕ) : ℂ) * 2 = 0 * 2 := congrArg (· * 2) hdiv
      simpa using this
    subst hμ0
    have hev : (G.adjMatrix ℂ).charpoly.eval 0 = 0 := (Polynomial.mem_roots
      (Matrix.charpoly_monic _).ne_zero).mp hμ
    rw [Matrix.eval_charpoly] at hev
    have hscalar : Matrix.scalar (Fin 3) (0 : ℂ) - G.adjMatrix ℂ =
        (0 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - G.adjMatrix ℂ := by
      ext i j; simp
    rw [hscalar] at hev
    exact hdetA hev
  have hcnt : Multiset.count (0 : ℂ) (regularUniformCRWMatrix G 2 ℂ).charpoly.roots = 3 := by
    rw [cor_regular_uniformCRW_charpoly_roots G hreg (by decide), Multiset.count_add,
      Multiset.count_eq_zero_of_notMem h0_not_mem, zero_add, h02, Multiset.count_replicate_self]
  exact ⟨hreg, h01, h02, by omega, hcnt⟩

/-- **Section 7 proof algebra typos** (`main.tex:1150, 1173, 1177`): explicit `[0, 1]` stochastic
parameters `a = 1/3, b = 1/4, c = 2/3, d = 3/4` (`a + c = 1, b + d = 1`) show that
`(a - c)(d - b)`, `c + bd - 2ad`, and `ab + cd - 2ad` all differ from the true values
`(b - a)(c - d)` and `ac + bd - 2ad` used in the proof of Theorem 7. -/
theorem counterexample_sec7_proof_algebra_typos :
    let a : ℚ := 1 / 3
    let b : ℚ := 1 / 4
    let c : ℚ := 2 / 3
    let d : ℚ := 3 / 4
    0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧ 0 ≤ c ∧ c ≤ 1 ∧ 0 ≤ d ∧ d ≤ 1 ∧
      a + c = 1 ∧ b + d = 1 ∧
      (a - c) * (d - b) ≠ (b - a) * (c - d) ∧
      c + b * d - 2 * a * d ≠ a * c + b * d - 2 * a * d ∧
      a * b + c * d - 2 * a * d ≠ a * c + b * d - 2 * a * d := by
  norm_num

end Counterexamples

/-! ### 3. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section Witnesses

/-- **Joint-hypothesis witness for Theorems 1–4 & Corollary 1 on `K₃`**: `K₃` is connected with
positive vertex degrees (`deg = 2`), satisfies `|V| ≤ |E|` (`3 ≤ 3`), and instantiates
`thm_ihara_bass_det`, `thm_ihara_euler_product`, `thm_weightedZeta_det`, `thm_konno_sato`,
`cor_emms_hancock_severini_wilson_spec`, and `thm_groverCRW_det`. -/
theorem witness_thm1_thm2_thm3_thm4_K3 :
    let G := (⊤ : SimpleGraph (Fin 3))
    G.Connected ∧ (∀ v : Fin 3, 0 < G.degree v) ∧
      Fintype.card (Fin 3) ≤ G.edgeFinset.card ∧
      (∀ u : ℂ, ((1 : Matrix G.Dart G.Dart ℂ) - u • edgeMatrix G).det =
        (1 - u ^ 2) ^ (G.edgeFinset.card - Fintype.card (Fin 3)) *
          ((1 : Matrix (Fin 3) (Fin 3) ℂ) - u • G.adjMatrix ℂ +
            u ^ 2 • (degMatrix G ℂ - 1)).det) ∧
      HasProd (fun c : PrimeReducedCycleClass G ↦ (1 - (1 / 12 : ℂ) ^ c.1.length)⁻¹)
        ((1 : Matrix G.Dart G.Dart ℂ) - (1 / 12 : ℂ) • edgeMatrix G).det⁻¹ ∧
      (1 - (1 / 2 : ℂ) • weightedZetaMatrix G (groverCRWTau G ℂ) (groverCRWMu G ℂ)).det =
        edgeSymmProd G (fun e ↦ 1 - (1 / 2 : ℂ) ^ 2 * groverCRWMu G ℂ e *
          groverCRWMu G ℂ e.symm) *
          (1 - (1 / 2 : ℂ) • weightedZetaAdjMatrix G (groverCRWTau G ℂ) (groverCRWMu G ℂ) (1 / 2) +
            (1 / 2 : ℂ) ^ 2 • weightedZetaDegMatrix G (groverCRWTau G ℂ) (groverCRWMu G ℂ)
              (1 / 2)).det ∧
      (∀ lam : ℂ, (lam • (1 : Matrix G.Dart G.Dart ℂ) - G.groverMatrix).det =
        (lam ^ 2 - 1) ^ (G.edgeFinset.card - Fintype.card (Fin 3)) *
          ((lam ^ 2 + 1) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (2 * lam) • srwMatrix G ℂ).det) ∧
      (∀ lam : ℂ, lam ∈ G.groverMatrix.charpoly.roots ↔
        (∃ lamT ∈ (srwMatrix G ℝ).charpoly.roots,
          lam = (lamT : ℂ) + Complex.I * Real.sqrt (1 - lamT ^ 2) ∨
          lam = (lamT : ℂ) - Complex.I * Real.sqrt (1 - lamT ^ 2)) ∨
        (Fintype.card (Fin 3) < G.edgeFinset.card ∧ (lam = 1 ∨ lam = -1))) ∧
      (1 - (1 / 2 : ℂ) • groverCRWMatrix G ℂ).det =
        edgeSymmProd G (fun e ↦ 1 - (1 / 2 : ℂ) ^ 2 * (4 / (G.degree e.fst : ℂ) - 1) *
          (4 / (G.degree e.snd : ℂ) - 1)) *
          (1 - (1 / 2 : ℂ) • crwAdjMatrix G ℂ (1 / 2) +
            (1 / 2 : ℂ) ^ 2 • crwDegMatrix G ℂ (1 / 2)).det := by
  intro G
  have hconn : G.Connected := ⟨fun u v ↦ by
    by_cases h : u = v
    · subst h; rfl
    · exact SimpleGraph.Adj.reachable h⟩
  have hdeg : ∀ v : Fin 3, 0 < G.degree v := fun v ↦ by fin_cases v <;> decide
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hcard : Fintype.card (Fin 3) ≤ G.edgeFinset.card := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  have hD : Fintype.card G.Dart = 6 := by
    rw [G.dart_card_eq_twice_card_edges, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have hsmall : ‖(1 / 12 : ℂ)‖ * (Fintype.card G.Dart : ℝ) < 1 := by
    rw [hD]; norm_num
  have hmu : ∀ e : G.Dart, 1 - (1 / 2 : ℂ) ^ 2 * groverCRWMu G ℂ e *
      groverCRWMu G ℂ e.symm ≠ 0 := fun e ↦ by
    simp only [groverCRWMu_apply, hreg e.fst, hreg e.symm.fst]
    norm_num
  have hcrw : ∀ e : G.Dart, 1 - (1 / 2 : ℂ) ^ 2 * (4 / (G.degree e.fst : ℂ) - 1) *
      (4 / (G.degree e.snd : ℂ) - 1) ≠ 0 := fun e ↦ by
    simp only [hreg e.fst, hreg e.snd]
    norm_num
  exact ⟨hconn, hdeg, hcard,
    fun u ↦ thm_ihara_bass_det G u hcard,
    thm_ihara_euler_product G hsmall,
    thm_weightedZeta_det G (groverCRWTau G ℂ) (groverCRWMu G ℂ) (1 / 2) hmu,
    fun lam ↦ (thm_konno_sato G hdeg hcard lam).1,
    fun lam ↦ cor_emms_hancock_severini_wilson_spec G hdeg hcard lam,
    thm_groverCRW_det G ℂ (1 / 2) hcrw⟩

/-- **Joint-hypothesis witness for Section 5 (Theorem 5, Corollaries 2–3, `d = 4` SRW, and local
Hadamard coin) on `K₅`**: `K₅` is connected and `4`-regular (`2 ≤ 4`), instantiating all Section 5
formulas together with `P = Uᵀ` and `IsNormalizedHadamard (localGroverCoin 4)`. -/
theorem witness_regular_crw_K5 :
    let G := (⊤ : SimpleGraph (Fin 5))
    G.Connected ∧ G.IsRegularOfDegree 4 ∧ 2 ≤ 4 ∧
      Fintype.card (Fin 5) ≤ G.edgeFinset.card ∧
      groverCRWMatrix G ℝ = (regularUniformCRWMatrix G 4 ℝ)ᵀ ∧
      IsNormalizedHadamard (localGroverCoin 4) ∧
      (∀ u : ℂ, (1 - u • groverCRWMatrix G ℂ).det =
        ((4 : ℂ) ^ 2 - u ^ 2 * (4 - 4) ^ 2) ^ (G.edgeFinset.card - Fintype.card (Fin 5)) /
          (4 : ℂ) ^ (2 * G.edgeFinset.card) *
          (((4 : ℂ) * ((4 : ℂ) + (4 - 4) * u ^ 2)) • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
            (4 * u) • G.adjMatrix ℂ).det) ∧
      (∀ lam : ℂ, (lam • (1 : Matrix G.Dart G.Dart ℂ) - groverCRWMatrix G ℂ).det =
        ((4 : ℂ) ^ 2 * lam ^ 2 - (4 - 4) ^ 2) ^ (G.edgeFinset.card - Fintype.card (Fin 5)) /
          (4 : ℂ) ^ (2 * G.edgeFinset.card) *
          (((4 : ℂ) * ((4 : ℂ) * lam ^ 2 + (4 - 4))) • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
            (4 * lam) • G.adjMatrix ℂ).det) ∧
      (∀ lam : ℂ, lam ∈ (groverCRWMatrix G ℂ).charpoly.roots ↔
        (∃ lamA ∈ (G.adjMatrix ℂ).charpoly.roots,
          lam = (2 * lamA + Complex.sqrt (4 * lamA ^ 2 - (4 : ℂ) ^ 3 * (4 - 4))) /
              (4 : ℂ) ^ 2 ∨
          lam = (2 * lamA - Complex.sqrt (4 * lamA ^ 2 - (4 : ℂ) ^ 3 * (4 - 4))) /
            (4 : ℂ) ^ 2) ∨
        (Fintype.card (Fin 5) < G.edgeFinset.card ∧
          (lam = (4 - (4 : ℂ)) / 4 ∨ lam = -((4 - (4 : ℂ)) / 4)))) := by
  intro G
  have hconn : G.Connected := ⟨fun u v ↦ by
    by_cases h : u = v
    · subst h; rfl
    · exact SimpleGraph.Adj.reachable h⟩
  have hreg : G.IsRegularOfDegree 4 := not_isNormalizedHadamard_groverMatrix_top_fin_five.1
  have hcard : Fintype.card (Fin 5) ≤ G.edgeFinset.card := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
  have h4 := groverCRWMatrix_four_regular_eq_transpose_uniform G hreg ℝ
  have hloc := (localGroverCoin_isNormalizedHadamard_iff_of_two_le (by decide : 2 ≤ 4)).mpr rfl
  exact ⟨hconn, hreg, by decide, hcard, h4, hloc,
    fun u ↦ thm_regular_crw_det G hreg (by decide) ℂ u,
    fun lam ↦ cor_regular_crw_charpoly_det G hreg (by decide) ℂ lam,
    fun lam ↦ cor_regular_crw_spec G hreg (by decide) lam⟩

/-- **Joint-hypothesis witness for Section 6 (Theorem 6 & Corollaries 4–5) on `K₂,₃`**: `K₂,₃` is
connected and `(3, 2)`-semiregular bipartite with strict inequalities `m = 2 < 3 = n` and
`ν = 5 < 6 = ε`, with explicit singular-value vector `lam = ![√6, 0]`, non-vacuously exercising all
three eigenvalue branches of Corollary 5. -/
theorem witness_semiregular_crw_K23 :
    let G := completeBipartiteGraph (Fin 2) (Fin 3)
    ∃ (_ : DecidableRel G.Adj) (A B : Finset (Fin 2 ⊕ Fin 3)) (lam : Fin A.card → ℝ),
      G.Connected ∧ IsSemiregularBipartite G A B 3 2 ∧
      A.card = 2 ∧ B.card = 3 ∧ A.card < B.card ∧
      Fintype.card (Fin 2 ⊕ Fin 3) < G.edgeFinset.card ∧
      (G.adjMatrix ℝ).charpoly.roots =
        Multiset.replicate (B.card - A.card) (0 : ℝ) +
          (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)) ∧
      (∀ u : ℂ, (1 - u • groverCRWMatrix G ℂ).det =
        (1 - u ^ 2 * (4 / (3 : ℂ) - 1) * (4 / (2 : ℂ) - 1)) ^
            (G.edgeFinset.card - Fintype.card (Fin 2 ⊕ Fin 3)) *
          (1 + u ^ 2 * (4 / (3 : ℂ) - 1)) ^ (B.card - A.card) *
          ∏ j : Fin A.card,
            ((1 + u ^ 2 * (4 / (2 : ℂ) - 1)) * (1 + u ^ 2 * (4 / (3 : ℂ) - 1)) -
              16 * ((lam j : ℂ) ^ 2 / ((3 : ℂ) ^ 2 * (2 : ℂ) ^ 2)) * u ^ 2)) ∧
      (∀ z : ℂ, z ∈ (groverCRWMatrix G ℂ).charpoly.roots ↔
        (∃ j : Fin A.card,
          z = Complex.sqrt (semiregularCRWInnerRoot 3 2 (lam j) 1) ∨
          z = -Complex.sqrt (semiregularCRWInnerRoot 3 2 (lam j) 1) ∨
          z = Complex.sqrt (semiregularCRWInnerRoot 3 2 (lam j) (-1)) ∨
          z = -Complex.sqrt (semiregularCRWInnerRoot 3 2 (lam j) (-1))) ∨
        (A.card < B.card ∧
          (z = Complex.I * Complex.sqrt (4 / (3 : ℂ) - 1) ∨
           z = -(Complex.I * Complex.sqrt (4 / (3 : ℂ) - 1)))) ∨
        (Fintype.card (Fin 2 ⊕ Fin 3) < G.edgeFinset.card ∧
          (z = Complex.sqrt ((4 / (3 : ℂ) - 1) * (4 / (2 : ℂ) - 1)) ∨
           z = -Complex.sqrt ((4 / (3 : ℂ) - 1) * (4 / (2 : ℂ) - 1))))) := by
  intro G
  let _inst : DecidableRel G.Adj := completeBipartiteDecRel (Fin 2) (Fin 3)
  let A : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.image Sum.inl
  let B : Finset (Fin 2 ⊕ Fin 3) := Finset.univ.image Sum.inr
  have hAcard : A.card = 2 := by rw [Finset.card_image_of_injective _ Sum.inl_injective]; decide
  have hBcard : B.card = 3 := by rw [Finset.card_image_of_injective _ Sum.inr_injective]; decide
  let fA : Fin 2 ≃ Fin A.card := finCongr hAcard.symm
  let lam : Fin A.card → ℝ := ![Real.sqrt 6, 0] ∘ fA.symm
  have hconn : G.Connected := ⟨fun u v ↦ by
    have h0 : ∀ a : Fin 2, ∀ b : Fin 3, G.Adj (Sum.inl a) (Sum.inr b) := fun _ _ ↦ by simp [G]
    have h1 : ∀ b : Fin 3, ∀ a : Fin 2, G.Adj (Sum.inr b) (Sum.inl a) := fun _ _ ↦ by simp [G]
    rcases u with a | b <;> rcases v with a' | b'
    · exact (h0 a 0).reachable.trans (h1 0 a').reachable
    · exact (h0 a b').reachable
    · exact (h1 b a').reachable
    · exact (h1 b 0).reachable.trans (h0 0 b').reachable⟩
  have hdeg_inl (a : Fin 2) : G.degree (Sum.inl a) = 3 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hs : G.neighborFinset (Sum.inl a) = B := by
      ext x; rcases x with a' | b' <;> simp [G, B]
    rw [hs, hBcard]
  have hdeg_inr (b : Fin 3) : G.degree (Sum.inr b) = 2 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hs : G.neighborFinset (Sum.inr b) = A := by
      ext x; rcases x with a' | b' <;> simp [G, A]
    rw [hs, hAcard]
  have hbip : G.IsBipartiteWith (A : Set (Fin 2 ⊕ Fin 3)) (B : Set (Fin 2 ⊕ Fin 3)) := by
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_coe]; decide
    · rintro (a | b) (a' | b') hadj <;> simp [G, A, B] at hadj ⊢
  have huniv_set : A ∪ B = Finset.univ := by ext (a | b) <;> simp [A, B]
  have hsr : IsSemiregularBipartite G A B 3 2 := by
    refine (isSemiregularBipartite_iff G A B 3 2).mpr ⟨hbip, huniv_set, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨a, _, rfl⟩
      exact hdeg_inl a
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
      exact hdeg_inr b
  have hEcard : G.edgeFinset.card = 6 := by
    have := hsr.card_mul_left_eq_card_edgeFinset; omega
  have hVcard : Fintype.card (Fin 2 ⊕ Fin 3) = 5 := by decide
  have hle : A.card ≤ B.card := by omega
  have hcard : Fintype.card (Fin 2 ⊕ Fin 3) ≤ G.edgeFinset.card := by omega
  let eA : A ≃ Fin 2 :=
    { toFun := fun x ↦ if x.1 = Sum.inl 0 then 0 else 1
      invFun := fun i ↦ if i = 0 then ⟨Sum.inl 0, by decide⟩ else ⟨Sum.inl 1, by decide⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        fin_cases a <;> simp
      right_inv := fun i ↦ by fin_cases i <;> simp }
  have hEE : (biadjMatrix G A B ℝ * (biadjMatrix G A B ℝ)ᵀ).reindex eA eA =
      Matrix.of ![![(3 : ℝ), 3], ![3, 3]] := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply]
    have hB0 : ∀ w : B, biadjMatrix G A B ℝ (eA.symm i) w *
        biadjMatrix G A B ℝ (eA.symm j) w = 1 := fun ⟨w, hw⟩ ↦ by
      rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
      have hadj1 : G.Adj (eA.symm i).1 (Sum.inr b) := by
        fin_cases i <;> simp [eA, G]
      have hadj2 : G.Adj (eA.symm j).1 (Sum.inr b) := by
        fin_cases j <;> simp [eA, G]
      simp [biadjMatrix_apply, hadj1, hadj2]
    rw [Finset.sum_congr rfl fun w _ ↦ hB0 w]
    fin_cases i <;> fin_cases j <;> simp [hBcard]
  have hcpEE : (biadjMatrix G A B ℝ * (biadjMatrix G A B ℝ)ᵀ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C 6) := by
    rw [← Matrix.charpoly_reindex eA, hEE]
    apply Polynomial.funext; intro t
    rw [Matrix.eval_charpoly]
    have hM : Matrix.scalar (Fin 2) t - Matrix.of ![![(3 : ℝ), 3], ![3, 3]] =
        Matrix.of ![![t - 3, -3], ![-3, t - 3]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hM, Matrix.det_fin_two_of]
    simp; ring
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hcpG : (G.adjMatrix ℝ).charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (Real.sqrt 6)) *
        (Polynomial.X - Polynomial.C (-Real.sqrt 6)) * Polynomial.X * Polynomial.X := by
    rw [bipartite_adjMatrix_charpoly_factor G hbip huniv_set hle, hBcard, hAcard,
      show 3 - 2 = 1 by rfl, pow_one, hcpEE]
    simp only [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.sub_comp, Polynomial.C_comp]
    have h6 : (Polynomial.C (6 : ℝ) : Polynomial ℝ) = Polynomial.C (Real.sqrt 6 * Real.sqrt 6) := by
      rw [← pow_two, hsq6]
    rw [h6, map_mul, map_neg]
    ring
  have hrootsG : (G.adjMatrix ℝ).charpoly.roots = {0, Real.sqrt 6, -Real.sqrt 6, 0, 0} := by
    have h01 : (Polynomial.X : Polynomial ℝ) ≠ 0 := Polynomial.X_ne_zero
    have h02 : Polynomial.X - Polynomial.C (Real.sqrt 6) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have h03 : Polynomial.X - Polynomial.C (-Real.sqrt 6) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    rw [hcpG,
      Polynomial.roots_mul
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h01 h02) h03) h01) h01),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero h01 h02) h03) h01),
      Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h01 h02) h03),
      Polynomial.roots_mul (mul_ne_zero h01 h02),
      Polynomial.roots_X, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  have huniv : (Finset.univ : Finset (Fin A.card)).val =
      (Finset.univ : Finset (Fin 2)).val.map fA := by
    have hset : (Finset.univ : Finset (Fin A.card)) =
        (Finset.univ : Finset (Fin 2)).map fA.toEmbedding := by
      ext x; simp
    rw [hset]; rfl
  have hfin2 : (Finset.univ : Finset (Fin 2)).val = {0} + {1} := by decide
  have hlam0 : lam (fA 0) = Real.sqrt 6 := by simp [lam]
  have hlam1 : lam (fA 1) = 0 := by simp [lam]
  have hBA1 : B.card - A.card = 1 := by omega
  have hspec : (G.adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (B.card - A.card) (0 : ℝ) +
        (Finset.univ.val.bind fun j : Fin A.card ↦ ({lam j, -lam j} : Multiset ℝ)) := by
    rw [hBA1, Multiset.replicate_one, hrootsG, huniv,
      Multiset.bind_map, hfin2, Multiset.add_bind, Multiset.singleton_bind,
      Multiset.singleton_bind, hlam0, hlam1]
    simp only [Multiset.insert_eq_cons, neg_zero, ← Multiset.singleton_add]
    abel
  exact ⟨inferInstance, A, B, lam, hconn, hsr, hAcard, hBcard, by omega, by omega, hspec,
    fun u ↦ thm_semiregular_crw_det G hsr (by decide) (by decide) hle hcard lam hspec u,
    fun z ↦ cor_semiregular_crw_spec G hsr (by decide) (by decide) hle hcard lam hspec z⟩

/-- **Joint-hypothesis witness for Section 7 (Theorem 7, Corollaries 6–7, and stochasticity) on
`C₅`**: `cycleGraph 5` (`3 ≤ 5`) is connected, and the non-symmetric stochastic parameters
`a = 1/3, b = 1/4, c = 2/3, d = 3/4` satisfy `[0, 1]` bounds, `a + c = b + d = 1`, column
stochasticity, Theorem 7, Corollary 6, and Corollary 7. -/
theorem witness_cycle_secondCRW_C5 :
    let G := SimpleGraph.cycleGraph 5
    let a : ℂ := 1 / 3
    let b : ℂ := 1 / 4
    let c : ℂ := 2 / 3
    let d : ℂ := 3 / 4
    G.Connected ∧ 3 ≤ 5 ∧ a + c = 1 ∧ b + d = 1 ∧
      (∀ e f : G.Dart, 0 ≤ cycleSecondCRWMatrix 5 (1 / 3 : ℝ) (1 / 4) (2 / 3) (3 / 4) e f) ∧
      (∀ f : G.Dart, ∑ e : G.Dart, cycleSecondCRWMatrix 5 a b c d e f = 1) ∧
      (∀ lam : ℂ, (lam • (1 : Matrix G.Dart G.Dart ℂ) - cycleSecondCRWMatrix 5 a b c d).det =
        ((lam ^ 2 + (a * d - b * c)) • (1 : Matrix (Fin 5) (Fin 5) ℂ) -
          lam • cycleWeightMatrix 5 a d).det) ∧
      (cycleSecondCRWMatrix 5 a b c d).charpoly.roots =
        (cycleWeightMatrix 5 a d).charpoly.roots.bind (fun μ ↦
          {(μ + Complex.sqrt (μ ^ 2 - 4 * (a * d - b * c))) / 2,
            (μ - Complex.sqrt (μ ^ 2 - 4 * (a * d - b * c))) / 2}) ∧
      (cycleWeightMatrix 5 a d).charpoly.roots =
        (Finset.univ : Finset (Fin 5)).val.map (fun j : Fin 5 ↦
          d * Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / 5) +
            a * Complex.exp (-2 * Real.pi * Complex.I * (j : ℕ) / 5)) ∧
      (cycleWeightMatrix 5 (1 / 2 : ℂ) (1 / 2) = (1 / 2 : ℂ) • G.adjMatrix ℂ ∧
        (cycleSecondCRWMatrix 5 (1 / 2 : ℂ) (1 / 2) (1 / 2) (1 / 2)).charpoly.roots =
          ((Finset.univ : Finset (Fin 5)).val.map fun j : Fin 5 ↦
            (Real.cos (2 * Real.pi * (j : ℕ) / 5) : ℂ)) + Multiset.replicate 5 0) := by
  intro G a b c d
  have hconn : G.Connected := ⟨fun u v ↦ by
    have h01 : G.Adj 0 1 := cycleGraph_adj_succ (by decide) 0
    have h12 : G.Adj 1 2 := cycleGraph_adj_succ (by decide) 1
    have h04 : G.Adj 0 4 := by decide
    have h43 : G.Adj 4 3 := by decide
    have h0 : ∀ x : Fin 5, G.Reachable 0 x := fun x ↦ by
      fin_cases x
      · rfl
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h04.reachable.trans h43.reachable
      · exact h04.reachable
    exact (h0 u).symm.trans (h0 v)⟩
  have hac : a + c = 1 := by norm_num [a, c]
  have hbd : b + d = 1 := by norm_num [b, d]
  exact ⟨hconn, by decide, hac, hbd,
    fun e f ↦ cycleSecondCRWMatrix_nonneg (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) e f,
    fun f ↦ sum_cycleSecondCRWMatrix_col (by decide) hac hbd f,
    fun lam ↦ thm_cycle_secondCRW_charpoly (by decide) a b c d lam,
    cor_cycle_secondCRW_charpoly_roots (by decide) a b c d,
    cor_cycle_secondCRW_spec (by decide) a d,
    cor_cycle_secondCRW_unbiased_spec (by decide)⟩

end Witnesses

end Papers.arxiv_2012_09619
