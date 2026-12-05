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

public import Papers.arxiv_2011_13420.Defs
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic

/-!
# Recursive QAOA (RQAOA) for MAX-$k$-CUT

Formalization of Section 2.2 (`main.tex:484-525`) of `arXiv:2011.13420`:

- Correlation matrix `rqaoaCorrelation` (`M_{i,j}(b) = ⟨ψ | Π_{i,j}(b) | ψ⟩`), its bounds
  `0 ≤ M_{i,j}(b) ≤ 1`, and support characterization
  `M_{i,j}(b) = 1 ↔ ∀ x, ψ x ≠ 0 → x j = x i + b`.
- Projector contraction identity `Π_{i,j}(b) Π_{j,h}(a - b) = Π_{i,j}(b) Π_{i,h}(a)`
  (`main.tex:508`).
- Closure of the $2$-local cost-Hamiltonian family under single-variable elimination
  `x_j = x_i + b (mod k)` (`eliminateCouplings`, `eliminateConst`, `reconstructAssignment`),
  exact maximum-energy preservation (`max_costEnergy_eliminate`), and operator subspace identity.
- First-step $S_k$-symmetry of `M_{i,j}(b)` for $S_k$-invariant mixer angles on the initial
  MAX-$k$-CUT Hamiltonian (`main.tex:487`).
-/

public section

namespace Papers.arxiv_2011_13420

open Complex Matrix SimpleGraph
open scoped BigOperators Matrix

/-! ### Correlation Matrix and Projector Identities -/

/-- Correlation mean value `M_{i,j}(b) = ⟨ψ | Π_{i,j}(b) | ψ⟩` (`main.tex:495`). -/
noncomputable def rqaoaCorrelation {n k : ℕ} [NeZero k] (ψ : (Fin n → ZMod k) → ℂ)
    (i j : Fin n) (b : ZMod k) : ℝ :=
  stateExpect ψ (liftPairProj n k i j b)

/-- Explicit sum formula `M_{i,j}(b) = ∑_{x : x j = x i + b} ‖ψ x‖^2`. -/
theorem rqaoaCorrelation_eq_sum {n k : ℕ} [NeZero k] (ψ : (Fin n → ZMod k) → ℂ)
    (i j : Fin n) (b : ZMod k) :
    rqaoaCorrelation ψ i j b =
      ∑ x : Fin n → ZMod k, by classical exact if x j = x i + b then ‖ψ x‖ ^ 2 else 0 := by
  classical
  unfold rqaoaCorrelation
  rw [liftPairProj_eq_diagonal]
  have hdiag :
      (Matrix.diagonal fun x : Fin n → ZMod k ↦
        by classical exact if x j = x i + b then (1 : ℂ) else 0) =
      Matrix.diagonal fun x : Fin n → ZMod k ↦
        ((if x j = x i + b then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    ext x y
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp
  rw [hdiag, stateExpect_diagonal_ofReal]
  congr 1; ext x
  split_ifs <;> ring

/-- `0 ≤ M_{i,j}(b)` (`main.tex:497`). -/
theorem rqaoaCorrelation_nonneg {n k : ℕ} [NeZero k] (ψ : (Fin n → ZMod k) → ℂ)
    (i j : Fin n) (b : ZMod k) :
    0 ≤ rqaoaCorrelation ψ i j b := by
  classical
  rw [rqaoaCorrelation_eq_sum]
  refine Finset.sum_nonneg fun x _ ↦ ?_
  split_ifs <;> positivity

/-- For any unit state `⟨ψ|ψ⟩ = 1`, `M_{i,j}(b) ≤ 1` (`main.tex:497`). -/
theorem rqaoaCorrelation_le_one {n k : ℕ} [NeZero k] {ψ : (Fin n → ZMod k) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (i j : Fin n) (b : ZMod k) :
    rqaoaCorrelation ψ i j b ≤ 1 := by
  classical
  rw [rqaoaCorrelation_eq_sum]
  have hnorm : ∑ x : Fin n → ZMod k, ‖ψ x‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hψ
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    congr 1; ext x
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [← hnorm]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  split_ifs
  · exact le_rfl
  · positivity

/-- Support characterization: a normalized state `ψ` has `M_{i,j}(b) = 1` iff every basis
vector `|x⟩` in its support satisfies `x j = x i + b (mod k)` (`main.tex:505-506`). -/
theorem rqaoaCorrelation_eq_one_iff {n k : ℕ} [NeZero k] {ψ : (Fin n → ZMod k) → ℂ}
    (hψ : star ψ ⬝ᵥ ψ = 1) (i j : Fin n) (b : ZMod k) :
    rqaoaCorrelation ψ i j b = 1 ↔ ∀ x : Fin n → ZMod k, ψ x ≠ 0 → x j = x i + b := by
  classical
  rw [rqaoaCorrelation_eq_sum]
  have hnorm : ∑ x : Fin n → ZMod k, ‖ψ x‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hψ
    simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at hre
    rw [← hre]
    congr 1; ext x
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hdiff :
      (1 : ℝ) - (∑ x : Fin n → ZMod k, if x j = x i + b then ‖ψ x‖ ^ 2 else 0) =
        ∑ x : Fin n → ZMod k, if x j ≠ x i + b then ‖ψ x‖ ^ 2 else 0 := by
    rw [← hnorm, ← Finset.sum_sub_distrib]
    congr 1; ext x
    by_cases h : x j = x i + b <;> simp [h]
  constructor
  · intro h1 x hx
    have hsum0 : (∑ y : Fin n → ZMod k, if y j ≠ y i + b then ‖ψ y‖ ^ 2 else 0) = 0 := by
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ ↦ by split_ifs <;> positivity)).mp
      hsum0 x (Finset.mem_univ x)
    by_contra hne
    split_ifs at hzero with hne'
    · exact hx (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
    · exact absurd hne hne'
  · intro hsupp
    have hsum0 : (∑ y : Fin n → ZMod k, if y j ≠ y i + b then ‖ψ y‖ ^ 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      split_ifs with hne
      · have hy0 : ψ y = 0 := by_contra fun hy ↦ hne (hsupp y hy)
        simp [hy0]
      · rfl
    linarith

/-- Projector contraction identity `\Pi_{i,j}(b) \Pi_{j,h}(a - b) = \Pi_{i,j}(b) \Pi_{i,h}(a)`
used to eliminate variable `x_i` (`main.tex:508`). -/
theorem liftPairProj_mul_eq {n k : ℕ} [NeZero k] (i j h : Fin n) (a b : ZMod k) :
    liftPairProj n k i j b * liftPairProj n k j h (a - b) =
      liftPairProj n k i j b * liftPairProj n k i h a := by
  classical
  rw [liftPairProj_eq_diagonal, liftPairProj_eq_diagonal, liftPairProj_eq_diagonal]
  ext x y
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    by_cases hij : x j = x i + b
    · have hiff : (x h = x j + (a - b)) ↔ (x h = x i + a) := by
        rw [hij]; constructor <;> intro h1 <;> rw [h1] <;> ring
      split_ifs <;> simp_all
    · simp [hij]
  · simp [hxy]

/-! ### Variable Elimination and Closure of the Cost-Hamiltonian Family -/

/-- Index of `j` in `Fin n` after deleting `i` (`i ≠ j`). -/
def dropIndex {n : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j) : Fin n :=
  if h : j.1 < i.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩

/-- `i.succAbove (dropIndex i j hij) = j`. -/
theorem succAbove_dropIndex {n : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j) :
    i.succAbove (dropIndex i j hij) = j := by
  unfold dropIndex
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt]
    · ext; rfl
    · exact Fin.lt_def.mpr h
  · rw [Fin.succAbove_of_le_castSucc]
    · ext; simp only [Fin.val_succ]; omega
    · refine Fin.le_def.mpr ?_
      have hne : i.1 ≠ j.1 := fun heq ↦ hij (Fin.ext heq)
      simp only [Fin.val_castSucc]
      omega

/-- `dropIndex i (i.succAbove w) _ = w`. -/
theorem dropIndex_succAbove {n : ℕ} (i : Fin (n + 1)) (w : Fin n)
    (h : i ≠ i.succAbove w) :
    dropIndex i (i.succAbove w) h = w :=
  i.succAbove_right_injective (succAbove_dropIndex i (i.succAbove w) h)

/-- Reconstruct an assignment on `Fin (n + 1)` satisfying `x j = x i + b` from a reduced
assignment `y : Fin n → ZMod k` on the remaining `n` vertices (`eq:xjxiconstraint`,
`main.tex:502, 519`). -/
def reconstructAssignment {n k : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j) (b : ZMod k)
    (y : Fin n → ZMod k) : Fin (n + 1) → ZMod k :=
  fun v ↦ if hv : v = i then y (dropIndex i j hij) - b else y (dropIndex i v (Ne.symm hv))

/-- The reconstructed assignment satisfies `x (i.succAbove w) = y w`. -/
theorem reconstructAssignment_succAbove {n k : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j)
    (b : ZMod k) (y : Fin n → ZMod k) (w : Fin n) :
    reconstructAssignment i j hij b y (i.succAbove w) = y w := by
  unfold reconstructAssignment
  have hne : i.succAbove w ≠ i := Fin.succAbove_ne i w
  simp only [hne, ↓reduceDIte, dropIndex_succAbove]

/-- The reconstructed assignment satisfies `x i = y (dropIndex i j hij) - b`. -/
theorem reconstructAssignment_self {n k : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j)
    (b : ZMod k) (y : Fin n → ZMod k) :
    reconstructAssignment i j hij b y i = y (dropIndex i j hij) - b := by
  simp [reconstructAssignment]

/-- The reconstructed assignment satisfies the RQAOA constraint `x j = x i + b`
(`eq:xjxiconstraint`, `main.tex:502`). -/
theorem reconstructAssignment_constraint {n k : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j)
    (b : ZMod k) (y : Fin n → ZMod k) :
    reconstructAssignment i j hij b y j = reconstructAssignment i j hij b y i + b := by
  have hj : reconstructAssignment i j hij b y j = y (dropIndex i j hij) := by
    unfold reconstructAssignment
    simp [hij.symm]
  rw [hj, reconstructAssignment_self]
  ring

/-- Any assignment satisfying `x j = x i + b` is uniquely reconstructed from its restriction
`x ∘ i.succAbove`. -/
theorem reconstructAssignment_comp_succAbove {n k : ℕ} (i j : Fin (n + 1)) (hij : i ≠ j)
    (b : ZMod k) {x : Fin (n + 1) → ZMod k} (hx : x j = x i + b) :
    reconstructAssignment i j hij b (fun w ↦ x (i.succAbove w)) = x := by
  ext v
  by_cases hv : v = i
  · subst hv
    rw [reconstructAssignment_self, succAbove_dropIndex, hx]
    ring
  · have h := succAbove_dropIndex i v (Ne.symm hv)
    conv_lhs => rw [← h]
    rw [reconstructAssignment_succAbove, h]

/-- Additive constant produced when eliminating variable `x_i` under `x_j = x_i + b`
(`main.tex:510`). -/
def eliminateConst {n k : ℕ} (J : Fin (n + 1) → Fin (n + 1) → ZMod k → ℝ)
    (i j : Fin (n + 1)) (b : ZMod k) : ℝ :=
  if i < j then J i j b else if j < i then J j i (-b) else 0

/-- Symmetrized pair coupling `J_sym(u, v, c)` reading the upper-triangular entry of `J`. -/
private def symCoupling {m k : ℕ} (J : Fin m → Fin m → ZMod k → ℝ)
    (u v : Fin m) (c : ZMod k) : ℝ :=
  if u < v then J u v c else if v < u then J v u (-c) else 0

/-- Reduced $2$-local couplings `J'` on `Fin n` obtained by substituting `x_i = x_j - b`
into `costHamiltonian J` (`main.tex:510`). -/
def eliminateCouplings {n k : ℕ} (J : Fin (n + 1) → Fin (n + 1) → ZMod k → ℝ)
    (i j : Fin (n + 1)) (hij : i ≠ j) (b : ZMod k) :
    Fin n → Fin n → ZMod k → ℝ :=
  let j' := dropIndex i j hij
  fun u v c ↦
    J (i.succAbove u) (i.succAbove v) c +
    (if u = j' then symCoupling J i (i.succAbove v) (c + b) else 0) +
    (if v = j' then symCoupling J i (i.succAbove u) (-c + b) else 0)

/-- Exact energy identity: eliminating `x_i` via `x_j = x_i + b` reduces `costEnergy J`
to `eliminateConst + costEnergy (eliminateCouplings J i j hij b)` (`main.tex:510-512`). -/
theorem costEnergy_reconstructAssignment {n k : ℕ}
    (J : Fin (n + 1) → Fin (n + 1) → ZMod k → ℝ) (i j : Fin (n + 1)) (hij : i ≠ j)
    (b : ZMod k) (y : Fin n → ZMod k) :
    costEnergy J (reconstructAssignment i j hij b y) =
      eliminateConst J i j b + costEnergy (eliminateCouplings J i j hij b) y := by
  let x := reconstructAssignment i j hij b y
  let j' := dropIndex i j hij
  have hx_i : x i = y j' - b := reconstructAssignment_self i j hij b y
  have hx_s : ∀ w : Fin n, x (i.succAbove w) = y w :=
    reconstructAssignment_succAbove i j hij b y
  -- Split double sum over Fin (n+1) into pairs with neither = i, one = i, or both = i.
  have hsplit : ∀ f : Fin (n + 1) → ℝ,
      (∑ u : Fin (n + 1), f u) = f i + ∑ w : Fin n, f (i.succAbove w) :=
    fun f ↦ Fin.sum_univ_succAbove f i
  rw [costEnergy_eq_sum, costEnergy_eq_sum]
  rw [hsplit]
  simp_rw [hsplit]
  have hdiag : (if i < i then J i i (x i - x i) else 0) = 0 := by simp
  rw [hdiag, zero_add]
  have hsum_add :
      (∑ w : Fin n,
          ((if i.succAbove w < i then J (i.succAbove w) i (x i - x (i.succAbove w)) else 0) +
            ∑ w' : Fin n,
              if i.succAbove w < i.succAbove w' then
                J (i.succAbove w) (i.succAbove w') (x (i.succAbove w') - x (i.succAbove w))
              else 0)) =
        (∑ w : Fin n,
          if i.succAbove w < i then J (i.succAbove w) i (x i - x (i.succAbove w)) else 0) +
        (∑ w : Fin n, ∑ w' : Fin n,
          if w < w' then J (i.succAbove w) (i.succAbove w') (y w' - y w) else 0) := by
    rw [Finset.sum_add_distrib]
    congr 1; congr 1; ext w; congr 1; ext w'
    have hlt : (i.succAbove w < i.succAbove w') ↔ (w < w') :=
      i.succAboveOrderEmb.lt_iff_lt
    simp [hlt, hx_s]
  rw [hsum_add]
  -- Combine the `i`-incident terms into `symCoupling J i (i.succAbove w) (y w - (y j' - b))`
  have hinc :
      (∑ w : Fin n,
        if i < i.succAbove w then J i (i.succAbove w) (x (i.succAbove w) - x i) else 0) +
      (∑ w : Fin n,
        if i.succAbove w < i then J (i.succAbove w) i (x i - x (i.succAbove w)) else 0) =
        ∑ w : Fin n, symCoupling J i (i.succAbove w) (y w - y j' + b) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext w
    have hne : i ≠ i.succAbove w := (Fin.succAbove_ne i w).symm
    have hdiff1 : x (i.succAbove w) - x i = y w - y j' + b := by rw [hx_s, hx_i]; ring
    have hdiff2 : x i - x (i.succAbove w) = -(y w - y j' + b) := by rw [hx_s, hx_i]; ring
    unfold symCoupling
    rcases lt_trichotomy i (i.succAbove w) with h1 | h2 | h3
    · have hnot : ¬ i.succAbove w < i := not_lt.mpr h1.le
      simp [h1, hnot, hdiff1]
    · exact absurd h2 hne
    · have hnot : ¬ i < i.succAbove w := not_lt.mpr h3.le
      simp [h3, hnot, hdiff2]
  -- Pull out `w = j'` (which gives `eliminateConst`) and distribute `w ≠ j'` into `u < v`
  have hinc_split :
      (∑ w : Fin n, symCoupling J i (i.succAbove w) (y w - y j' + b)) =
        eliminateConst J i j b +
        (∑ u : Fin n, ∑ v : Fin n,
          if u < v then
            (if u = j' then symCoupling J i (i.succAbove v) (y v - y u + b) else 0) +
            (if v = j' then symCoupling J i (i.succAbove u) (-(y v - y u) + b) else 0)
          else 0) := by
    have hj' : symCoupling J i (i.succAbove j') (y j' - y j' + b) = eliminateConst J i j b := by
      rw [succAbove_dropIndex i j hij]
      have h0 : y j' - y j' + b = b := by ring
      rw [h0]
      rfl
    have hsum_gt :
        (∑ u : Fin n, ∑ v : Fin n,
          if u < v then if u = j' then symCoupling J i (i.succAbove v) (y v - y u + b) else 0
          else 0) =
        ∑ w : Fin n, if j' < w then symCoupling J i (i.succAbove w) (y w - y j' + b) else 0 := by
      rw [Finset.sum_eq_single j']
      · congr 1; ext w
        split_ifs <;> simp_all
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs <;> simp_all
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_lt :
        (∑ u : Fin n, ∑ v : Fin n,
          if u < v then
            if v = j' then symCoupling J i (i.succAbove u) (-(y v - y u) + b) else 0
          else 0) =
        ∑ w : Fin n, if w < j' then symCoupling J i (i.succAbove w) (y w - y j' + b) else 0 := by
      congr 1; ext u
      rw [Finset.sum_eq_single j']
      · by_cases hu : u < j'
        · simp [hu]
        · simp [hu]
      · intro v _ hv
        split_ifs <;> simp_all
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsum_both :
        (∑ u : Fin n, ∑ v : Fin n,
          if u < v then
            (if u = j' then symCoupling J i (i.succAbove v) (y v - y u + b) else 0) +
            (if v = j' then symCoupling J i (i.succAbove u) (-(y v - y u) + b) else 0)
          else 0) =
        (∑ w : Fin n, if j' < w then symCoupling J i (i.succAbove w) (y w - y j' + b) else 0) +
        (∑ w : Fin n, if w < j' then symCoupling J i (i.succAbove w) (y w - y j' + b) else 0) := by
      rw [← hsum_gt, ← hsum_lt, ← Finset.sum_add_distrib]
      congr 1; ext u
      rw [← Finset.sum_add_distrib]
      congr 1; ext v
      split_ifs <;> ring
    rw [hsum_both, ← hj']
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j')]
    congr 1
    rw [← Finset.sum_add_distrib]
    have h0 : (∑ w ∈ Finset.univ.erase j', symCoupling J i (i.succAbove w) (y w - y j' + b)) =
        ∑ w : Fin n,
          if w ≠ j' then symCoupling J i (i.succAbove w) (y w - y j' + b) else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext w; simp [Finset.mem_erase]
    rw [h0]
    congr 1; ext w
    rcases lt_trichotomy w j' with hlt | rfl | hgt
    · have hne : w ≠ j' := ne_of_lt hlt
      have hnot : ¬ j' < w := not_lt.mpr hlt.le
      simp [hne, hlt, hnot]
    · simp
    · have hne : w ≠ j' := ne_of_gt hgt
      have hnot : ¬ w < j' := not_lt.mpr hgt.le
      simp [hne, hgt, hnot]
  have hfinal :
      (∑ u : Fin n, ∑ v : Fin n,
        if u < v then eliminateCouplings J i j hij b u v (y v - y u) else 0) =
      (∑ u : Fin n, ∑ v : Fin n,
        if u < v then J (i.succAbove u) (i.succAbove v) (y v - y u) else 0) +
      (∑ u : Fin n, ∑ v : Fin n,
        if u < v then
          (if u = j' then symCoupling J i (i.succAbove v) (y v - y u + b) else 0) +
          (if v = j' then symCoupling J i (i.succAbove u) (-(y v - y u) + b) else 0)
        else 0) := by
    rw [← Finset.sum_add_distrib]
    congr 1; ext u
    rw [← Finset.sum_add_distrib]
    congr 1; ext v
    unfold eliminateCouplings
    dsimp only [j']
    split_ifs <;> ring
  rw [hfinal]
  linarith

/-- Maximum energy preservation under single-variable elimination (`main.tex:512-513`):
the maximum of `eliminateConst + costEnergy J'` over `y : Fin n → ZMod k` equals the
maximum of `costEnergy J` over all assignments `x : Fin (n + 1) → ZMod k` satisfying
the constraint `x j = x i + b`. -/
theorem max_costEnergy_eliminate {n k : ℕ}
    (J : Fin (n + 1) → Fin (n + 1) → ZMod k → ℝ) (i j : Fin (n + 1)) (hij : i ≠ j)
    (b : ZMod k) :
    (⨆ y : Fin n → ZMod k,
        eliminateConst J i j b + costEnergy (eliminateCouplings J i j hij b) y) =
      ⨆ x : { x : Fin (n + 1) → ZMod k // x j = x i + b }, costEnergy J x.1 := by
  let e : (Fin n → ZMod k) ≃ { x : Fin (n + 1) → ZMod k // x j = x i + b } :=
    { toFun := fun y ↦ ⟨reconstructAssignment i j hij b y,
        reconstructAssignment_constraint i j hij b y⟩
      invFun := fun x ↦ fun w ↦ x.1 (i.succAbove w)
      left_inv := fun y ↦ by
        ext w; exact reconstructAssignment_succAbove i j hij b y w
      right_inv := fun x ↦ by
        ext v
        exact congrFun (reconstructAssignment_comp_succAbove i j hij b x.2) v }
  rw [← Equiv.iSup_comp e]
  congr 1; ext y
  exact (costEnergy_reconstructAssignment J i j hij b y).symm

/-- Operator-level subspace reduction: multiplying `costHamiltonian J` by the constraint
projector `\Pi_{i,j}(b)` equals `\Pi_{i,j}(b)` times `eliminateConst • 1` plus the reduced
Hamiltonian lifted trivially on qudit `i` (`main.tex:510-513`). -/
theorem liftPairProj_mul_costHamiltonian_eq_reduced {n k : ℕ} [NeZero k]
    (J : Fin (n + 1) → Fin (n + 1) → ZMod k → ℝ) (i j : Fin (n + 1)) (hij : i ≠ j)
    (b : ZMod k) :
    liftPairProj (n + 1) k i j b * costHamiltonian J =
      liftPairProj (n + 1) k i j b *
        Matrix.diagonal (fun x : Fin (n + 1) → ZMod k ↦
          ((eliminateConst J i j b +
            costEnergy (eliminateCouplings J i j hij b) (fun w ↦ x (i.succAbove w)) : ℝ) : ℂ)) := by
  classical
  rw [costHamiltonian_eq_diagonal, liftPairProj_eq_diagonal]
  ext x y
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    by_cases hcon : x j = x i + b
    · simp only [hcon, ↓reduceIte, one_mul]
      have hrec := reconstructAssignment_comp_succAbove i j hij b hcon
      have hen := costEnergy_reconstructAssignment J i j hij b (fun w ↦ x (i.succAbove w))
      rw [hrec] at hen
      exact_mod_cast hen
    · simp [hcon]
  · simp [hxy]

/-! ### First-Step Correlation Symmetry for MAX-$k$-CUT -/

/-- When the mixer phases are equal on all nonzero $X$-eigenstates (`S_k`-symmetric mixer),
`mixerB k β` commutes with every color permutation `σ : Equiv.Perm (ZMod k)` (`main.tex:487`). -/
theorem mixerB_perm_invariant {k : ℕ} [NeZero k] {β : ZMod k → ℝ}
    (hβ : ∀ a₁ a₂ : ZMod k, a₁ ≠ 0 → a₂ ≠ 0 → β a₁ = β a₂)
    (σ : Equiv.Perm (ZMod k)) (r c : ZMod k) :
    mixerB k β (σ r) (σ c) = mixerB k β r c := by
  classical
  by_cases hk1 : k = 1
  · subst hk1
    have hr : σ r = r := Subsingleton.elim _ _
    have hc : σ c = c := Subsingleton.elim _ _
    rw [hr, hc]
  have h1ne : (1 : ZMod k) ≠ 0 := by
    have : Fact (1 < k) := ⟨by have := NeZero.pos k; omega⟩
    exact one_ne_zero
  let c₁ : ℂ := Complex.exp (I * (β 1 : ℂ))
  let c₀ : ℂ := Complex.exp (I * (β 0 : ℂ))
  have hform : ∀ x y : ZMod k,
      mixerB k β x y =
        (c₀ - c₁) * (plusVec k x * star (plusVec k y)) +
        c₁ * (if x = y then 1 else 0) := by
    intro x y
    rw [mixerB_apply]
    have hsplit :
        (∑ a : ZMod k, Complex.exp (I * (β a : ℂ)) * (phiVec k a x * star (phiVec k a y))) =
          c₀ * (phiVec k 0 x * star (phiVec k 0 y)) +
          ∑ a ∈ Finset.univ.erase (0 : ZMod k),
            c₁ * (phiVec k a x * star (phiVec k a y)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod k))]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      rw [hβ a 1 ha0 h1ne]
    have hcomp :
        (∑ a ∈ Finset.univ.erase (0 : ZMod k), phiVec k a x * star (phiVec k a y)) =
          (if x = y then (1 : ℂ) else 0) - phiVec k 0 x * star (phiVec k 0 y) := by
      have htot := congrArg (fun M : Matrix (ZMod k) (ZMod k) ℂ ↦ M x y) (sum_outer_phiVec (k := k))
      simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply] at htot
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod k))] at htot
      linear_combination htot
    rw [hsplit, ← Finset.mul_sum, hcomp, phiVec_zero]
    ring
  rw [hform (σ r) (σ c), hform r c]
  have hplus : ∀ x : ZMod k, plusVec k (σ x) = plusVec k x := fun x ↦ by
    rw [plusVec_apply, plusVec_apply]
  simp [hplus, σ.injective.eq_iff]

/-- Under an $S_k$-symmetric mixer, the level-$p$ MAX-$k$-CUT QAOA state is invariant under
simultaneous color permutations `x ↦ σ ∘ x` (`main.tex:487`). -/
theorem qaoaState_maxKCut_perm_invariant {p n k : ℕ} [NeZero k]
    (G : SimpleGraph (Fin n)) {β : Fin p → ZMod k → ℝ}
    (hβ : ∀ t (a₁ a₂ : ZMod k), a₁ ≠ 0 → a₂ ≠ 0 → β t a₁ = β t a₂)
    (γ : Fin p → ℝ) (σ : Equiv.Perm (ZMod k)) (x : Fin n → ZMod k) :
    qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ (σ ∘ x) =
      qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ x := by
  have hU : ∀ (q : ℕ) (β' : Fin q → ZMod k → ℝ)
      (hβ' : ∀ t (a₁ a₂ : ZMod k), a₁ ≠ 0 → a₂ ≠ 0 → β' t a₁ = β' t a₂)
      (γ' : Fin q → ℝ) (u v : Fin n → ZMod k),
      qaoaUnitary q n k (costEnergy (maxKCutCouplings G k)) β' γ' (σ ∘ u) (σ ∘ v) =
        qaoaUnitary q n k (costEnergy (maxKCutCouplings G k)) β' γ' u v := by
    intro q
    induction q with
    | zero =>
      intro _ _ _ u v
      classical
      rw [qaoaUnitary_zero]
      simp only [Matrix.one_apply]
      have hiff : (σ ∘ u = σ ∘ v) ↔ (u = v) := by
        constructor
        · intro h; ext w; exact σ.injective (congrFun h w)
        · intro h; rw [h]
      simp [hiff]
    | succ q' ih =>
      intro β' hβ' γ' u v
      rw [qaoaUnitary_succ, Matrix.mul_apply, Matrix.mul_apply]
      let ePerm : (Fin n → ZMod k) ≃ (Fin n → ZMod k) :=
        { toFun := fun z ↦ σ ∘ z
          invFun := fun z ↦ σ.symm ∘ z
          left_inv := fun z ↦ by ext w; simp
          right_inv := fun z ↦ by ext w; simp }
      refine Fintype.sum_equiv ePerm.symm _ _ fun z ↦ ?_
      have hz : z = σ ∘ (σ.symm ∘ z) := by ext w; simp
      dsimp only [ePerm, Equiv.coe_fn_symm_mk]
      have h1 :
          (tensorPow n k (mixerB k (β' (Fin.last q'))) *
            phaseSep n k (costEnergy (maxKCutCouplings G k)) (γ' (Fin.last q')))
            (σ ∘ u) z =
          (tensorPow n k (mixerB k (β' (Fin.last q'))) *
            phaseSep n k (costEnergy (maxKCutCouplings G k)) (γ' (Fin.last q')))
            u (σ.symm ∘ z) := by
        classical
        simp only [phaseSep_eq_diagonal, Matrix.mul_diagonal, tensorPow_apply]
        have hcost :
            costEnergy (maxKCutCouplings G k) z =
              costEnergy (maxKCutCouplings G k) (σ.symm ∘ z) := by
          rw [costEnergy_maxKCutCouplings, costEnergy_maxKCutCouplings]
          congr 1
          have h2a := two_mul_kCutCost G k z
          have h2b := two_mul_kCutCost G k (σ.symm ∘ z)
          have hsum :
              (∑ a : Fin n, ∑ b : Fin n, if G.Adj a b ∧ z a ≠ z b then 1 else 0) =
              ∑ a : Fin n, ∑ b : Fin n,
                if G.Adj a b ∧ (σ.symm ∘ z) a ≠ (σ.symm ∘ z) b then 1 else 0 := by
            congr 1; ext a; congr 1; ext b
            simp [Function.comp_apply, σ.symm.injective.ne_iff]
          have h2eq : 2 * kCutCost G k z = 2 * kCutCost G k (σ.symm ∘ z) := by
            rw [h2a, h2b]; convert hsum
          omega
        rw [hcost]
        congr 1
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        have hzw : z w = σ ((σ.symm ∘ z) w) := by simp
        rw [hzw]
        exact mixerB_perm_invariant (hβ' (Fin.last q')) σ (u w) ((σ.symm ∘ z) w)
      have h2 :
          qaoaUnitary q' n k (costEnergy (maxKCutCouplings G k))
            (fun t ↦ β' t.castSucc) (fun t ↦ γ' t.castSucc) z (σ ∘ v) =
          qaoaUnitary q' n k (costEnergy (maxKCutCouplings G k))
            (fun t ↦ β' t.castSucc) (fun t ↦ γ' t.castSucc) (σ.symm ∘ z) v := by
        conv_lhs => rw [hz]
        exact ih (fun t ↦ β' t.castSucc) (fun t ↦ hβ' t.castSucc) (fun t ↦ γ' t.castSucc)
          (σ.symm ∘ z) v
      rw [h1, h2]
  rw [qaoaState_eq_mulVec]
  simp only [Matrix.mulVec, dotProduct]
  let ePerm : (Fin n → ZMod k) ≃ (Fin n → ZMod k) :=
    { toFun := fun z ↦ σ ∘ z
      invFun := fun z ↦ σ.symm ∘ z
      left_inv := fun z ↦ by ext w; simp
      right_inv := fun z ↦ by ext w; simp }
  refine Fintype.sum_equiv ePerm.symm _ _ fun y ↦ ?_
  have hy : y = σ ∘ (σ.symm ∘ y) := by ext w; simp
  have hplus : plusPowVec n k y = plusPowVec n k (σ.symm ∘ y) := by
    rw [plusPowVec_apply, plusPowVec_apply]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [plusVec_apply, plusVec_apply]
  dsimp only [ePerm, Equiv.coe_fn_symm_mk]
  conv_lhs => rw [hy]
  rw [hU p β hβ γ x (σ.symm ∘ y), ← hy, hplus]

/-- First-step correlation symmetry (`main.tex:487`): in the initial MAX-$k$-CUT QAOA state
with an $S_k$-symmetric mixer, `M_{i,j}(b)` takes the same value for all nonzero `b : ZMod k`. -/
theorem rqaoaCorrelation_maxKCut_eq_of_ne_zero {p n k : ℕ} [NeZero k]
    (G : SimpleGraph (Fin n)) {β : Fin p → ZMod k → ℝ}
    (hβ : ∀ t (a₁ a₂ : ZMod k), a₁ ≠ 0 → a₂ ≠ 0 → β t a₁ = β t a₂)
    (γ : Fin p → ℝ) (i j : Fin n) {b₁ b₂ : ZMod k} (hb₁ : b₁ ≠ 0) (hb₂ : b₂ ≠ 0) :
    rqaoaCorrelation (qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ) i j b₁ =
      rqaoaCorrelation (qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ) i j b₂ := by
  classical
  let ψ := qaoaState p n k (costEnergy (maxKCutCouplings G k)) β γ
  have hinv : ∀ (σ : Equiv.Perm (ZMod k)) (x : Fin n → ZMod k), ψ (σ ∘ x) = ψ x :=
    fun σ x ↦ qaoaState_maxKCut_perm_invariant G hβ γ σ x
  -- For any pair `(a, c)` with `a ≠ c`, the marginal weight `∑_{x_i = a, x_j = c} ‖ψ x‖^2`
  -- equals the marginal weight for `(0, 1)`.
  have hmarg : ∀ (a₁ c₁ a₂ c₂ : ZMod k), a₁ ≠ c₁ → a₂ ≠ c₂ →
      (∑ x : Fin n → ZMod k, if x i = a₁ ∧ x j = c₁ then ‖ψ x‖ ^ 2 else 0) =
      (∑ x : Fin n → ZMod k, if x i = a₂ ∧ x j = c₂ then ‖ψ x‖ ^ 2 else 0) := by
    intro a₁ c₁ a₂ c₂ h1 h2
    -- Construct a permutation σ mapping a₁ ↦ a₂ and c₁ ↦ c₂ via two swaps
    let σ₁ : Equiv.Perm (ZMod k) := Equiv.swap a₁ a₂
    let σ₂ : Equiv.Perm (ZMod k) := Equiv.swap (σ₁ c₁) c₂
    let σ : Equiv.Perm (ZMod k) := σ₂.trans σ₁ |>.symm
    -- Actually σ₁ followed by σ₂: (σ₂ ∘ σ₁) a₁ = σ₂ a₂ = a₂ (since σ₁ c₁ ≠ a₂ as c₁ ≠ a₁),
    -- and (σ₂ ∘ σ₁) c₁ = σ₂ (σ₁ c₁) = c₂.
    let τ : Equiv.Perm (ZMod k) := σ₁.trans σ₂
    have hτa : τ a₁ = a₂ := by
      change σ₂ (σ₁ a₁) = a₂
      have h1a : σ₁ a₁ = a₂ := Equiv.swap_apply_left a₁ a₂
      rw [h1a]
      have hne1 : σ₁ c₁ ≠ a₂ := by
        rw [← h1a]
        exact σ₁.injective.ne h1.symm
      exact Equiv.swap_apply_of_ne_of_ne hne1.symm h2
    have hτc : τ c₁ = c₂ := by
      change σ₂ (σ₁ c₁) = c₂
      exact Equiv.swap_apply_left _ _
    let ePerm : (Fin n → ZMod k) ≃ (Fin n → ZMod k) :=
      { toFun := fun z ↦ τ ∘ z
        invFun := fun z ↦ τ.symm ∘ z
        left_inv := fun z ↦ by ext w; simp
        right_inv := fun z ↦ by ext w; simp }
    refine Fintype.sum_equiv ePerm _ _ fun x ↦ ?_
    dsimp only [ePerm, Equiv.coe_fn_mk]
    rw [hinv τ x]
    have hiff : (x i = a₁ ∧ x j = c₁) ↔ (τ (x i) = a₂ ∧ τ (x j) = c₂) := by
      constructor
      · rintro ⟨hi, hj⟩; rw [hi, hj, hτa, hτc]; exact ⟨rfl, rfl⟩
      · rintro ⟨hi, hj⟩
        rw [← hτa] at hi; rw [← hτc] at hj
        exact ⟨τ.injective hi, τ.injective hj⟩
    simp [Function.comp_apply, hiff]
  have hpart : ∀ b : ZMod k,
      rqaoaCorrelation ψ i j b =
        ∑ a : ZMod k, ∑ x : Fin n → ZMod k, if x i = a ∧ x j = a + b then ‖ψ x‖ ^ 2 else 0 := by
    intro b
    rw [rqaoaCorrelation_eq_sum, Finset.sum_comm]
    congr 1; ext x
    split_ifs with hx
    · rw [Finset.sum_eq_single (x i)]
      · split_ifs with h1
        · rfl
        · exact absurd ⟨rfl, hx⟩ h1
      · intro a _ ha
        split_ifs with h1
        · exact absurd h1.1.symm ha
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    · refine (Finset.sum_eq_zero fun a _ ↦ ?_).symm
      split_ifs with h1
      · exact absurd (h1.1 ▸ h1.2) hx
      · rfl
  rw [hpart b₁, hpart b₂]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hne1 : a ≠ a + b₁ := fun h ↦ hb₁ (by linear_combination -h)
  have hne2 : a ≠ a + b₂ := fun h ↦ hb₂ (by linear_combination -h)
  exact hmarg a (a + b₁) a (a + b₂) hne1 hne2

end Papers.arxiv_2011_13420

end
