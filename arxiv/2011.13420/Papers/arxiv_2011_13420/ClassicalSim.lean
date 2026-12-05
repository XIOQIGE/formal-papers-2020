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

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2011_13420.AngleOptimization
public import Papers.arxiv_2011_13420.Defs
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Classical Simulation of Level-$1$ QAOA and RQAOA

Formalization of Section 4 (`sec:classSimQAOA`, `main.tex:671-867`) of `arXiv:2011.13420`:

- Section 4.1 (`sec:generalalgorithmlevelone`, `main.tex:702-760`): general $2$-local
  pairwise-commuting Hamiltonians `twoLocalHamiltonian`, generalized level-$1$ QAOA states
  `genQaoa1State` (`eq:defpsibetagammap`), reduced two-qudit density matrix
  `reducedDensityTwoQudit` (`\rho_{u,v}`), local quantum channels `localChannel`
  (`\mathcal{E}_w`, `eq:ewcomput`), exact correctness of the sequential channel simulation
  algorithm (`simReducedDensity_eq_reducedDensityTwoQudit`, including neighbor-only reduction
  to at most `d_u + d_v` steps), and the trace expectation formula
  (`genQaoa1Expect_eq_trace`, `eq:rhouvbbetacomputation`).
- Section 4.2 (`main.tex:783-867`): Fourier-basis representation `fourierEdgeOp`
  (`eq:huvradj`, `eq:hpqrdef`), equivalence with `costHamiltonian` via `couplingsToFourier`
  (`eq:ftpiuvb`), diagonal matrix elements via `hHat` (`eq:matrixelementdiagonal`), exact
  diagonal Kraus operator decomposition (`localChannel_fourier_eq_kraus`, `eq:diagop`),
  two-step factored mixer conjugation (`blockRightConj_blockLeftConj_eq`, `main.tex:825-866`),
  explicit `O(k^5 (d_u + d_v))` operation-count bound, and the bridge to Appendix A's
  `energy3FromDensity`.
-/

public section

namespace Papers.arxiv_2011_13420

open Complex Matrix SimpleGraph
open scoped BigOperators Matrix Kronecker

/-! ### Section 4.1: General Algorithm for Level-$1$ QAOA-Type Expectation Values -/

/-- The pure density matrix `|+⟩⟨+|` on a single `k`-dimensional qudit. -/
noncomputable def purePlusMat (k : ℕ) : Matrix (ZMod k) (ZMod k) ℂ :=
  Matrix.of fun r c ↦ plusVec k r * star (plusVec k c)

/-- `purePlusMat k` is a valid quantum density matrix (`Cslib.Quantum.IsDensityMatrix`). -/
theorem isDensityMatrix_purePlusMat (k : ℕ) [NeZero k] :
    Cslib.Quantum.IsDensityMatrix (purePlusMat k) := by
  let ψ : EuclideanSpace ℂ (ZMod k) := WithLp.toLp 2 (plusVec k)
  have hnorm : ‖ψ‖ = 1 := by
    have hsq : ‖ψ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 := congrArg Complex.re (dotProduct_star_plusVec (k := k))
      simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.one_re] at h1
      rw [← h1]
      congr 1; ext a
      change ‖plusVec k a‖ ^ 2 = (star (plusVec k a) * plusVec k a).re
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    nlinarith [norm_nonneg ψ]
  have heq : purePlusMat k = Cslib.Quantum.pureState ψ := by
    ext r c
    rw [Cslib.Quantum.pureState_apply]
    rfl
  rw [heq]
  exact Cslib.Quantum.isDensityMatrix_pureState hnorm

/-- Embedding of a two-qudit operator `M` onto qudit pair `(i, j)` inside a finite subset
`Λ : Finset (Fin n)` (assuming `i ∈ Λ`, `j ∈ Λ`, `i ≠ j`). -/
def liftPairOn {n k : ℕ} (Λ : Finset (Fin n)) (i j : Fin n) (hi : i ∈ Λ) (hj : j ∈ Λ)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (Λ → ZMod k) (Λ → ZMod k) ℂ :=
  Matrix.of fun x y ↦ by
    classical
    exact if ∀ w : Λ, w.1 ≠ i → w.1 ≠ j → x w = y w
      then M (x ⟨i, hi⟩, x ⟨j, hj⟩) (y ⟨i, hi⟩, y ⟨j, hj⟩)
      else 0

/-- Two-qudit operator `M` lifted onto `(i, j)` of the full $n$-qudit system (`Fin n`). -/
def liftTwoQudit (n k : ℕ) (i j : Fin n)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  Matrix.of fun x y ↦ by
    classical
    exact if ∀ w : Fin n, w ≠ i → w ≠ j → x w = y w
      then M (x i, x j) (y i, y j)
      else 0

/-- Swap operator `SWAP` on `ZMod k × ZMod k`. -/
def swapMat (k : ℕ) : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  Matrix.of fun p q ↦ by classical exact if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- Action of `swapMat` by conjugation swaps the two tensor factors. -/
theorem swapMat_conj_apply {k : ℕ} [NeZero k]
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (a b c d : ZMod k) :
    (swapMat k * M * (swapMat k)ᴴ) (a, b) (c, d) = M (b, a) (d, c) := by
  classical
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapMat, Matrix.of_apply,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single d]
  · rw [Finset.sum_eq_single c]
    · simp only [and_self, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro y _ hy
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp [hy.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro y _ hy
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [hy.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `liftTwoQudit` with a diagonal matrix is diagonal. -/
theorem liftTwoQudit_diagonal (n k : ℕ) (i j : Fin n) (f : ZMod k × ZMod k → ℂ) :
    liftTwoQudit n k i j (Matrix.diagonal f) =
      Matrix.diagonal (fun x : Fin n → ZMod k ↦ f (x i, x j)) := by
  classical
  ext x y
  simp only [liftTwoQudit, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    split_ifs with hrest hpair
    · exfalso
      apply hxy
      ext w
      by_cases hwi : w = i
      · subst hwi; exact congrArg Prod.fst hpair
      · by_cases hwj : w = j
        · subst hwj; exact congrArg Prod.snd hpair
        · exact hrest w hwi hwj
    · rfl
    · rfl

/-- `liftTwoQudit` respects scalar multiplication. -/
theorem liftTwoQudit_smul (n k : ℕ) (i j : Fin n) (c : ℂ)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    liftTwoQudit n k i j (c • M) = c • liftTwoQudit n k i j M := by
  classical
  ext x y
  simp only [liftTwoQudit, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `liftTwoQudit` respects conjugate transpose. -/
theorem liftTwoQudit_conjTranspose (n k : ℕ) (i j : Fin n)
    (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    (liftTwoQudit n k i j M)ᴴ = liftTwoQudit n k i j Mᴴ := by
  classical
  ext x y
  dsimp only [liftTwoQudit, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff : (∀ w : Fin n, w ≠ i → w ≠ j → y w = x w) ↔
      (∀ w : Fin n, w ≠ i → w ≠ j → x w = y w) :=
    ⟨fun h w hi hj ↦ (h w hi hj).symm, fun h w hi hj ↦ (h w hi hj).symm⟩
  by_cases h : ∀ w : Fin n, w ≠ i → w ≠ j → x w = y w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h), star_zero]

/-- `liftTwoQudit` on distinct qudits `i ≠ j` is multiplicative. -/
theorem liftTwoQudit_mul {n k : ℕ} [NeZero k] {i j : Fin n} (hij : i ≠ j)
    (M N : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    liftTwoQudit n k i j M * liftTwoQudit n k i j N = liftTwoQudit n k i j (M * N) := by
  classical
  ext x y
  dsimp only [Matrix.mul_apply, liftTwoQudit, Matrix.of_apply]
  by_cases hrest : ∀ w : Fin n, w ≠ i → w ≠ j → x w = y w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest)]
    let f : ZMod k × ZMod k → (Fin n → ZMod k) :=
      fun p ↦ Function.update (Function.update x i p.1) j p.2
    have hf_inj : Function.Injective f := by
      intro p q hpq
      ext
      · simpa [f, hij] using congrFun hpq i
      · simpa [f] using congrFun hpq j
    have hf_range : ∀ z : Fin n → ZMod k,
        (∀ w : Fin n, w ≠ i → w ≠ j → x w = z w) ↔ z ∈ Set.range f := by
      intro z
      constructor
      · intro hz
        refine ⟨(z i, z j), ?_⟩
        ext w
        by_cases hwj : w = j
        · subst hwj; simp [f]
        · by_cases hwi : w = i
          · subst hwi; simp [f, hij]
          · simp [f, hwj, hwi, hz w hwi hwj]
      · rintro ⟨p, rfl⟩ w hwi hwj
        simp [f, hwi, hwj]
    calc ∑ z : Fin n → ZMod k,
            (if ∀ w, w ≠ i → w ≠ j → x w = z w then M (x i, x j) (z i, z j) else 0) *
            (if ∀ w, w ≠ i → w ≠ j → z w = y w then N (z i, z j) (y i, y j) else 0)
        = ∑ z ∈ Finset.univ.image f,
            M (x i, x j) (z i, z j) * N (z i, z j) (y i, y j) := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f))]
          · refine Finset.sum_congr rfl fun z hz ↦ ?_
            have h1 : ∀ w, w ≠ i → w ≠ j → x w = z w := by
              rw [Finset.mem_image] at hz
              obtain ⟨p, _, rfl⟩ := hz
              exact (hf_range _).mpr ⟨p, rfl⟩
            have h2 : ∀ w, w ≠ i → w ≠ j → z w = y w :=
              fun w hi hj ↦ (h1 w hi hj).symm.trans (hrest w hi hj)
            rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2)]
          · intro z _ hz
            have hnot : ¬ ∀ w, w ≠ i → w ≠ j → x w = z w := by
              intro h1
              obtain ⟨p, hp⟩ := (hf_range z).mp h1
              exact hz (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp⟩)
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
      _ = ∑ p : ZMod k × ZMod k, M (x i, x j) p * N p (y i, y j) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h)]
          congr 1; ext ⟨a, b⟩
          simp [f, hij]
  · simp only [hrest, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    by_cases h1 : ∀ w, w ≠ i → w ≠ j → x w = z w
    · have h2 : ¬ ∀ w, w ≠ i → w ≠ j → z w = y w :=
        fun h2 ↦ hrest (fun w hi hj ↦ (h1 w hi hj).trans (h2 w hi hj))
      simp [h2]
    · simp [h1]

/-- General $2$-local Hamiltonian `C = ∑_{u < v} C_{u,v}` (`eq:hamiltonianpqdef`,
`main.tex:705`). -/
def twoLocalHamiltonian {n k : ℕ}
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
  ∑ i : Fin n, ∑ j : Fin n, if i < j then liftTwoQudit n k i j (C_pair i j) else 0

/-- Generalized level-$1$ QAOA state `|Ψ(β, γ)⟩ = B(β)^{\otimes n} e^{i γ C} |+^n⟩`
(`eq:defpsibetagammap`, `main.tex:712`). -/
noncomputable def genQaoa1State {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (B : (ZMod k → ℝ) → Matrix (ZMod k) (ZMod k) ℂ)
    (β : ZMod k → ℝ) (γ : ℝ) : (Fin n → ZMod k) → ℂ :=
  (tensorPow n k (B β) * NormedSpace.exp ((I * (γ : ℂ)) • twoLocalHamiltonian C_pair)) *ᵥ
    plusPowVec n k

/-- Pre-mixer state `|φ(γ)⟩ = e^{i γ C} |+^n⟩` on `n` qudits. -/
noncomputable def preMixerState {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) (γ : ℝ) :
    (Fin n → ZMod k) → ℂ :=
  NormedSpace.exp ((I * (γ : ℂ)) • twoLocalHamiltonian C_pair) *ᵥ plusPowVec n k

/-- Insert values `(a, b)` at positions `(u, v)` (`u ≠ v`) into a configuration `z` on the
remaining vertices `{w // w ≠ u ∧ w ≠ v}`. -/
def insertPair {n k : ℕ} (u v : Fin n) (a b : ZMod k)
    (z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k) : Fin n → ZMod k :=
  fun w ↦
    if hu : w = u then a
    else if hv : w = v then b
    else z ⟨w, hu, hv⟩

/-- Canonical equivalence `(Fin n → ZMod k) ≃ (ZMod k × ZMod k) × ({w // w ≠ u ∧ w ≠ v} → ZMod k)`
for distinct `u ≠ v`. -/
def splitTwoQuditsEquiv {n k : ℕ} {u v : Fin n} (huv : u ≠ v) :
    (Fin n → ZMod k) ≃ (ZMod k × ZMod k) × ({w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k) where
  toFun x := ((x u, x v), fun w ↦ x w.1)
  invFun p := insertPair u v p.1.1 p.1.2 p.2
  left_inv x := by
    ext w
    dsimp only [insertPair]
    split_ifs with hu hv
    · subst hu; rfl
    · subst hv; rfl
    · rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, z⟩
    ext
    · simp [insertPair]
    · simp [insertPair, huv.symm]
    · next w =>
      simp [insertPair, w.2.1, w.2.2]

/-- Two-qudit reduced density matrix
`\rho_{u,v} = \mathrm{Tr}_{w ∉ \{u,v\}}(e^{i γ C} |+^n⟩⟨+^n| e^{-i γ C})` (`main.tex:722`),
defined via `Cslib.Quantum.partialTraceRight` on the bipartition `{u, v}` vs `{w ≠ u, v}`. -/
noncomputable def reducedDensityTwoQudit {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) {u v : Fin n} (huv : u ≠ v) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  let φ := preMixerState C_pair γ
  let ρfull : Matrix (Fin n → ZMod k) (Fin n → ZMod k) ℂ :=
    Matrix.of fun x y ↦ φ x * star (φ y)
  Cslib.Quantum.partialTraceRight
    (ρfull.submatrix (splitTwoQuditsEquiv huv).symm (splitTwoQuditsEquiv huv).symm)

/-- Entry formula for `reducedDensityTwoQudit`. -/
theorem reducedDensityTwoQudit_apply {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) {u v : Fin n} (huv : u ≠ v) (p q : ZMod k × ZMod k) :
    reducedDensityTwoQudit C_pair γ huv p q =
      ∑ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
        preMixerState C_pair γ (insertPair u v p.1 p.2 z) *
          star (preMixerState C_pair γ (insertPair u v q.1 q.2 z)) := by
  unfold reducedDensityTwoQudit
  rw [Cslib.Quantum.partialTraceRight_apply]
  rfl

/-- Expectation value formula (`eq:rhouvbbetacomputation`, `main.tex:757`):
for any unitary `B(β)` with `B(-β) = B(β)ᴴ` and any two-qudit observable `O`,
`⟨Ψ(β, γ) | O_{u,v} | Ψ(β, γ)⟩ = Tr(ρ_{u,v} B(-β)^{\otimes 2} O B(β)^{\otimes 2})`. -/
theorem genQaoa1Expect_eq_trace {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (B : (ZMod k → ℝ) → Matrix (ZMod k) (ZMod k) ℂ)
    (hB_unit : ∀ β, B β ∈ Matrix.unitaryGroup (ZMod k) ℂ)
    (hB_neg : ∀ β, B (-β) = (B β)ᴴ)
    (β : ZMod k → ℝ) (γ : ℝ) {u v : Fin n} (huv : u ≠ v)
    (O : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    star (genQaoa1State C_pair B β γ) ⬝ᵥ
        (liftTwoQudit n k u v O *ᵥ genQaoa1State C_pair B β γ) =
      (reducedDensityTwoQudit C_pair γ huv *
        (B (-β) ⊗ₖ B (-β)) * O * (B β ⊗ₖ B β)).trace := by
  classical
  let φ := preMixerState C_pair γ
  let O' : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
    (B (-β) ⊗ₖ B (-β)) * O * (B β ⊗ₖ B β)
  -- Step 1: cancel `B(β)` on all qudits `w ∉ {u, v}` (Fig. 1(b)):
  -- `(B(β)^{\otimes n})ᴴ * O_{u,v} * B(β)^{\otimes n} = liftTwoQudit u v O'`
  have hconj_O :
      (tensorPow n k (B β))ᴴ * liftTwoQudit n k u v O * tensorPow n k (B β) =
        liftTwoQudit n k u v O' := by
    have hB_left : (B β)ᴴ * B β = 1 := by
      have h := Matrix.mem_unitaryGroup_iff'.mp (hB_unit β)
      rwa [Matrix.star_eq_conjTranspose] at h
    rw [tensorPow_conjTranspose]
    ext x y
    simp only [Matrix.mul_apply, tensorPow_apply, Matrix.of_apply, liftTwoQudit,
      Matrix.conjTranspose_apply]
    -- Reindex inner double sum `(a, b)` via `splitTwoQuditsEquiv huv`
    have hsum :
        (∑ b : Fin n → ZMod k,
          (∑ a : Fin n → ZMod k,
            (∏ w : Fin n, star (B β (a w) (x w))) *
              (if ∀ w, w ≠ u → w ≠ v → a w = b w then O (a u, a v) (b u, b v) else 0)) *
          ∏ w : Fin n, B β (b w) (y w)) =
        (∏ w ∈ (Finset.univ.erase u).erase v, ((B β)ᴴ * B β) (x w) (y w)) *
          O' (x u, x v) (y u, y v) := by
      let rest := (Finset.univ.erase u).erase v
      have hpart : ∀ f : Fin n → ℂ,
          ∏ w : Fin n, f w = f u * f v * ∏ w ∈ rest, f w := by
        intro f
        have hu_mem : u ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u
        have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.mul_prod_erase _ _ hu_mem, ← Finset.mul_prod_erase _ _ hv_mem]
        ring
      -- Collapse the inner `a` sum using the `a w = b w` condition on `w ∈ rest`
      have hinner : ∀ b : Fin n → ZMod k,
          (∑ a : Fin n → ZMod k,
            (∏ w : Fin n, star (B β (a w) (x w))) *
              (if ∀ w, w ≠ u → w ≠ v → a w = b w then O (a u, a v) (b u, b v) else 0)) =
          (∏ w ∈ rest, star (B β (b w) (x w))) *
            ∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
              star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (b u, b v) := by
        intro b
        rw [Fintype.sum_equiv (splitTwoQuditsEquiv huv) _
          (fun p ↦
            (∏ w : Fin n, star (B β ((splitTwoQuditsEquiv huv).symm p w) (x w))) *
              if ∀ w, w ≠ u → w ≠ v → (splitTwoQuditsEquiv huv).symm p w = b w
              then O (p.1.1, p.1.2) (b u, b v) else 0)
          (fun a ↦ by
            have hinv : (splitTwoQuditsEquiv huv).symm (splitTwoQuditsEquiv huv a) = a :=
              (splitTwoQuditsEquiv huv).left_inv a
            rw [hinv]; rfl)]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rw [Finset.sum_eq_single (fun w : {w : Fin n // w ≠ u ∧ w ≠ v} ↦ b w.1)]
        · rw [Fintype.sum_prod_type, Finset.mul_sum]
          congr 1; ext a₁
          rw [Finset.mul_sum]
          congr 1; ext a₂
          have hcond : ∀ w : Fin n, w ≠ u → w ≠ v →
              insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w = b w := by
            intro w hwu hwv; simp [insertPair, hwu, hwv]
          dsimp only [splitTwoQuditsEquiv, Equiv.coe_fn_symm_mk]
          have hite : (if ∀ w : Fin n, w ≠ u → w ≠ v →
                insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w = b w
              then O (a₁, a₂) (b u, b v) else 0) = O (a₁, a₂) (b u, b v) :=
            ite_eq_left_of_eq_true _ _ (eq_true hcond)
          have hrest_eq :
              (∏ w ∈ rest, star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w) (x w))) =
                ∏ w ∈ rest, star (B β (b w) (x w)) := by
            refine Finset.prod_congr rfl fun w hw ↦ ?_
            have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
            have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
            simp [insertPair, h1, h2]
          calc (∏ w : Fin n, star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w) (x w))) *
                  (if ∀ w : Fin n, w ≠ u → w ≠ v →
                      insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w = b w
                    then O (a₁, a₂) (b u, b v) else 0)
              = (∏ w : Fin n, star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w) (x w))) *
                  O (a₁, a₂) (b u, b v) := congrArg (_ * ·) hite
            _ = (star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) u) (x u)) *
                  star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) v) (x v)) *
                  ∏ w ∈ rest, star (B β (insertPair u v a₁ a₂ (fun w' ↦ b w'.1) w) (x w))) *
                  O (a₁, a₂) (b u, b v) := by rw [hpart]
            _ = (∏ w ∈ rest, star (B β (b w) (x w))) *
                  (star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (b u, b v)) := by
                rw [hrest_eq]
                simp only [insertPair, ↓reduceDIte, huv.symm]
                ring
        · intro z _ hz
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          have hnot : ¬ ∀ w : Fin n, w ≠ u → w ≠ v →
              (splitTwoQuditsEquiv huv).symm (p, z) w = b w := by
            intro hall
            apply hz
            ext ⟨w, hwu, hwv⟩
            simpa [splitTwoQuditsEquiv, insertPair, hwu, hwv] using hall w hwu hwv
          have hite : (if ∀ w : Fin n, w ≠ u → w ≠ v →
                (splitTwoQuditsEquiv huv).symm (p, z) w = b w
              then O (p.1, p.2) (b u, b v) else 0) = 0 :=
            ite_eq_right_of_eq_false _ _ (eq_false hnot)
          exact (congrArg (_ * ·) hite).trans (mul_zero _)
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      rw [Fintype.sum_equiv (splitTwoQuditsEquiv huv) _
        (fun p ↦
          ((∏ w ∈ rest, star (B β ((splitTwoQuditsEquiv huv).symm p w) (x w))) *
            ∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
              star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1.1, p.1.2)) *
          ∏ w : Fin n, B β ((splitTwoQuditsEquiv huv).symm p w) (y w))
        (fun b ↦ by
          have hinv : (splitTwoQuditsEquiv huv).symm (splitTwoQuditsEquiv huv b) = b :=
            (splitTwoQuditsEquiv huv).left_inv b
          rw [hinv]; rfl)]
      rw [Fintype.sum_prod_type]
      -- Factor out the product over `w ∈ rest` and sum over `z : {w // w ≠ u ∧ w ≠ v} → ZMod k`
      have hfactor :
          (∑ p : ZMod k × ZMod k, ∑ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
            ((∏ w ∈ rest, star (B β (insertPair u v p.1 p.2 z w) (x w))) *
              ∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
                star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1, p.2)) *
            ∏ w : Fin n, B β (insertPair u v p.1 p.2 z w) (y w)) =
          (∑ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
            ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v}, star (B β (z w) (x w.1)) * B β (z w) (y w.1)) *
          O' (x u, x v) (y u, y v) := by
        have hO' :
            O' (x u, x v) (y u, y v) =
              ∑ p : ZMod k × ZMod k,
                (∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
                  star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1, p.2)) *
                (B β p.1 (y u) * B β p.2 (y v)) := by
          unfold O'
          rw [hB_neg β]
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type]
        rw [hO', Finset.mul_sum]
        congr 1; ext p
        rw [Finset.sum_mul]
        congr 1; ext z
        rw [hpart (fun w ↦ B β (insertPair u v p.1 p.2 z w) (y w))]
        have hrest_prod :
            (∏ w ∈ rest, star (B β (insertPair u v p.1 p.2 z w) (x w))) *
            (∏ w ∈ rest, B β (insertPair u v p.1 p.2 z w) (y w)) =
            ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v}, star (B β (z w) (x w.1)) * B β (z w) (y w.1) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_bij (fun w hw ↦ ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
              (Finset.mem_erase.mp hw).1⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2.2,
              Finset.mem_erase.mpr ⟨w.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
            (fun w hw ↦ ?_)
          have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
          have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          simp [insertPair, h1, h2]
        have hu_val : insertPair u v p.1 p.2 z u = p.1 := by simp [insertPair]
        have hv_val : insertPair u v p.1 p.2 z v = p.2 := by simp [insertPair, huv.symm]
        rw [hu_val, hv_val]
        calc ((∏ w ∈ rest, star (B β (insertPair u v p.1 p.2 z w) (x w))) *
                ∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
                  star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1, p.2)) *
              (B β p.1 (y u) * B β p.2 (y v) *
                ∏ w ∈ rest, B β (insertPair u v p.1 p.2 z w) (y w))
            = ((∏ w ∈ rest, star (B β (insertPair u v p.1 p.2 z w) (x w))) *
                (∏ w ∈ rest, B β (insertPair u v p.1 p.2 z w) (y w))) *
              ((∑ a₁ : ZMod k, ∑ a₂ : ZMod k,
                  star (B β a₁ (x u)) * star (B β a₂ (x v)) * O (a₁, a₂) (p.1, p.2)) *
                (B β p.1 (y u) * B β p.2 (y v))) := by ring
          _ = _ := by rw [hrest_prod]
      dsimp only [splitTwoQuditsEquiv, Equiv.coe_fn_symm_mk]
      rw [hfactor]
      congr 1
      calc (∑ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
              ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v}, star (B β (z w) (x w.1)) * B β (z w) (y w.1))
          = ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v},
              ∑ c : ZMod k, star (B β c (x w.1)) * B β c (y w.1) :=
            (Fintype.prod_sum
              (fun (w : {w : Fin n // w ≠ u ∧ w ≠ v}) (c : ZMod k) ↦
                star (B β c (x w.1)) * B β c (y w.1))).symm
        _ = ∏ w ∈ (Finset.univ.erase u).erase v, ((B β)ᴴ * B β) (x w) (y w) := by
            refine Finset.prod_bij (fun w _ ↦ w.1)
              (fun w _ ↦ Finset.mem_erase.mpr ⟨w.2.2,
                Finset.mem_erase.mpr ⟨w.2.1, Finset.mem_univ _⟩⟩)
              (fun _ _ _ _ h ↦ Subtype.ext h)
              (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
                (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
              (fun w _ ↦ ?_)
            simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hsum]
    have hprod_id :
        (∏ w ∈ (Finset.univ.erase u).erase v, ((B β)ᴴ * B β) (x w) (y w)) =
          if ∀ w, w ≠ u → w ≠ v → x w = y w then 1 else 0 := by
      rw [hB_left]
      by_cases hrest : ∀ w, w ≠ u → w ≠ v → x w = y w
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest)]
        refine Finset.prod_eq_one fun w hw ↦ ?_
        have h1 : w ≠ v := (Finset.mem_erase.mp hw).1
        have h2 : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
        simp [Matrix.one_apply, hrest w h2 h1]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hrest)]
        push Not at hrest
        obtain ⟨w, hwu, hwv, hxy⟩ := hrest
        refine Finset.prod_eq_zero
          (Finset.mem_erase.mpr ⟨hwv, Finset.mem_erase.mpr ⟨hwu, Finset.mem_univ _⟩⟩) ?_
        simp [hxy]
    rw [hprod_id]
    split_ifs <;> simp
  -- Step 2: evaluate `⟨φ | liftTwoQudit u v O' | φ⟩` as `Tr(ρ_{u,v} O')`
  have hstate : genQaoa1State C_pair B β γ = tensorPow n k (B β) *ᵥ φ := by
    unfold genQaoa1State
    dsimp only [φ]
    unfold preMixerState
    rw [Matrix.mulVec_mulVec]
  have htr : Matrix.trace (reducedDensityTwoQudit C_pair γ huv * O') =
      ∑ p : ZMod k × ZMod k, ∑ q : ZMod k × ZMod k,
        reducedDensityTwoQudit C_pair γ huv p q * O' q p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hrhs :
      reducedDensityTwoQudit C_pair γ huv *
        Matrix.kroneckerMap (· * ·) (B (-β)) (B (-β)) * O *
        Matrix.kroneckerMap (· * ·) (B β) (B β) =
      reducedDensityTwoQudit C_pair γ huv * O' := by
    simp only [O', Matrix.mul_assoc]
  rw [hstate, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hconj_O, hrhs, htr]
  simp only [reducedDensityTwoQudit_apply,
    dotProduct, Matrix.mulVec, Pi.star_apply, liftTwoQudit, Matrix.of_apply]
  -- Reindex `∑ x, ∑ y` by `splitTwoQuditsEquiv huv`
  rw [Fintype.sum_equiv (splitTwoQuditsEquiv huv) _
    (fun px ↦ star (φ (insertPair u v px.1.1 px.1.2 px.2)) *
      ∑ y : Fin n → ZMod k,
        (if ∀ w, w ≠ u → w ≠ v → insertPair u v px.1.1 px.1.2 px.2 w = y w
          then O' px.1 (y u, y v) else 0) * φ y)
    (fun x ↦ by
      have hx : insertPair u v (x u) (x v) (fun w ↦ x w.1) = x :=
        (splitTwoQuditsEquiv huv).symm_apply_apply x
      dsimp only [splitTwoQuditsEquiv, Equiv.coe_fn_mk]
      simp only [hx])]
  rw [Fintype.sum_prod_type]
  have hcollapse : ∀ (p : ZMod k × ZMod k) (z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k),
      (∑ y : Fin n → ZMod k,
        (if ∀ w, w ≠ u → w ≠ v → insertPair u v p.1 p.2 z w = y w
          then O' p (y u, y v) else 0) * φ y) =
      ∑ q : ZMod k × ZMod k, O' p q * φ (insertPair u v q.1 q.2 z) := by
    intro p z
    rw [Fintype.sum_equiv (splitTwoQuditsEquiv huv) _
      (fun py ↦
        (if ∀ w, w ≠ u → w ≠ v →
            insertPair u v p.1 p.2 z w = insertPair u v py.1.1 py.1.2 py.2 w
          then O' p py.1 else 0) * φ (insertPair u v py.1.1 py.1.2 py.2))
      (fun y ↦ by
        have hy : insertPair u v (y u) (y v) (fun w ↦ y w.1) = y :=
          (splitTwoQuditsEquiv huv).symm_apply_apply y
        dsimp only [splitTwoQuditsEquiv, Equiv.coe_fn_mk]
        simp only [hy])]
    rw [Fintype.sum_prod_type]
    congr 1; ext q
    rw [Finset.sum_eq_single z]
    · have hcond : ∀ w : Fin n, w ≠ u → w ≠ v →
          insertPair u v p.1 p.2 z w = insertPair u v q.1 q.2 z w := by
        intro w hwu hwv; simp [insertPair, hwu, hwv]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    · intro z' _ hz'
      have hnot : ¬ ∀ w : Fin n, w ≠ u → w ≠ v →
          insertPair u v p.1 p.2 z w = insertPair u v q.1 q.2 z' w := by
        intro hall
        apply hz'
        ext ⟨w, hwu, hwv⟩
        simpa [insertPair, hwu, hwv] using (hall w hwu hwv).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcollapse, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun z _ ↦ by ring

/-- Three-qudit embedding of a two-qudit operator acting on `(qudit 1, qudit 3)` of
`(ZMod k × ZMod k) × ZMod k`. -/
def liftTo3_13 {k : ℕ} (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix ((ZMod k × ZMod k) × ZMod k) ((ZMod k × ZMod k) × ZMod k) ℂ :=
  Matrix.of fun p q ↦ by
    classical exact if p.1.2 = q.1.2 then M (p.1.1, p.2) (q.1.1, q.2) else 0

/-- Three-qudit embedding of a two-qudit operator acting on `(qudit 2, qudit 3)` of
`(ZMod k × ZMod k) × ZMod k`. -/
def liftTo3_23 {k : ℕ} (M : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix ((ZMod k × ZMod k) × ZMod k) ((ZMod k × ZMod k) × ZMod k) ℂ :=
  Matrix.of fun p q ↦ by
    classical exact if p.1.1 = q.1.1 then M (p.1.2, p.2) (q.1.2, q.2) else 0

/-- Local two-qudit quantum channel
`\mathcal{E}_w(\eta) = \mathrm{Tr}_3 [ e^{i\gamma (C_{u,w}+C_{v,w})} (\eta \otimes |+⟩⟨+|)
e^{-i\gamma (C_{u,w}+C_{v,w})} ]` (`eq:ewcomput`, `main.tex:745`). -/
noncomputable def localChannel {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v w : Fin n)
    (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  let U := NormedSpace.exp
    ((I * (γ : ℂ)) • (liftTo3_13 (C_pair u w) + liftTo3_23 (C_pair v w)))
  Cslib.Quantum.partialTraceRight (U * (η ⊗ₖ purePlusMat k) * Uᴴ)

/-- `localChannel` is the identity whenever `C_{u,w} = 0` and `C_{v,w} = 0` (`main.tex:748`). -/
theorem localChannel_eq_id_of_zero {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v w : Fin n) (huw : C_pair u w = 0) (hvw : C_pair v w = 0)
    (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    localChannel C_pair γ u v w η = η := by
  unfold localChannel
  dsimp only
  have h0 : liftTo3_13 (C_pair u w) + liftTo3_23 (C_pair v w) = 0 := by
    rw [huw, hvw]
    ext p q
    classical
    simp [liftTo3_13, liftTo3_23]
  rw [h0, smul_zero, NormedSpace.exp_zero, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one, Cslib.Quantum.partialTraceRight_kronecker]
  have htr : (purePlusMat k).trace = 1 := (isDensityMatrix_purePlusMat k).trace_eq_one
  rw [htr, one_smul]

/-- Sequential level-$1$ simulation algorithm (`main.tex:728-742`):
initializes `\eta_0 = e^{i\gamma C_{u,v}} |+⟩⟨+|^{\otimes 2} e^{-i\gamma C_{u,v}}` and
applies `\mathcal{E}_w` sequentially over all vertices `w` in a list `ws`. -/
noncomputable def simReducedDensity {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v : Fin n) (ws : List (Fin n)) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  let U0 := NormedSpace.exp ((I * (γ : ℂ)) • C_pair u v)
  let η0 := U0 * (purePlusMat k ⊗ₖ purePlusMat k) * U0ᴴ
  ws.foldl (fun η w ↦ localChannel C_pair γ u v w η) η0

/-- For diagonal $2$-local Hamiltonians `C_{i,j} = diag(d_{i,j})`, `localChannel` simplifies
to an explicit Hadamard-product / diagonal-Kraus formula. -/
theorem localChannel_diagonal {n k : ℕ} [NeZero k]
    (d : Fin n → Fin n → ZMod k × ZMod k → ℝ)
    (γ : ℝ) (u v w : Fin n)
    (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (p q : ZMod k × ZMod k) :
    localChannel (fun i j ↦ Matrix.diagonal fun ab ↦ (d i j ab : ℂ)) γ u v w η p q =
      ((k : ℂ)⁻¹) *
        (∑ a : ZMod k,
          Complex.exp (I * (γ : ℂ) * ((d u w (p.1, a) + d v w (p.2, a) : ℝ) : ℂ)) *
          Complex.exp (-I * (γ : ℂ) * ((d u w (q.1, a) + d v w (q.2, a) : ℝ) : ℂ))) *
        η p q := by
  classical
  unfold localChannel
  let f : (ZMod k × ZMod k) × ZMod k → ℂ := fun t ↦
    I * (γ : ℂ) * ((d u w (t.1.1, t.2) + d v w (t.1.2, t.2) : ℝ) : ℂ)
  have hdiag :
      (I * (γ : ℂ)) •
        (liftTo3_13 (Matrix.diagonal fun ab ↦ (d u w ab : ℂ)) +
         liftTo3_23 (Matrix.diagonal fun ab ↦ (d v w ab : ℂ))) =
      Matrix.diagonal f := by
    ext ⟨⟨a₁, a₂⟩, a₃⟩ ⟨⟨b₁, b₂⟩, b₃⟩
    simp only [Matrix.smul_apply, Matrix.add_apply, liftTo3_13, liftTo3_23, Matrix.of_apply,
      Matrix.diagonal_apply, smul_eq_mul, f]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> by_cases h3 : a₃ = b₃
    · subst h1; subst h2; subst h3; simp [mul_add]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
    · simp [h1, h2, h3]
  have hexp :
      NormedSpace.exp (Matrix.diagonal f) = Matrix.diagonal (fun t ↦ Complex.exp (f t)) :=
    exp_diagonal_complex f
  rw [hdiag, hexp, Cslib.Quantum.partialTraceRight_apply]
  simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.kroneckerMap_apply, Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
  have hplus : ∀ a : ZMod k, purePlusMat k a a = (k : ℂ)⁻¹ := by
    intro a
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    simp only [purePlusMat, Matrix.of_apply, plusVec_apply, RCLike.star_def, map_inv₀,
      Complex.conj_ofReal]
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hkpos.le, Complex.ofReal_natCast]
  simp_rw [hplus]
  rw [Finset.mul_sum, Finset.sum_mul]
  congr 1; ext a
  have hconj : (starRingEnd ℂ) (f (q, a)) =
      -I * (γ : ℂ) * ((d u w (q.1, a) + d v w (q.2, a) : ℝ) : ℂ) := by
    simp only [f, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [hconj]
  ring

/-- Exact correctness of the sequential simulation algorithm for diagonal symmetric $2$-local
Hamiltonians (`main.tex:724-748`): for any list `ws` containing each `w ∈ Fin n \ {u, v}`
(with no duplicates and `u, v ∉ ws`), `simReducedDensity` equals `reducedDensityTwoQudit`. -/
theorem simReducedDensity_eq_reducedDensityTwoQudit_diagonal {n k : ℕ} [NeZero k]
    (d : Fin n → Fin n → ZMod k × ZMod k → ℝ)
    (hsym : ∀ i j a b, d j i (a, b) = d i j (b, a))
    (γ : ℝ) {u v : Fin n} (huv : u ≠ v)
    (ws : List (Fin n)) (hnodup : ws.Nodup)
    (hmem : ∀ w : Fin n, w ∈ ws ↔ w ≠ u ∧ w ≠ v) :
    simReducedDensity (fun i j ↦ Matrix.diagonal fun ab ↦ (d i j ab : ℂ)) γ u v ws =
      reducedDensityTwoQudit (fun i j ↦ Matrix.diagonal fun ab ↦ (d i j ab : ℂ)) γ huv := by
  classical
  let C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
    fun i j ↦ Matrix.diagonal fun ab ↦ (d i j ab : ℂ)
  -- First compute `simReducedDensity` for ANY list `l` by induction on `l`
  have hfold : ∀ (l : List (Fin n)) (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
      (p q : ZMod k × ZMod k),
      (l.foldl (fun acc w ↦ localChannel C_pair γ u v w acc) η) p q =
        (l.map fun w ↦
          ((k : ℂ)⁻¹) * ∑ a : ZMod k,
            Complex.exp (I * (γ : ℂ) * ((d u w (p.1, a) + d v w (p.2, a) : ℝ) : ℂ)) *
            Complex.exp (-I * (γ : ℂ) * ((d u w (q.1, a) + d v w (q.2, a) : ℝ) : ℂ))).prod *
        η p q := by
    intro l
    induction l with
    | nil => intro η p q; simp
    | cons w t ih =>
      intro η p q
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      rw [ih, localChannel_diagonal]
      ring
  -- Also compute `η0 p q`
  have hη0 : ∀ p q : ZMod k × ZMod k,
      let U0 := NormedSpace.exp ((I * (γ : ℂ)) • C_pair u v)
      (U0 * (purePlusMat k ⊗ₖ purePlusMat k) * U0ᴴ) p q =
        ((k : ℂ)⁻¹) ^ 2 *
          Complex.exp (I * (γ : ℂ) * (d u v p : ℂ)) *
          Complex.exp (-I * (γ : ℂ) * (d u v q : ℂ)) := by
    intro p q
    have hdiag0 : (I * (γ : ℂ)) • C_pair u v =
        Matrix.diagonal fun ab ↦ I * (γ : ℂ) * (d u v ab : ℂ) := by
      ext a b
      simp [C_pair, Matrix.diagonal_apply]
    have hexp0 : NormedSpace.exp ((I * (γ : ℂ)) • C_pair u v) =
        Matrix.diagonal fun ab ↦ Complex.exp (I * (γ : ℂ) * (d u v ab : ℂ)) := by
      rw [hdiag0, exp_diagonal_complex]
    have hplus : ∀ a b : ZMod k, purePlusMat k a b = (k : ℂ)⁻¹ := by
      intro a b
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
      simp only [purePlusMat, Matrix.of_apply, plusVec_apply, RCLike.star_def, map_inv₀,
        Complex.conj_ofReal]
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hkpos.le, Complex.ofReal_natCast]
    dsimp only
    rw [hexp0]
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.kroneckerMap_apply, hplus, Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (I * (γ : ℂ) * (d u v q : ℂ)) = -I * (γ : ℂ) * (d u v q : ℂ) := by
      simp [mul_assoc]
    rw [hconj]
    ring
  -- Compute `preMixerState C_pair γ x` explicitly as a diagonal phase times `k^{-n/2}`
  let totalE : (Fin n → ZMod k) → ℝ :=
    fun x ↦ ∑ i : Fin n, ∑ j : Fin n, if i < j then d i j (x i, x j) else 0
  have hham : twoLocalHamiltonian C_pair = Matrix.diagonal fun x ↦ (totalE x : ℂ) := by
    unfold twoLocalHamiltonian C_pair
    simp_rw [liftTwoQudit_diagonal]
    ext x y
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, totalE]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs <;> simp
    · simp only [hxy, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs <;> simp [hxy]
  have hpre : ∀ x : Fin n → ZMod k,
      preMixerState C_pair γ x =
        Complex.exp (I * (γ : ℂ) * (totalE x : ℂ)) * plusPowVec n k x := by
    intro x
    unfold preMixerState
    have hsmul : (I * (γ : ℂ)) • twoLocalHamiltonian C_pair =
        Matrix.diagonal fun y ↦ I * (γ : ℂ) * (totalE y : ℂ) := by
      rw [hham]
      ext a b
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    have hexp : NormedSpace.exp ((I * (γ : ℂ)) • twoLocalHamiltonian C_pair) =
        Matrix.diagonal fun y ↦ Complex.exp (I * (γ : ℂ) * (totalE y : ℂ)) := by
      rw [hsmul, exp_diagonal_complex]
    rw [hexp, Matrix.mulVec_diagonal]
  -- Now compare `(simReducedDensity ...) p q` and `(reducedDensityTwoQudit ...) p q`
  ext p q
  unfold simReducedDensity
  dsimp only
  rw [hfold, hη0, reducedDensityTwoQudit_apply]
  -- Simplify RHS: in `totalE (insertPair u v p.1 p.2 z) - totalE (insertPair u v q.1 q.2 z)`,
  -- all terms `i, j ∉ {u, v}` cancel identically!
  have hE_diff : ∀ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
      totalE (insertPair u v p.1 p.2 z) - totalE (insertPair u v q.1 q.2 z) =
        (d u v p - d u v q) +
        ∑ w : {w : Fin n // w ≠ u ∧ w ≠ v},
          ((d u w.1 (p.1, z w) + d v w.1 (p.2, z w)) -
           (d u w.1 (q.1, z w) + d v w.1 (q.2, z w))) := by
    intro z
    let xp := insertPair u v p.1 p.2 z
    let xq := insertPair u v q.1 q.2 z
    have hdiff_pair : ∀ i j : Fin n, i ≠ j →
        (if i < j then d i j (xp i, xp j) - d i j (xq i, xq j) else 0) +
        (if j < i then d j i (xp j, xp i) - d j i (xq j, xq i) else 0) =
        d i j (xp i, xp j) - d i j (xq i, xq j) := by
      intro i j hij
      rcases lt_trichotomy i j with hlt | heq | hgt
      · have hnot : ¬ j < i := not_lt.mpr hlt.le
        simp [hlt, hnot]
      · exact absurd heq hij
      · have hnot : ¬ i < j := not_lt.mpr hgt.le
        simp [hgt, hnot, hsym]
    -- Split `totalE xp - totalE xq` cleanly by partitioning pairs into `{u, v}`,
    -- `u` with `w ∉ {u,v}`, `v` with `w ∉ {u,v}`, and both `∉ {u,v}` (which vanish).
    have htotal : totalE xp - totalE xq =
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then d i j (xp i, xp j) - d i j (xq i, xq j) else 0 := by
      unfold totalE
      rw [← Finset.sum_sub_distrib]
      congr 1; ext i
      rw [← Finset.sum_sub_distrib]
      congr 1; ext j
      split_ifs <;> ring
    rw [htotal]
    -- Symmetrize: `2 * ∑_{i < j} f(i, j) = ∑_{i ≠ j} f(i, j)` for symmetric `f`
    let f : Fin n → Fin n → ℝ := fun i j ↦ d i j (xp i, xp j) - d i j (xq i, xq j)
    have hf_sym : ∀ i j, f j i = f i j := fun i j ↦ by simp [f, hsym]
    have h2 : 2 * (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then f i j else 0 := by
      have h1 : (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then f i j else 0) =
          (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) +
          (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) := by
        rw [← Finset.sum_add_distrib]
        congr 1; ext i
        rw [← Finset.sum_add_distrib]
        congr 1; ext j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, ne_of_lt hlt, not_lt.mpr hlt.le]
        · simp
        · simp [hgt, ne_of_gt hgt, not_lt.mpr hgt.le]
      have hswap : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0) =
          ∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0 := by
        rw [Finset.sum_comm]
        congr 1; ext i; congr 1; ext j
        rw [hf_sym]
      linarith
    have hrest_zero : ∀ i j : Fin n, i ≠ u → i ≠ v → j ≠ u → j ≠ v → f i j = 0 := by
      intro i j hiu hiv hju hjv
      simp [f, xp, xq, insertPair, hiu, hiv, hju, hjv]
    have hsum_all :
        (∑ i : Fin n, ∑ j : Fin n, if i ≠ j then f i j else 0) =
          2 * f u v +
          2 * ∑ w : {w : Fin n // w ≠ u ∧ w ≠ v}, (f u w.1 + f v w.1) := by
      let S := (Finset.univ.erase u).erase v
      have hsplit : ∀ g : Fin n → ℝ,
          ∑ i : Fin n, g i = g u + g v + ∑ w ∈ S, g w := by
        intro g
        have hu' : u ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u
        have hv' : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ _ hu', ← Finset.add_sum_erase _ _ hv']
        ring
      rw [hsplit]
      simp_rw [hsplit]
      have hSS : ∑ i ∈ S, ∑ j ∈ S, (if i ≠ j then f i j else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        have hi2 := Finset.mem_erase.mp hi
        have hi1 := Finset.mem_erase.mp hi2.2
        have hj2 := Finset.mem_erase.mp hj
        have hj1 := Finset.mem_erase.mp hj2.2
        split_ifs
        · exact hrest_zero i j hi1.1 hi2.1 hj1.1 hj2.1
        · rfl
      have hS_sub : ∀ g : Fin n → ℝ,
          ∑ w ∈ S, g w = ∑ w : {w : Fin n // w ≠ u ∧ w ≠ v}, g w.1 := by
        intro g
        refine Finset.sum_bij
          (fun w hw ↦ ⟨w, (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
            (Finset.mem_erase.mp hw).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun w _ ↦ ⟨w.1, Finset.mem_erase.mpr ⟨w.2.2,
            Finset.mem_erase.mpr ⟨w.2.1, Finset.mem_univ _⟩⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have hS_u : ∑ w ∈ S, (if u ≠ w then f u w else 0) =
          ∑ w : {w : Fin n // w ≠ u ∧ w ≠ v}, f u w.1 := by
        rw [hS_sub]
        congr 1; ext w; simp [w.2.1.symm]
      have hS_v : ∑ w ∈ S, (if v ≠ w then f v w else 0) =
          ∑ w : {w : Fin n // w ≠ u ∧ w ≠ v}, f v w.1 := by
        rw [hS_sub]
        congr 1; ext w; simp [w.2.2.symm]
      have hS_u' : ∑ w ∈ S, (if w ≠ u then f w u else 0) =
          ∑ w : {w : Fin n // w ≠ u ∧ w ≠ v}, f u w.1 := by
        rw [hS_sub]
        congr 1; ext w; simp [w.2.1, hf_sym]
      have hS_v' : ∑ w ∈ S, (if w ≠ v then f w v else 0) =
          ∑ w : {w : Fin n // w ≠ u ∧ w ≠ v}, f v w.1 := by
        rw [hS_sub]
        congr 1; ext w; simp [w.2.2, hf_sym]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, huv, huv.symm, not_false_eq_true,
        Finset.sum_add_distrib, hSS, hS_u, hS_v, hS_u', hS_v', hf_sym v u]
      ring
    have hfinal : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i j else 0) =
        f u v + ∑ w : {w : Fin n // w ≠ u ∧ w ≠ v}, (f u w.1 + f v w.1) := by
      linarith
    rw [hfinal]
    have hfuv : f u v = d u v p - d u v q := by
      simp [f, xp, xq, insertPair, huv.symm]
    rw [hfuv]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [f, xp, xq, insertPair, huv.symm, w.2.1, w.2.2]
    ring
  -- Factor `plusPowVec n k` norm squared as `(k⁻¹)^n = (k⁻¹)^2 * (k⁻¹)^(n-2)`
  have hplus_prod : ∀ x y : Fin n → ZMod k,
      plusPowVec n k x * star (plusPowVec n k y) = ((k : ℂ)⁻¹) ^ n := by
    intro x y
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
    have hsq : ((Real.sqrt (k : ℝ) : ℂ)⁻¹ * (Real.sqrt (k : ℝ) : ℂ)⁻¹) = (k : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hkpos.le, Complex.ofReal_natCast]
    have hconj_inv : star ((Real.sqrt (k : ℝ) : ℂ)⁻¹) = (Real.sqrt (k : ℝ) : ℂ)⁻¹ := by
      rw [star_inv₀, RCLike.star_def, Complex.conj_ofReal]
    simp only [plusPowVec_apply, plusVec_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, star_pow, hconj_inv, ← mul_pow, hsq]
  -- Simplify each summand on RHS
  have hrhs :
      (∑ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
        preMixerState C_pair γ (insertPair u v p.1 p.2 z) *
          star (preMixerState C_pair γ (insertPair u v q.1 q.2 z))) =
      ((k : ℂ)⁻¹) ^ 2 *
        Complex.exp (I * (γ : ℂ) * (d u v p : ℂ)) *
        Complex.exp (-I * (γ : ℂ) * (d u v q : ℂ)) *
        ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v},
          (((k : ℂ)⁻¹) * ∑ a : ZMod k,
            Complex.exp (I * (γ : ℂ) * ((d u w.1 (p.1, a) + d v w.1 (p.2, a) : ℝ) : ℂ)) *
            Complex.exp (-I * (γ : ℂ) * ((d u w.1 (q.1, a) + d v w.1 (q.2, a) : ℝ) : ℂ))) := by
    have hcard_rest : Fintype.card {w : Fin n // w ≠ u ∧ w ≠ v} + 2 = n := by
      have hcard := Fintype.card_congr
        (Equiv.sumCompl (fun w : Fin n ↦ w = u ∨ w = v))
      have h2 : Fintype.card {w : Fin n // w = u ∨ w = v} = 2 := by
        let e2 : {w : Fin n // w = u ∨ w = v} ≃ Bool :=
          { toFun := fun w ↦ if w.1 = u then false else true
            invFun := fun b ↦ if b then ⟨v, Or.inr rfl⟩ else ⟨u, Or.inl rfl⟩
            left_inv := fun w ↦ by
              rcases w with ⟨w, rfl | rfl⟩
              · simp
              · simp [huv.symm]
            right_inv := fun b ↦ by cases b <;> simp [huv.symm] }
        rw [Fintype.card_congr e2, Fintype.card_bool]
      have hcompl : Fintype.card {w : Fin n // ¬ (w = u ∨ w = v)} =
          Fintype.card {w : Fin n // w ≠ u ∧ w ≠ v} := by
        refine Fintype.card_congr
          { toFun := fun w ↦ ⟨w.1, not_or.mp w.2⟩
            invFun := fun w ↦ ⟨w.1, not_or.mpr w.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [Fintype.card_sum, h2, hcompl, Fintype.card_fin] at hcard
      omega
    have hterm_z : ∀ z : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
        preMixerState C_pair γ (insertPair u v p.1 p.2 z) *
          star (preMixerState C_pair γ (insertPair u v q.1 q.2 z)) =
        ((k : ℂ)⁻¹) ^ 2 *
          Complex.exp (I * (γ : ℂ) * (d u v p : ℂ)) *
          Complex.exp (-I * (γ : ℂ) * (d u v q : ℂ)) *
          ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v},
            (((k : ℂ)⁻¹) *
              (Complex.exp (I * (γ : ℂ) * ((d u w.1 (p.1, z w) + d v w.1 (p.2, z w) : ℝ) : ℂ)) *
               Complex.exp (-I * (γ : ℂ) *
                 ((d u w.1 (q.1, z w) + d v w.1 (q.2, z w) : ℝ) : ℂ)))) := by
      intro z
      rw [hpre, hpre, star_mul', RCLike.star_def, ← Complex.exp_conj]
      have hconj_tot :
          (starRingEnd ℂ) (I * (γ : ℂ) * (totalE (insertPair u v q.1 q.2 z) : ℂ)) =
            -I * (γ : ℂ) * (totalE (insertPair u v q.1 q.2 z) : ℂ) := by
        simp [mul_assoc]
      rw [hconj_tot]
      have hmul_ord :
          Complex.exp (I * (γ : ℂ) * (totalE (insertPair u v p.1 p.2 z) : ℂ)) *
            plusPowVec n k (insertPair u v p.1 p.2 z) *
            (Complex.exp (-I * (γ : ℂ) * (totalE (insertPair u v q.1 q.2 z) : ℂ)) *
              (starRingEnd ℂ) (plusPowVec n k (insertPair u v q.1 q.2 z))) =
          (plusPowVec n k (insertPair u v p.1 p.2 z) *
            star (plusPowVec n k (insertPair u v q.1 q.2 z))) *
          Complex.exp (I * (γ : ℂ) *
            ((totalE (insertPair u v p.1 p.2 z) - totalE (insertPair u v q.1 q.2 z) : ℝ) : ℂ)) := by
        rw [RCLike.star_def]
        have hexp_comb :
            Complex.exp (I * (γ : ℂ) * (totalE (insertPair u v p.1 p.2 z) : ℂ)) *
              Complex.exp (-I * (γ : ℂ) * (totalE (insertPair u v q.1 q.2 z) : ℂ)) =
            Complex.exp (I * (γ : ℂ) *
              ((totalE (insertPair u v p.1 p.2 z) -
                totalE (insertPair u v q.1 q.2 z) : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1; push_cast; ring
        rw [← hexp_comb]; ring
      rw [hmul_ord, hplus_prod, hE_diff z]
      have hpow_n : ((k : ℂ)⁻¹) ^ n =
          ((k : ℂ)⁻¹) ^ Fintype.card {w : Fin n // w ≠ u ∧ w ≠ v} * ((k : ℂ)⁻¹) ^ 2 := by
        rw [← pow_add, hcard_rest]
      rw [hpow_n, Complex.ofReal_add, mul_add, Complex.exp_add,
        Complex.ofReal_sub, mul_sub, Complex.exp_sub, Complex.ofReal_sum, Finset.mul_sum,
        Complex.exp_sum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      have hsub_exp :
          Complex.exp (I * (γ : ℂ) * (d u v p : ℂ)) / Complex.exp (I * (γ : ℂ) * (d u v q : ℂ)) =
            Complex.exp (I * (γ : ℂ) * (d u v p : ℂ)) *
            Complex.exp (-I * (γ : ℂ) * (d u v q : ℂ)) := by
        rw [div_eq_mul_inv, ← Complex.exp_neg]
        congr 2; ring
      rw [hsub_exp]
      have hprod_exp :
          (∏ w : {w : Fin n // w ≠ u ∧ w ≠ v},
            Complex.exp (I * (γ : ℂ) *
              (((d u w.1 (p.1, z w) + d v w.1 (p.2, z w)) -
                (d u w.1 (q.1, z w) + d v w.1 (q.2, z w)) : ℝ) : ℂ))) =
          ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v},
            (Complex.exp (I * (γ : ℂ) * ((d u w.1 (p.1, z w) + d v w.1 (p.2, z w) : ℝ) : ℂ)) *
             Complex.exp (-I * (γ : ℂ) * ((d u w.1 (q.1, z w) + d v w.1 (q.2, z w) : ℝ) : ℂ))) := by
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hprod_exp]
      ring
    simp_rw [hterm_z, ← Finset.mul_sum]
    congr 1
    let g_fac : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k → ℂ := fun w a ↦
      ((k : ℂ)⁻¹) *
        (Complex.exp (I * (γ : ℂ) * ((d u w.1 (p.1, a) + d v w.1 (p.2, a) : ℝ) : ℂ)) *
         Complex.exp (-I * (γ : ℂ) * ((d u w.1 (q.1, a) + d v w.1 (q.2, a) : ℝ) : ℂ)))
    calc ∑ i : {w : Fin n // w ≠ u ∧ w ≠ v} → ZMod k,
            ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v}, g_fac w (i w)
        = ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v}, ∑ a : ZMod k, g_fac w a :=
          (Fintype.prod_sum g_fac).symm
      _ = ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v},
            (((k : ℂ)⁻¹) * ∑ a : ZMod k,
              Complex.exp (I * (γ : ℂ) * ((d u w.1 (p.1, a) + d v w.1 (p.2, a) : ℝ) : ℂ)) *
              Complex.exp (-I * (γ : ℂ) * ((d u w.1 (q.1, a) + d v w.1 (q.2, a) : ℝ) : ℂ))) := by
          refine Finset.prod_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hrhs]
  -- Match the list product over `ws` with the Finset product over `{w // w ≠ u ∧ w ≠ v}`
  have hlist_prod :
      (ws.map fun w ↦
        ((k : ℂ)⁻¹) * ∑ a : ZMod k,
          Complex.exp (I * (γ : ℂ) * ((d u w (p.1, a) + d v w (p.2, a) : ℝ) : ℂ)) *
          Complex.exp (-I * (γ : ℂ) * ((d u w (q.1, a) + d v w (q.2, a) : ℝ) : ℂ))).prod =
      ∏ w : {w : Fin n // w ≠ u ∧ w ≠ v},
        (((k : ℂ)⁻¹) * ∑ a : ZMod k,
          Complex.exp (I * (γ : ℂ) * ((d u w.1 (p.1, a) + d v w.1 (p.2, a) : ℝ) : ℂ)) *
          Complex.exp (-I * (γ : ℂ) * ((d u w.1 (q.1, a) + d v w.1 (q.2, a) : ℝ) : ℂ))) := by
    rw [← List.prod_toFinset _ hnodup]
    refine Finset.prod_bij (fun w hw ↦ ⟨w, (hmem w).mp (List.mem_toFinset.mp hw)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun w _ ↦ ⟨w.1, List.mem_toFinset.mpr ((hmem w.1).mpr w.2), rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hlist_prod]
  ring

/-- Dropping vertices `w` that do not interact with `u` or `v` leaves `simReducedDensity`
unchanged (`main.tex:748`), reducing the number of channel applications to at most `d_u + d_v`. -/
theorem simReducedDensity_filter_interacting {n k : ℕ} [NeZero k]
    (C_pair : Fin n → Fin n → Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ)
    (γ : ℝ) (u v : Fin n) (ws : List (Fin n)) (P : Fin n → Bool)
    (hP : ∀ w ∈ ws, P w = false → C_pair u w = 0 ∧ C_pair v w = 0) :
    simReducedDensity C_pair γ u v (ws.filter P) = simReducedDensity C_pair γ u v ws := by
  unfold simReducedDensity
  dsimp only
  suffices ∀ (l : List (Fin n)) (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ),
      (∀ w ∈ l, P w = false → C_pair u w = 0 ∧ C_pair v w = 0) →
      (l.filter P).foldl (fun acc w ↦ localChannel C_pair γ u v w acc) η =
        l.foldl (fun acc w ↦ localChannel C_pair γ u v w acc) η from
    this ws _ hP
  intro l
  induction l with
  | nil => intro η _; rfl
  | cons w t ih =>
    intro η hlt
    have ht : ∀ w' ∈ t, P w' = false → C_pair u w' = 0 ∧ C_pair v w' = 0 :=
      fun w' hw' ↦ hlt w' (List.mem_cons_of_mem w hw')
    cases hPw : P w with
    | true =>
      simp only [List.filter_cons, hPw, ↓reduceIte, List.foldl_cons]
      exact ih _ ht
    | false =>
      simp only [List.filter_cons, hPw, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
      obtain ⟨huw, hvw⟩ := hlt w (List.mem_cons_self ..) hPw
      rw [localChannel_eq_id_of_zero C_pair γ u v w huw hvw]
      exact ih _ ht

/-! ### Section 4.2: Simulating QAOA$_1$ for MAX-$k$-CUT (`main.tex:783-867`) -/

/-- Fourier-basis $2$-local edge operator `C_{u,v} = ∑_{a ∈ ZMod k} h_{u,v}(a) Z^a ⊗ Z^{-a}`
(`eq:hpqrdef`, `main.tex:793`). -/
noncomputable def fourierEdgeOp {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (u v : Fin n) : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  ∑ a : ZMod k, h u v a •
    (Matrix.diagonal (fun c : ZMod k ↦ omegaPow k (a * c)) ⊗ₖ
     Matrix.diagonal (fun d : ZMod k ↦ omegaPow k (-a * d)))

/-- Fourier transform `\hat{h}_{p,q}(b) = ∑_{a ∈ ZMod k} h_{p,q}(a) ω^{ab}` (`main.tex:812`). -/
noncomputable def hHat {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (p q : Fin n) (b : ZMod k) : ℂ :=
  ∑ a : ZMod k, h p q a * omegaPow k (a * b)

/-- Symmetry condition `eq:huvradj` (`main.tex:788`):
`\overline{h_{u,v}(r)} = h_{v,u}(r) = h_{u,v}(-r)`. -/
def IsHermitianFourierCoupling {n k : ℕ} (h : Fin n → Fin n → ZMod k → ℂ) : Prop :=
  (∀ u v r, star (h u v r) = h v u r) ∧ (∀ u v r, h v u r = h u v (-r))

/-- Under `IsHermitianFourierCoupling`, `\hat{h}_{p,q}(b)` is real-valued (`main.tex:809`). -/
theorem star_hHat {n k : ℕ} [NeZero k] {h : Fin n → Fin n → ZMod k → ℂ}
    (hh : IsHermitianFourierCoupling h) (p q : Fin n) (b : ZMod k) :
    star (hHat h p q b) = hHat h p q b := by
  unfold hHat
  rw [star_sum]
  refine Fintype.sum_equiv (Equiv.neg (ZMod k)) _ _ fun a ↦ ?_
  rw [star_mul', hh.1 p q a, hh.2 p q a, star_omegaPow]
  simp only [Equiv.neg_apply]
  congr 2; ring

/-- `fourierEdgeOp h p q` is diagonal with entries `\hat{h}_{p,q}(a - b)`. -/
theorem fourierEdgeOp_eq_diagonal {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (p q : Fin n) :
    fourierEdgeOp h p q =
      Matrix.diagonal (fun ab : ZMod k × ZMod k ↦ hHat h p q (ab.1 - ab.2)) := by
  classical
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [fourierEdgeOp, hHat, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hab : (a, b) = (a', b')
  · cases hab
    simp only [↓reduceIte]
    congr 1; ext r
    rw [← omegaPow_add]
    congr 2; ring
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hnot : ¬ (a = a' ∧ b = b') := fun ⟨h1, h2⟩ ↦ hab (Prod.ext h1 h2)
    by_cases ha : a = a'
    · have hb : b ≠ b' := fun hb ↦ hnot ⟨ha, hb⟩
      simp [hb]
    · simp [ha]

/-- `fourierEdgeOp` is Hermitian and swap-symmetric under `eq:huvradj` (`main.tex:795`). -/
theorem fourierEdgeOp_isHermitian {n k : ℕ} [NeZero k] {h : Fin n → Fin n → ZMod k → ℂ}
    (hh : IsHermitianFourierCoupling h) (p q : Fin n) :
    (fourierEdgeOp h p q).IsHermitian := by
  rw [fourierEdgeOp_eq_diagonal]
  classical
  ext ab cd
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h1 : ab = cd
  · subst h1; simp [star_hHat hh]
  · have h2 : cd ≠ ab := Ne.symm h1
    simp [h1, h2]

/-- Swap symmetry `C_{v,u} = SWAP C_{u,v} SWAP^\dagger` (`main.tex:795`). -/
theorem fourierEdgeOp_swap {n k : ℕ} [NeZero k] {h : Fin n → Fin n → ZMod k → ℂ}
    (hh : IsHermitianFourierCoupling h) (p q : Fin n) :
    swapMat k * fourierEdgeOp h p q * (swapMat k)ᴴ = fourierEdgeOp h q p := by
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [swapMat_conj_apply, fourierEdgeOp_eq_diagonal, fourierEdgeOp_eq_diagonal]
  classical
  simp only [Matrix.diagonal_apply]
  have hiff : ((b, a) = (d, c)) ↔ ((a, b) = (c, d)) := by
    constructor <;> intro h1 <;> exact Prod.ext (congrArg Prod.snd h1) (congrArg Prod.fst h1)
  by_cases hab : (a, b) = (c, d)
  · simp only [hab, hiff.mpr hab, ↓reduceIte]
    unfold hHat
    refine Fintype.sum_equiv (Equiv.neg (ZMod k)) _ _ fun r ↦ ?_
    simp only [Equiv.neg_apply]
    rw [hh.2 p q (-r), neg_neg]
    congr 2; ring
  · simp [hab, mt hiff.mp hab]

/-- Fourier coefficients `h_{u,v}(a) = (1/k) ∑_{b ∈ ZMod k} J_{u,v}(b) ω^{ab}` corresponding
to a projector coupling family `J` (`main.tex:798`). -/
noncomputable def couplingsToFourier {n k : ℕ} [NeZero k]
    (J : Fin n → Fin n → ZMod k → ℝ) (u v : Fin n) (a : ZMod k) : ℂ :=
  ((k : ℂ)⁻¹) * ∑ b : ZMod k, (J u v b : ℂ) * omegaPow k (a * b)

/-- Exact inversion: `\hat{h}_{u,v}(c) = J_{u,v}(-c)` (equivalently `fourierEdgeOp` recovers
`∑_b J_{u,v}(b) Π_{u,v}(b)`, `main.tex:797-802`). -/
theorem hHat_couplingsToFourier {n k : ℕ} [NeZero k]
    (J : Fin n → Fin n → ZMod k → ℝ) (u v : Fin n) (c : ZMod k) :
    hHat (couplingsToFourier J) u v c = (J u v (-c) : ℂ) := by
  unfold hHat couplingsToFourier
  calc ∑ a : ZMod k, ((k : ℂ)⁻¹ * ∑ b : ZMod k, (J u v b : ℂ) * omegaPow k (a * b)) *
          omegaPow k (a * c)
      = (k : ℂ)⁻¹ * ∑ b : ZMod k, (J u v b : ℂ) * ∑ a : ZMod k, omegaPow k (a * (b + c)) := by
        rw [Finset.mul_sum]
        conv_lhs =>
          arg 2; ext a
          rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1; ext b
        rw [Finset.mul_sum, Finset.mul_sum]
        congr 1; ext a
        rw [mul_add, omegaPow_add]; ring
    _ = (J u v (-c) : ℂ) := by
        simp_rw [sum_omegaPow_mul]
        rw [Finset.sum_eq_single (-c)]
        · have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
          simp only [neg_add_cancel, ↓reduceIte]
          field_simp [hkC]
        · intro b _ hb
          have hne : b + c ≠ 0 := fun h ↦ hb (eq_neg_of_add_eq_zero_left h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact diagonal matrix element
`⟨a, b | e^{-i γ C_{p,q}} | a, b⟩ = exp(-i γ \hat{h}_{p,q}(a - b))`
(`eq:matrixelementdiagonal`, `main.tex:805`). -/
theorem exp_fourierEdgeOp_apply {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (γ : ℝ) (p q : Fin n) (a b : ZMod k) :
    NormedSpace.exp ((-I * (γ : ℂ)) • fourierEdgeOp h p q) (a, b) (a, b) =
      Complex.exp (-I * (γ : ℂ) * hHat h p q (a - b)) := by
  rw [fourierEdgeOp_eq_diagonal]
  have hsmul :
      (-I * (γ : ℂ)) • Matrix.diagonal (fun xy : ZMod k × ZMod k ↦ hHat h p q (xy.1 - xy.2)) =
      Matrix.diagonal (fun xy : ZMod k × ZMod k ↦ -I * (γ : ℂ) * hHat h p q (xy.1 - xy.2)) := by
    ext x y
    classical
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  classical
  rw [hsmul, exp_diagonal_complex]
  simp only [Matrix.diagonal_apply, ↓reduceIte]

/-- Diagonal Kraus operator `D_w(a)` acting on two qudits by
`D_w(a)|c, d⟩ = exp(-i γ \hat{h}_{u,w}(c - a) - i γ \hat{h}_{v,w}(d - a))|c, d⟩`
(`eq:diagop`, `main.tex:820`). -/
noncomputable def krausDiag {n k : ℕ} [NeZero k] (h : Fin n → Fin n → ZMod k → ℂ)
    (γ : ℝ) (u v w : Fin n) (a : ZMod k) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  Matrix.diagonal fun cd ↦
    Complex.exp (-I * (γ : ℂ) * hHat h u w (cd.1 - a) - I * (γ : ℂ) * hHat h v w (cd.2 - a))

/-- Exact Kraus operator representation of the local channel `\mathcal{E}_w` (`eq:diagop`,
`main.tex:816-820`):
`\mathcal{E}_w(η) = (1/k) ∑_{a ∈ ZMod k} D_w(a) η D_w(a)ᴴ`. -/
theorem localChannel_fourier_eq_kraus {n k : ℕ} [NeZero k]
    {h : Fin n → Fin n → ZMod k → ℂ} (hh : IsHermitianFourierCoupling h)
    (γ : ℝ) (u v w : Fin n)
    (η : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    localChannel (fourierEdgeOp h) (-γ) u v w η =
      ((k : ℂ)⁻¹) • ∑ a : ZMod k, krausDiag h γ u v w a * η * (krausDiag h γ u v w a)ᴴ := by
  have hreal : ∀ p q b, ((hHat h p q b).re : ℂ) = hHat h p q b := by
    intro p q b
    have hs := star_hHat hh p q b
    rw [RCLike.star_def] at hs
    exact Complex.conj_eq_iff_re.mp hs
  have hC : fourierEdgeOp h = fun i j ↦
      Matrix.diagonal fun ab : ZMod k × ZMod k ↦ (((hHat h i j (ab.1 - ab.2)).re : ℝ) : ℂ) := by
    ext i j x y
    rw [fourierEdgeOp_eq_diagonal]
    classical
    simp only [Matrix.diagonal_apply]
    split_ifs <;> simp [hreal]
  ext p q
  rw [hC, localChannel_diagonal]
  simp only [Matrix.smul_apply, Matrix.sum_apply, krausDiag, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, RCLike.star_def, ← Complex.exp_conj,
    smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  congr 1; ext a
  have h1 :
      I * ((-γ : ℝ) : ℂ) * (((hHat h u w (p.1 - a)).re + (hHat h v w (p.2 - a)).re : ℝ) : ℂ) =
      -I * (γ : ℂ) * hHat h u w (p.1 - a) - I * (γ : ℂ) * hHat h v w (p.2 - a) := by
    push_cast; rw [hreal, hreal]; ring
  have h2 :
      -I * ((-γ : ℝ) : ℂ) * (((hHat h u w (q.1 - a)).re + (hHat h v w (q.2 - a)).re : ℝ) : ℂ) =
      (starRingEnd ℂ) (-I * (γ : ℂ) * hHat h u w (q.1 - a) -
        I * (γ : ℂ) * hHat h v w (q.2 - a)) := by
    push_cast
    simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, ← RCLike.star_def,
      star_hHat hh, hreal]
    ring
  rw [h1, h2]
  ring

/-! ### Two-Step Factored Conjugation and `O(k^5 (d_u + d_v))` Complexity (`main.tex:825-866`) -/

/-- First half of the factored $O(k^5)$ conjugation:
`η' = (B(β) ⊗ I) ρ (B(-β) ⊗ I)` computed via `k^2` conjugations of `k × k` blocks
`M'(a, b) = B(β) M(a, b) B(-β)` (`main.tex:840-848`). -/
noncomputable def blockLeftConj {k : ℕ} [NeZero k] (B : Matrix (ZMod k) (ZMod k) ℂ)
    (ρ : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  Matrix.of fun p q ↦
    (B * (Matrix.of fun i j ↦ ρ (i, p.2) (j, q.2)) * Bᴴ) p.1 q.1

/-- Second half of the factored $O(k^5)$ conjugation:
`η = (I ⊗ B(β)) η' (I ⊗ B(-β))` computed via `k^2` conjugations of `k × k` blocks
`L'(a, b) = B(β) L(a, b) B(-β)` (`main.tex:854-864`). -/
noncomputable def blockRightConj {k : ℕ} [NeZero k] (B : Matrix (ZMod k) (ZMod k) ℂ)
    (η' : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ :=
  Matrix.of fun p q ↦
    (B * (Matrix.of fun i j ↦ η' (p.1, i) (q.1, j)) * Bᴴ) p.2 q.2

/-- Exact equivalence of the two-step factored block conjugation with
`(B(β) ⊗ B(β)) ρ (B(-β) ⊗ B(-β))` (`main.tex:832-864`). -/
theorem blockRightConj_blockLeftConj_eq {k : ℕ} [NeZero k]
    (β : ZMod k → ℝ) (ρ : Matrix (ZMod k × ZMod k) (ZMod k × ZMod k) ℂ) :
    blockRightConj (mixerB k β) (blockLeftConj (mixerB k β) ρ) =
      (mixerB k β ⊗ₖ mixerB k β) * ρ * (mixerB k (-β) ⊗ₖ mixerB k (-β)) := by
  rw [mixerB_neg]
  ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
  simp only [blockRightConj, blockLeftConj, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  calc ∑ y₂ : ZMod k, ∑ x₂ : ZMod k, ∑ y₁ : ZMod k, ∑ x₁ : ZMod k,
          mixerB k β r₂ x₂ * (mixerB k β r₁ x₁ * ρ (x₁, x₂) (y₁, y₂) *
            star (mixerB k β c₁ y₁)) * star (mixerB k β c₂ y₂)
      = ∑ y₁ : ZMod k, ∑ y₂ : ZMod k, ∑ x₁ : ZMod k, ∑ x₂ : ZMod k,
          mixerB k β r₁ x₁ * mixerB k β r₂ x₂ * ρ (x₁, x₂) (y₁, y₂) *
            (star (mixerB k β c₁ y₁) * star (mixerB k β c₂ y₂)) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext x₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        congr 1; ext y₁
        rw [Finset.sum_comm]
        congr 1; ext y₂
        rw [Finset.sum_comm]
        congr 1; ext x₁; congr 1; ext x₂; ring

/-- Arithmetic operation count for the classical level-$1$ simulation algorithm on a pair
`(u, v)` of degrees `d_u, d_v`:
- `d_u + d_v` local Kraus channels `\mathcal{E}_w`, each summing `k` diagonal conjugations
  on a `k^2 × k^2` matrix (`k * k^4 = k^5` ops each),
- two factored block conjugations (`2 * k^2 * (2 * k^3) = 4 * k^5` ops), and
- trace inner product `Tr(η O)` (`k^4` ops).
Total is bounded by `5 * k^5 * (d_u + d_v + 1)` (`O(k^5 (d_u + d_v))`, `main.tex:677, 822, 866`). -/
def classicalSimOpCount (k d_u d_v : ℕ) : ℕ :=
  (d_u + d_v) * (k * k ^ 4) + 2 * (k ^ 2 * (2 * k ^ 3)) + k ^ 4

/-- Explicit `O(k^5 (d_u + d_v + 1))` upper bound on `classicalSimOpCount`
(`main.tex:677, 822, 866`). -/
theorem classicalSimOpCount_le (k d_u d_v : ℕ) (hk : 1 ≤ k) :
    classicalSimOpCount k d_u d_v ≤ 5 * k ^ 5 * (d_u + d_v + 1) := by
  unfold classicalSimOpCount
  have hk4 : k ^ 4 ≤ k ^ 5 := Nat.pow_le_pow_right hk (by omega)
  have h1 : k * k ^ 4 = k ^ 5 := by ring
  have h2 : 2 * (k ^ 2 * (2 * k ^ 3)) = 4 * k ^ 5 := by ring
  rw [h1, h2]
  have hstep : (d_u + d_v) * k ^ 5 + 4 * k ^ 5 + k ^ 4 ≤ (d_u + d_v + 5) * k ^ 5 := by
    have : (d_u + d_v) * k ^ 5 + 4 * k ^ 5 + k ^ 5 = (d_u + d_v + 5) * k ^ 5 := by ring
    omega
  have hstep2 : (d_u + d_v + 5) * k ^ 5 ≤ 5 * k ^ 5 * (d_u + d_v + 1) := by
    have : 5 * k ^ 5 * (d_u + d_v + 1) = (5 * (d_u + d_v) + 5) * k ^ 5 := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (by omega)
  exact hstep.trans hstep2

end Papers.arxiv_2011_13420

end
