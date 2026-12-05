module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Bobrow, Junjia Zhang, Yi Li, "Hund's
   coupling-assisted ferromagnetic percolation transition in a multiorbital flat band",
   arXiv:2011.10554 (v4), https://arxiv.org/abs/2011.10554, DOI:
   https://doi.org/10.1103/PhysRevB.104.064442. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Prod.Lex.Basic
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Fermionic Spin-1/2 Fock Space, Hund Singlet Projector, and Particle-Hole Symmetry

This module builds the canonical finite-mode spin-1/2 fermionic Fock space on top of
`TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates` and `TauCeti.LinearAlgebra.Matrix.Pauli`,
together with the general operator identities used in `arXiv:2011.10554v4`:

* Canonical creation and annihilation operators (`createOp`, `annihilateOp`) and their CAR.
* Hermitian inner product `fockInner` and positive semidefiniteness of `A† A`.
* Exact algebraic identity expressing the two-orbital Hund coupling `-J (S₁ · S₂ - n₁ n₂ / 4)` as
  `(J / 2) c†_{S=0} c_{S=0}` (Appendix C, `Eqs. (C1)–(C2)`).
* Particle-hole transformation `phConj` and its commutation with total spin `S²_tot`
  (Appendix B, `Eq. (B1)`).
* Connected-cluster spin symmetrization: pairwise spin-exchange invariance along edges of a
  graph implies invariance under all connected-component-preserving permutations.

## Main declarations

* `Papers.arxiv_2011_10554.Spin`: spin-1/2 projection (`up`, `down`).
* `Papers.arxiv_2011_10554.FockSpace`: complex fermionic Fock space `Finset (M × Spin) → ℂ`.
* `Papers.arxiv_2011_10554.createOp`, `Papers.arxiv_2011_10554.annihilateOp`: CAR operators.
* `Papers.arxiv_2011_10554.hundPairOp_eq_half_singlet`: Hund coupling singlet identity.
* `Papers.arxiv_2011_10554.phConj_totalSpinSq`: invariance of `S²_tot` under particle-hole map.
* `Papers.arxiv_2011_10554.invariant_of_edge_swap_invariant`: connected cluster spin symmetry.

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section III.B, Appendix B (`Eq. (B1)`, lines 575–589), and
  Appendix C (`Eqs. (C1)–(C2)`, lines 591–616), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate

/-- Spin-1/2 projection index (`↑` and `↓`). -/
inductive Spin : Type
  | up : Spin
  | down : Spin
  deriving DecidableEq, Repr

/-- Flip spin orientation (`↑ ↔ ↓`). -/
def Spin.flip : Spin → Spin
  | .up => .down
  | .down => .up

@[simp]
lemma Spin.flip_up : Spin.up.flip = Spin.down := by simp [Spin.flip]

@[simp]
lemma Spin.flip_down : Spin.down.flip = Spin.up := by simp [Spin.flip]

@[simp]
lemma Spin.flip_flip (σ : Spin) : σ.flip.flip = σ := by
  cases σ <;> simp

/-- Numeric index `0` for `up` and `1` for `down` (matching Pauli matrix indices `Fin 2`). -/
def Spin.toFin : Spin → Fin 2
  | .up => 0
  | .down => 1

/-- Inverse map from `Fin 2` to `Spin`. -/
def Spin.ofFin : Fin 2 → Spin
  | 0 => .up
  | 1 => .down

@[simp]
lemma Spin.toFin_up : Spin.up.toFin = 0 := by simp [Spin.toFin]

@[simp]
lemma Spin.toFin_down : Spin.down.toFin = 1 := by simp [Spin.toFin]

@[simp]
lemma Spin.ofFin_zero : Spin.ofFin 0 = .up := by simp [Spin.ofFin]

@[simp]
lemma Spin.ofFin_one : Spin.ofFin 1 = .down := by simp [Spin.ofFin]

@[simp]
lemma Spin.ofFin_toFin (σ : Spin) : Spin.ofFin σ.toFin = σ := by
  cases σ <;> simp

@[simp]
lemma Spin.toFin_ofFin (i : Fin 2) : (Spin.ofFin i).toFin = i := by
  fin_cases i <;> simp

/-- Equivalence between `Spin` and `Fin 2`. -/
def spinEquivFinTwo : Spin ≃ Fin 2 where
  toFun := Spin.toFin
  invFun := Spin.ofFin
  left_inv := Spin.ofFin_toFin
  right_inv := Spin.toFin_ofFin

@[simp]
lemma spinEquivFinTwo_apply (σ : Spin) : spinEquivFinTwo σ = σ.toFin := by
  simp [spinEquivFinTwo]

@[simp]
lemma spinEquivFinTwo_symm_apply (i : Fin 2) : spinEquivFinTwo.symm i = Spin.ofFin i := by
  simp [spinEquivFinTwo]

instance : Fintype Spin := Fintype.ofEquiv (Fin 2) spinEquivFinTwo.symm

instance : LinearOrder Spin := LinearOrder.lift' spinEquivFinTwo spinEquivFinTwo.injective

/-- Fermionic Fock space over a finite spatial-orbital mode set `M`, realized as exterior-algebra
coordinates `Finset (M × Spin) → ℂ`. -/
abbrev FockSpace (M : Type*) := Finset (M × Spin) → ℂ

/-- Linear algebra of Fock-space endomorphisms over `ℂ`. -/
abbrev FockOp (M : Type*) := Module.End ℂ (FockSpace M)

/-- Vacuum Fock state `|0⟩` (unit weight on `∅`, zero on all occupied configurations). -/
def vacuumState {M : Type*} [DecidableEq M] : FockSpace M :=
  fun s ↦ if s = ∅ then 1 else 0

/-- Completely filled Fock state `|F⟩` (unit weight on `Finset.univ`, zero elsewhere). -/
def filledState {M : Type*} [Fintype M] [DecidableEq M] : FockSpace M :=
  fun s ↦ if s = Finset.univ then 1 else 0

/-- Basis Fock state `|s⟩` supported on occupation set `s : Finset (M × Spin)`. -/
def basisState {M : Type*} [DecidableEq M] (s : Finset (M × Spin)) : FockSpace M :=
  fun t ↦ if t = s then 1 else 0

@[simp]
lemma vacuumState_apply {M : Type*} [DecidableEq M] (s : Finset (M × Spin)) :
    (vacuumState : FockSpace M) s = if s = ∅ then 1 else 0 := by
  simp [vacuumState]

@[simp]
lemma filledState_apply {M : Type*} [Fintype M] [DecidableEq M] (s : Finset (M × Spin)) :
    (filledState : FockSpace M) s = if s = Finset.univ then 1 else 0 := by
  simp [filledState]

@[simp]
lemma basisState_apply {M : Type*} [DecidableEq M] (s t : Finset (M × Spin)) :
    (basisState s : FockSpace M) t = if t = s then 1 else 0 := by
  simp [basisState]

section BasicOperators

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- Lexicographic linear order on `(M × Spin)` matching `Finset` decidable equality. -/
local instance instLinearOrderModeSpin : LinearOrder (M × Spin) :=
  let lo := LinearOrder.lift' toLex toLex.injective
  { lo with
    toDecidableEq := instDecidableEqProd
    compare_eq_compareOfLessAndEq := fun a b ↦ by
      have h := lo.compare_eq_compareOfLessAndEq a b
      convert h }

/-- Canonical standard basis of the single-particle space `(N × Spin) → ℂ`. -/
noncomputable def modeSpinBasis (N : Type*) [Fintype N] :
    Module.Basis (N × Spin) ℂ ((N × Spin) → ℂ) :=
  Pi.basisFun ℂ (N × Spin)

/-- Fermionic creation operator `c†_{m, σ}` on `FockSpace M`. -/
noncomputable def createOp (m : M) (σ : Spin) : FockOp M :=
  (modeSpinBasis M).exteriorCreation (m, σ)

/-- Fermionic annihilation operator `c_{m, σ}` on `FockSpace M`. -/
noncomputable def annihilateOp (m : M) (σ : Spin) : FockOp M :=
  (modeSpinBasis M).exteriorContraction (m, σ)

lemma createOp_def (m : M) (σ : Spin) :
    createOp m σ = (modeSpinBasis M).exteriorCreation (m, σ) := by
  simp [createOp]

lemma annihilateOp_def (m : M) (σ : Spin) :
    annihilateOp m σ = (modeSpinBasis M).exteriorContraction (m, σ) := by
  simp [annihilateOp]

/-- Canonical anticommutation relation `{c†_{m₁,σ₁}, c_{m₂,σ₂}} = δ_{(m₁,σ₁),(m₂,σ₂)}`. -/
theorem createOp_mul_annihilateOp_add_swap (m₁ m₂ : M) (σ₁ σ₂ : Spin) :
    (createOp m₁ σ₁ : FockOp M) * annihilateOp m₂ σ₂ +
        annihilateOp m₂ σ₂ * createOp m₁ σ₁ =
      if (m₁, σ₁) = (m₂, σ₂) then 1 else 0 := by
  unfold createOp annihilateOp
  convert (modeSpinBasis M).exteriorCreation_mul_exteriorContraction_add_swap (m₁, σ₁) (m₂, σ₂)

/-- Creation operators anticommute: `c†_{m₁,σ₁} c†_{m₂,σ₂} + c†_{m₂,σ₂} c†_{m₁,σ₁} = 0`. -/
theorem createOp_mul_createOp_add_swap (m₁ m₂ : M) (σ₁ σ₂ : Spin) :
    (createOp m₁ σ₁ : FockOp M) * createOp m₂ σ₂ + createOp m₂ σ₂ * createOp m₁ σ₁ = 0 :=
  (modeSpinBasis M).exteriorCreation_mul_exteriorCreation_add_swap (m₁, σ₁) (m₂, σ₂)

/-- Annihilation operators anticommute: `c_{m₁,σ₁} c_{m₂,σ₂} + c_{m₂,σ₂} c_{m₁,σ₁} = 0`. -/
theorem annihilateOp_mul_annihilateOp_add_swap (m₁ m₂ : M) (σ₁ σ₂ : Spin) :
    (annihilateOp m₁ σ₁ : FockOp M) * annihilateOp m₂ σ₂ +
        annihilateOp m₂ σ₂ * annihilateOp m₁ σ₁ = 0 :=
  (modeSpinBasis M).exteriorContraction_mul_exteriorContraction_add_swap (m₁, σ₁) (m₂, σ₂)

/-- Square of a creation operator vanishes: `c†_{m,σ} c†_{m,σ} = 0`. -/
theorem createOp_mul_self (m : M) (σ : Spin) :
    (createOp m σ : FockOp M) * createOp m σ = 0 := by
  have h := createOp_mul_createOp_add_swap (M := M) m m σ σ
  refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
  have hs := congrFun (LinearMap.congr_fun h ψ) s
  simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.zero_apply, Pi.zero_apply] at hs
  set a : ℂ := (createOp m σ * createOp m σ) ψ s
  change a = 0
  linear_combination (1 / 2 : ℂ) * hs

/-- Square of an annihilation operator vanishes: `c_{m,σ} c_{m,σ} = 0`. -/
theorem annihilateOp_mul_self (m : M) (σ : Spin) :
    (annihilateOp m σ : FockOp M) * annihilateOp m σ = 0 := by
  have h := annihilateOp_mul_annihilateOp_add_swap (M := M) m m σ σ
  refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
  have hs := congrFun (LinearMap.congr_fun h ψ) s
  simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.zero_apply, Pi.zero_apply] at hs
  set a : ℂ := (annihilateOp m σ * annihilateOp m σ) ψ s
  change a = 0
  linear_combination (1 / 2 : ℂ) * hs

/-- Annihilation operators annihilate the vacuum: `c_{m,σ} |0⟩ = 0`. -/
@[simp]
theorem annihilateOp_vacuumState (m : M) (σ : Spin) :
    annihilateOp m σ (vacuumState : FockSpace M) = 0 := by
  ext s
  simp only [annihilateOp, Module.Basis.exteriorContraction_apply, vacuumState_apply, Pi.zero_apply]
  split_ifs with hm hins
  · rfl
  · exact absurd hins (by simp)
  · simp

/-- Creation operators annihilate the completely filled state: `c†_{m,σ} |F⟩ = 0`. -/
@[simp]
theorem createOp_filledState (m : M) (σ : Spin) :
    createOp m σ (filledState : FockSpace M) = 0 := by
  ext s
  simp only [createOp, Module.Basis.exteriorCreation_apply, filledState_apply, Pi.zero_apply]
  split_ifs with hm hErase
  · exfalso
    have hmem : (m, σ) ∈ Finset.univ := Finset.mem_univ _
    rw [← hErase] at hmem
    exact Finset.notMem_erase _ _ hmem
  · exact smul_zero _
  · rfl

/-- Mode-spin number operator `n_{m,σ} = c†_{m,σ} c_{m,σ}`. -/
noncomputable def numOp (m : M) (σ : Spin) : FockOp M :=
  createOp m σ * annihilateOp m σ

/-- Definitional expansion of `numOp`. -/
lemma numOp_def (m : M) (σ : Spin) :
    numOp m σ = createOp m σ * annihilateOp m σ := by
  simp [numOp]

/-- Coordinate action of `n_{m,σ}`. -/
@[simp]
theorem numOp_apply (m : M) (σ : Spin) (ψ : FockSpace M) (s : Finset (M × Spin)) :
    numOp m σ ψ s = if (m, σ) ∈ s then ψ s else 0 := by
  unfold numOp createOp annihilateOp
  convert (modeSpinBasis M).exteriorCreation_mul_exteriorContraction_self_apply (m, σ) ψ s

/-- Spatial-orbital total number operator `n_m = n_{m,↑} + n_{m,↓}`. -/
noncomputable def siteNumOp (m : M) : FockOp M :=
  numOp m .up + numOp m .down

/-- Total particle number operator `N̂ = ∑_{m,σ} n_{m,σ}`. -/
noncomputable def totalNumOp (N : Type*) [Fintype N] [LinearOrder N] : FockOp N :=
  ∑ m : N, siteNumOp m

/-- On an occupation basis state `|s⟩`, `N̂ |s⟩ = |s| • |s⟩`. -/
theorem totalNumOp_basisState (s : Finset (M × Spin)) :
    totalNumOp M (basisState s) = (s.card : ℂ) • basisState s := by
  ext t
  simp only [totalNumOp, siteNumOp, LinearMap.sum_apply, LinearMap.add_apply,
    basisState_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte, mul_one]
    have hc : (t.card : ℂ) = ∑ x : M × Spin, if x ∈ t then (1 : ℂ) else 0 := by simp
    rw [Finset.sum_apply, hc]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Pi.add_apply, numOp_apply, basisState_apply, ↓reduceIte,
      ← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
    simp [spinEquivFinTwo, add_comm]
  · simp [hts, numOp_apply]

/-- Standard sesquilinear inner product `⟪φ, ψ⟫ = ∑ s, conj (φ s) * ψ s` on `FockSpace M`. -/
def fockInner (φ ψ : FockSpace M) : ℂ :=
  ∑ s : Finset (M × Spin), conj (φ s) * ψ s

omit [LinearOrder M] in
@[simp]
lemma fockInner_self_re_nonneg (ψ : FockSpace M) : 0 ≤ (fockInner ψ ψ).re := by
  unfold fockInner
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

omit [LinearOrder M] in
theorem fockInner_self_eq_zero_iff (ψ : FockSpace M) : fockInner ψ ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    have hre : (fockInner ψ ψ).re = 0 := by rw [h, zero_re]
    unfold fockInner at hre
    rw [Complex.re_sum] at hre
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ by
      rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _).mp hre
    ext s
    have hs := hall s (Finset.mem_univ s)
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_zero] at hs
    exact hs
  · rintro rfl
    simp [fockInner]

/-- `annihilateOp m σ` is the Hermitian adjoint of `createOp m σ` under `fockInner`. -/
theorem fockInner_createOp_left (m : M) (σ : Spin) (φ ψ : FockSpace M) :
    fockInner (createOp m σ φ) ψ = fockInner φ (annihilateOp m σ ψ) := by
  unfold fockInner createOp annihilateOp
  have hreal : ∀ (c : ℤˣ) (z : ℂ), conj (c • z) = c • conj z := by
    intro c z
    rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]
  have htrans := (modeSpinBasis M).sum_exteriorCreation_apply_mul (m, σ) (fun s ↦ conj (φ s)) ψ
  have hlhs : (∑ s, conj ((modeSpinBasis M).exteriorCreation (m, σ) φ s) * ψ s) =
      ∑ s, (modeSpinBasis M).exteriorCreation (m, σ) (fun t ↦ conj (φ t)) s * ψ s := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Module.Basis.exteriorCreation_apply]
    split_ifs <;> simp [hreal]
  rw [hlhs, htrans]

omit [LinearOrder M] in
/-- Adjoint pair expectation `⟪(Adj * A) ψ, ψ⟫ = ⟪A ψ, A ψ⟫`. -/
theorem fockInner_adjoint_pair_left (A Adj : FockOp M)
    (hadj : ∀ φ ψ, fockInner (Adj φ) ψ = fockInner φ (A ψ)) (ψ : FockSpace M) :
    fockInner ((Adj * A) ψ) ψ = fockInner (A ψ) (A ψ) := by
  rw [mul_apply_eq_comp, hadj]

/-- Double-occupancy penalty `n_{m,↑} n_{m,↓}` equals `(c_{m,↓} c_{m,↑})† (c_{m,↓} c_{m,↑})`. -/
theorem hubbardPairOp_eq_adjoint_pair (m : M) :
    (numOp m .up : FockOp M) * numOp m .down =
      (createOp m .up * createOp m .down) * (annihilateOp m .down * annihilateOp m .up) := by
  have hcomm : (annihilateOp m .up : FockOp M) * createOp m .down =
      -(createOp m .down * annihilateOp m .up) := by
    have h := createOp_mul_annihilateOp_add_swap (M := M) m m .down .up
    simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_right h
  calc
    (numOp m .up : FockOp M) * numOp m .down
        = createOp m .up * (annihilateOp m .up * createOp m .down) * annihilateOp m .down := by
          simp only [numOp, mul_assoc]
    _ = createOp m .up * (-(createOp m .down * annihilateOp m .up)) * annihilateOp m .down := by
          rw [hcomm]
    _ = -(createOp m .up * createOp m .down * (annihilateOp m .up * annihilateOp m .down)) := by
          simp only [mul_neg, neg_mul, mul_assoc]
    _ = (createOp m .up * createOp m .down) * (annihilateOp m .down * annihilateOp m .up) := by
          have ha := annihilateOp_mul_annihilateOp_add_swap (M := M) m m .up .down
          have ha' : (annihilateOp m .up : FockOp M) * annihilateOp m .down =
              -(annihilateOp m .down * annihilateOp m .up) := eq_neg_of_add_eq_zero_left ha
          rw [ha', mul_neg, neg_neg]

/-- Zero double-occupancy on mode `m` is equivalent to `c_{m,↑} c_{m,↓} ψ = 0`. -/
theorem hubbardPairOp_apply_eq_zero_iff (m : M) (ψ : FockSpace M) :
    (numOp m .up * numOp m .down) ψ = 0 ↔
      annihilateOp m .up (annihilateOp m .down ψ) = 0 := by
  rw [hubbardPairOp_eq_adjoint_pair]
  have hadj : ∀ φ₁ φ₂ : FockSpace M,
      fockInner ((createOp m .up * createOp m .down) φ₁) φ₂ =
        fockInner φ₁ ((annihilateOp m .down * annihilateOp m .up) φ₂) := by
    intro φ₁ φ₂
    simp only [mul_apply_eq_comp]
    rw [fockInner_createOp_left, fockInner_createOp_left]
  have hanti : (annihilateOp m .down : FockOp M) * annihilateOp m .up =
      -(annihilateOp m .up * annihilateOp m .down) :=
    eq_neg_of_add_eq_zero_right (annihilateOp_mul_annihilateOp_add_swap m m .up .down)
  constructor
  · intro h
    have h0 : fockInner ((createOp m .up * createOp m .down)
        ((annihilateOp m .down * annihilateOp m .up) ψ)) ψ = 0 := by
      have hmul : ((createOp m .up * createOp m .down) *
          (annihilateOp m .down * annihilateOp m .up)) ψ =
          (createOp m .up * createOp m .down)
            ((annihilateOp m .down * annihilateOp m .up) ψ) := rfl
      rw [← hmul, h]
      simp [fockInner]
    rw [hadj, fockInner_self_eq_zero_iff, hanti, LinearMap.neg_apply,
      mul_apply_eq_comp, neg_eq_zero] at h0
    exact h0
  · intro h
    have hmul : ((createOp m .up * createOp m .down) *
        (annihilateOp m .down * annihilateOp m .up)) ψ =
        (createOp m .up * createOp m .down)
          ((annihilateOp m .down * annihilateOp m .up) ψ) := rfl
    rw [hmul, hanti]
    change (createOp m .up) ((createOp m .down)
      (-(annihilateOp m .up (annihilateOp m .down ψ)))) = 0
    rw [h, neg_zero, map_zero, map_zero]

/-! ### Spin Operators and Hund's Coupling Singlet Identity (Appendix C) -/

/-- Spin-1/2 operator `S^i_m = (1/2) ∑_{μ,ν} c†_{m,μ} σ^i_{μν} c_{m,ν}` at mode `m` using
`TauCeti.pauli`. -/
noncomputable def spinOp (m : M) (i : Fin 3) : FockOp M :=
  ((1 / 2 : ℝ) : ℂ) • ∑ μ : Spin, ∑ ν : Spin,
    (TauCeti.pauli (Pi.single i 1) μ.toFin ν.toFin) • (createOp m μ * annihilateOp m ν)

/-- Inter-orbital spin-singlet annihilation operator
`c_{m₁,m₂,S=0} = c_{m₁,↑} c_{m₂,↓} - c_{m₁,↓} c_{m₂,↑}`. -/
noncomputable def singletAnnihilate (m₁ m₂ : M) : FockOp M :=
  annihilateOp m₁ .up * annihilateOp m₂ .down - annihilateOp m₁ .down * annihilateOp m₂ .up

/-- Inter-orbital spin-singlet creation operator
`c†_{m₁,m₂,S=0} = c†_{m₂,↓} c†_{m₁,↑} - c†_{m₂,↑} c†_{m₁,↓}`. -/
noncomputable def singletCreate (m₁ m₂ : M) : FockOp M :=
  createOp m₂ .down * createOp m₁ .up - createOp m₂ .up * createOp m₁ .down

/-- Definitional expansion of `singletAnnihilate`. -/
lemma singletAnnihilate_def (m₁ m₂ : M) :
    singletAnnihilate m₁ m₂ =
      annihilateOp m₁ .up * annihilateOp m₂ .down -
        annihilateOp m₁ .down * annihilateOp m₂ .up := by
  simp [singletAnnihilate]

/-- Definitional expansion of `singletCreate`. -/
lemma singletCreate_def (m₁ m₂ : M) :
    singletCreate m₁ m₂ =
      createOp m₂ .down * createOp m₁ .up - createOp m₂ .up * createOp m₁ .down := by
  simp [singletCreate]

/-- Hund's coupling operator `-J (S_{m₁} · S_{m₂} - (1/4) n_{m₁} n_{m₂})` on two distinct orbitals
`m₁ ≠ m₂`. -/
noncomputable def hundPairOp (J : ℝ) (m₁ m₂ : M) : FockOp M :=
  ((-J : ℝ) : ℂ) • (∑ i : Fin 3, spinOp m₁ i * spinOp m₂ i -
    ((1 / 4 : ℝ) : ℂ) • (siteNumOp m₁ * siteNumOp m₂))

/-- **Appendix C (`Eqs. (C1)–(C2)`)**: For distinct orbitals `m₁ ≠ m₂`, Hund's coupling equals
`(J / 2) c†_{m₁,m₂,S=0} c_{m₁,m₂,S=0}`. -/
theorem hundPairOp_eq_half_singlet (J : ℝ) {m₁ m₂ : M} (hm : m₁ ≠ m₂) :
    hundPairOp J m₁ m₂ = ((J / 2 : ℝ) : ℂ) • (singletCreate m₁ m₂ * singletAnnihilate m₁ m₂) := by
  have hc_comm : ∀ (σ₁ σ₂ : Spin),
      (annihilateOp m₁ σ₁ : FockOp M) * createOp m₂ σ₂ =
        -(createOp m₂ σ₂ * annihilateOp m₁ σ₁) := by
    intro σ₁ σ₂
    have h := createOp_mul_annihilateOp_add_swap (M := M) m₂ m₁ σ₂ σ₁
    have hne : (m₂, σ₂) ≠ (m₁, σ₁) := fun h' ↦ hm (congrArg Prod.fst h').symm
    simp only [hne, ↓reduceIte] at h
    exact eq_neg_of_add_eq_zero_right h
  have hcc_comm : ∀ (σ₁ σ₂ : Spin),
      (createOp m₁ σ₁ : FockOp M) * createOp m₂ σ₂ = -(createOp m₂ σ₂ * createOp m₁ σ₁) := by
    intro σ₁ σ₂
    exact eq_neg_of_add_eq_zero_left (createOp_mul_createOp_add_swap m₁ m₂ σ₁ σ₂)
  have haa_comm : ∀ (σ₁ σ₂ : Spin),
      (annihilateOp m₁ σ₁ : FockOp M) * annihilateOp m₂ σ₂ =
        -(annihilateOp m₂ σ₂ * annihilateOp m₁ σ₁) := by
    intro σ₁ σ₂
    exact eq_neg_of_add_eq_zero_left (annihilateOp_mul_annihilateOp_add_swap m₁ m₂ σ₁ σ₂)
  have hspin_sum : (∑ μ : Spin, ∑ ν : Spin,
      (TauCeti.pauli (Pi.single 0 1) μ.toFin ν.toFin) • (createOp m₁ μ * annihilateOp m₁ ν)) =
      createOp m₁ .up * annihilateOp m₁ .down + createOp m₁ .down * annihilateOp m₁ .up := by
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
    simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
      Fin.sum_univ_two]
    simp [TauCeti.pauli_apply]
  have hspin_y : (∑ μ : Spin, ∑ ν : Spin,
      (TauCeti.pauli (Pi.single 1 1) μ.toFin ν.toFin) • (createOp m₁ μ * annihilateOp m₁ ν)) =
      (-I) • (createOp m₁ .up * annihilateOp m₁ .down) +
        I • (createOp m₁ .down * annihilateOp m₁ .up) := by
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
    simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
      Fin.sum_univ_two]
    simp [TauCeti.pauli_apply]
  have hspin_z : (∑ μ : Spin, ∑ ν : Spin,
      (TauCeti.pauli (Pi.single 2 1) μ.toFin ν.toFin) • (createOp m₁ μ * annihilateOp m₁ ν)) =
      numOp m₁ .up - numOp m₁ .down := by
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
    simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
      Fin.sum_univ_two]
    simp [TauCeti.pauli_apply, numOp, sub_eq_add_neg]
  have hspin2_x : (∑ μ : Spin, ∑ ν : Spin,
      (TauCeti.pauli (Pi.single 0 1) μ.toFin ν.toFin) • (createOp m₂ μ * annihilateOp m₂ ν)) =
      createOp m₂ .up * annihilateOp m₂ .down + createOp m₂ .down * annihilateOp m₂ .up := by
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
    simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
      Fin.sum_univ_two]
    simp [TauCeti.pauli_apply]
  have hspin2_y : (∑ μ : Spin, ∑ ν : Spin,
      (TauCeti.pauli (Pi.single 1 1) μ.toFin ν.toFin) • (createOp m₂ μ * annihilateOp m₂ ν)) =
      (-I) • (createOp m₂ .up * annihilateOp m₂ .down) +
        I • (createOp m₂ .down * annihilateOp m₂ .up) := by
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
    simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
      Fin.sum_univ_two]
    simp [TauCeti.pauli_apply]
  have hspin2_z : (∑ μ : Spin, ∑ ν : Spin,
      (TauCeti.pauli (Pi.single 2 1) μ.toFin ν.toFin) • (createOp m₂ μ * annihilateOp m₂ ν)) =
      numOp m₂ .up - numOp m₂ .down := by
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
    simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
    rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
      Fin.sum_univ_two]
    simp [TauCeti.pauli_apply, numOp, sub_eq_add_neg]
  have hS0 : spinOp m₁ 0 = ((1 / 2 : ℝ) : ℂ) •
      (createOp m₁ .up * annihilateOp m₁ .down + createOp m₁ .down * annihilateOp m₁ .up) := by
    rw [spinOp, hspin_sum]
  have hS1 : spinOp m₁ 1 = ((1 / 2 : ℝ) : ℂ) •
      ((-I) • (createOp m₁ .up * annihilateOp m₁ .down) +
        I • (createOp m₁ .down * annihilateOp m₁ .up)) := by
    rw [spinOp, hspin_y]
  have hS2 : spinOp m₁ 2 = ((1 / 2 : ℝ) : ℂ) • (numOp m₁ .up - numOp m₁ .down) := by
    rw [spinOp, hspin_z]
  have hT0 : spinOp m₂ 0 = ((1 / 2 : ℝ) : ℂ) •
      (createOp m₂ .up * annihilateOp m₂ .down + createOp m₂ .down * annihilateOp m₂ .up) := by
    rw [spinOp, hspin2_x]
  have hT1 : spinOp m₂ 1 = ((1 / 2 : ℝ) : ℂ) •
      ((-I) • (createOp m₂ .up * annihilateOp m₂ .down) +
        I • (createOp m₂ .down * annihilateOp m₂ .up)) := by
    rw [spinOp, hspin2_y]
  have hT2 : spinOp m₂ 2 = ((1 / 2 : ℝ) : ℂ) • (numOp m₂ .up - numOp m₂ .down) := by
    rw [spinOp, hspin2_z]
  have hdot : ∑ i : Fin 3, spinOp m₁ i * spinOp m₂ i =
      ((1 / 4 : ℝ) : ℂ) • ((numOp m₁ .up - numOp m₁ .down) * (numOp m₂ .up - numOp m₂ .down) +
        (2 : ℂ) • (createOp m₁ .up * annihilateOp m₁ .down *
          (createOp m₂ .down * annihilateOp m₂ .up) +
          createOp m₁ .down * annihilateOp m₁ .up *
          (createOp m₂ .up * annihilateOp m₂ .down))) := by
    rw [Fin.sum_univ_three, hS0, hS1, hS2, hT0, hT1, hT2]
    refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      mul_apply_eq_comp, map_add, map_sub, map_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, ofReal_div, ofReal_one, ofReal_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hreorder : ∀ (μ ν α β : Spin),
      (createOp m₁ μ * annihilateOp m₁ ν) * (createOp m₂ α * annihilateOp m₂ β) =
        (createOp m₂ α * createOp m₁ μ) * (annihilateOp m₁ ν * annihilateOp m₂ β) := by
    intro μ ν α β
    calc
      (createOp m₁ μ * annihilateOp m₁ ν) * (createOp m₂ α * annihilateOp m₂ β)
          = createOp m₁ μ * (annihilateOp m₁ ν * createOp m₂ α) * annihilateOp m₂ β := by
            simp only [mul_assoc]
      _ = createOp m₁ μ * (-(createOp m₂ α * annihilateOp m₁ ν)) * annihilateOp m₂ β := by
            rw [hc_comm]
      _ = (-(createOp m₁ μ * createOp m₂ α)) * (annihilateOp m₁ ν * annihilateOp m₂ β) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = (createOp m₂ α * createOp m₁ μ) * (annihilateOp m₁ ν * annihilateOp m₂ β) := by
            rw [hcc_comm, neg_neg]
  have hnum_prod : siteNumOp m₁ * siteNumOp m₂ =
      numOp m₁ .up * numOp m₂ .up + numOp m₁ .up * numOp m₂ .down +
        numOp m₁ .down * numOp m₂ .up + numOp m₁ .down * numOp m₂ .down := by
    simp only [siteNumOp, add_mul, mul_add]
    abel
  rw [hundPairOp, hdot, hnum_prod]
  simp only [numOp, singletCreate, singletAnnihilate, sub_mul, mul_sub] at *
  rw [hreorder .up .up .up .up, hreorder .up .up .down .down,
    hreorder .down .down .up .up, hreorder .down .down .down .down,
    hreorder .up .down .down .up, hreorder .down .up .up .down]
  rw [haa_comm .up .down, haa_comm .down .up]
  refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, LinearMap.neg_apply, map_neg, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, Pi.neg_apply, smul_eq_mul, ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat]
  ring

/-- `singletCreate m₁ m₂` is the Hermitian adjoint of `singletAnnihilate m₁ m₂`. -/
theorem fockInner_singletCreate_left (m₁ m₂ : M) (φ ψ : FockSpace M) :
    fockInner (singletCreate m₁ m₂ φ) ψ = fockInner φ (singletAnnihilate m₁ m₂ ψ) := by
  have ha1 := fockInner_createOp_left m₂ .down (createOp m₁ .up φ) ψ
  have hb1 := fockInner_createOp_left m₁ .up φ (annihilateOp m₂ .down ψ)
  have ha2 := fockInner_createOp_left m₂ .up (createOp m₁ .down φ) ψ
  have hb2 := fockInner_createOp_left m₁ .down φ (annihilateOp m₂ .up ψ)
  simp only [singletCreate, singletAnnihilate, LinearMap.sub_apply, mul_apply_eq_comp,
    fockInner, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib] at *
  rw [ha1, hb1, ha2, hb2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Hund's coupling operator vanishes on `ψ` (`J > 0`, `m₁ ≠ m₂`) iff
`singletAnnihilate m₁ m₂ ψ = 0`. -/
theorem hundPairOp_apply_eq_zero_iff {J : ℝ} (hJ : 0 < J) {m₁ m₂ : M} (hm : m₁ ≠ m₂)
    (ψ : FockSpace M) :
    hundPairOp J m₁ m₂ ψ = 0 ↔ singletAnnihilate m₁ m₂ ψ = 0 := by
  rw [hundPairOp_eq_half_singlet J hm, LinearMap.smul_apply]
  have hJ2 : (((J / 2 : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast (half_pos hJ).ne'
  rw [smul_eq_zero, or_iff_right hJ2]
  constructor
  · intro h
    have h0 : fockInner ((singletCreate m₁ m₂ * singletAnnihilate m₁ m₂) ψ) ψ = 0 := by
      rw [h]
      simp [fockInner]
    rw [mul_apply_eq_comp, fockInner_singletCreate_left, fockInner_self_eq_zero_iff] at h0
    exact h0
  · intro h
    rw [mul_apply_eq_comp, h, map_zero]

/-! ### Particle-Hole Transformation and Commutation with Total Spin (Appendix B) -/

/-- Parity sign `(-1)^{∑_{a ∈ s} #{b : b < a}}` for particle-hole conjugation on
`Finset (M × Spin)`. -/
private def phSign (s : Finset (M × Spin)) : ℤˣ :=
  (-1 : ℤˣ) ^ (∑ a ∈ s,
    (@Finset.filter (M × Spin) (fun b ↦ @LT.lt _ instLinearOrderModeSpin.toLT b a)
      (fun b ↦ instLinearOrderModeSpin.toDecidableLT b a) Finset.univ).card)

private lemma phSign_insert {x : M × Spin} {t : Finset (M × Spin)} (hx : x ∉ t) :
    phSign (insert x t) =
      (-1 : ℤˣ) ^ (@Finset.filter (M × Spin) (fun b ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x)
        (fun b ↦ instLinearOrderModeSpin.toDecidableLT b x) Finset.univ).card *
        phSign t := by
  simp only [phSign, Finset.sum_insert hx, pow_add]

private lemma basisEraseSign_mul_phSign {x : M × Spin} {s : Finset (M × Spin)} (hx : x ∈ s) :
    TauCeti.ExteriorAlgebra.basisEraseSign x s *
        TauCeti.ExteriorAlgebra.basisEraseSign x (insert x sᶜ) =
      phSign s * phSign (s.erase x) := by
  let _instDec : DecidableRel (@LT.lt (M × Spin) instLinearOrderModeSpin.toLT) :=
    instLinearOrderModeSpin.toDecidableLT
  have hs_eq : s = insert x (s.erase x) := (Finset.insert_erase hx).symm
  have hpart :
      (s.filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x)).card +
      (sᶜ.filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x)).card =
      (Finset.univ.filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x)).card := by
    have hdisj : Disjoint
        (s.filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x))
        (sᶜ.filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      exact Finset.mem_compl.mp (Finset.mem_filter.mp hb2).1 (Finset.mem_filter.mp hb1).1
    have hunion :
        s.filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x) ∪
        sᶜ.filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x) =
        Finset.univ.filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x) := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      tauto
    convert congrArg Finset.card hunion using 1
    rw [Finset.card_union_of_disjoint hdisj]
  have hfilter :
      (insert x sᶜ).filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x) =
      sᶜ.filter (fun b : M × Spin ↦ @LT.lt _ instLinearOrderModeSpin.toLT b x) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hbc, hbx⟩
      · exact (@lt_irrefl (M × Spin) instLinearOrderModeSpin.toPreorder _ hbx).elim
      · exact ⟨hbc, hbx⟩
    · exact fun h ↦ ⟨Or.inr h.1, h.2⟩
  conv_rhs =>
    arg 1
    rw [hs_eq, phSign_insert (Finset.notMem_erase x s)]
  rw [mul_assoc, ← sq, Int.units_sq, mul_one]
  simp only [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  rw [congrArg Finset.card hfilter, ← pow_add]
  convert congrArg ((-1 : ℤˣ) ^ ·) hpart using 2

/-- Particle-hole linear equivalence `U^{(ph)}` on `FockSpace N`, sending basis state `|s⟩` to
`phSign sᶜ • |sᶜ⟩` so that `U^{(ph)} c†_{m,σ} (U^{(ph)})⁻¹ = c_{m,σ}` and
`U^{(ph)} c_{m,σ} (U^{(ph)})⁻¹ = c†_{m,σ}`. -/
noncomputable def phEquiv (N : Type*) [Fintype N] [LinearOrder N] :
    FockSpace N ≃ₗ[ℂ] FockSpace N where
  toFun ψ s := phSign sᶜ • ψ sᶜ
  invFun ψ s := phSign s • ψ sᶜ
  left_inv ψ := by
    ext s
    simp only [compl_compl, Units.smul_def, zsmul_eq_mul, ← mul_assoc, ← sq]
    norm_cast
    simp
  right_inv ψ := by
    ext s
    simp only [compl_compl, Units.smul_def, zsmul_eq_mul, ← mul_assoc, ← sq]
    norm_cast
    simp
  map_add' φ ψ := by
    ext s
    simp
  map_smul' c ψ := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, Units.smul_def, zsmul_eq_mul, RingHom.id_apply]
    ring

/-- Conjugation by the particle-hole equivalence: `phConj A = U^{(ph)} ∘ₗ A ∘ₗ (U^{(ph)})⁻¹`. -/
noncomputable def phConj (A : FockOp M) : FockOp M :=
  (phEquiv M).toLinearMap ∘ₗ A ∘ₗ (phEquiv M).symm.toLinearMap

lemma phConj_apply (A : FockOp M) (ψ : FockSpace M) :
    phConj A ψ = phEquiv M (A ((phEquiv M).symm ψ)) := by
  simp [phConj]

lemma phConj_add (A B : FockOp M) : phConj (A + B) = phConj A + phConj B := by
  ext ψ; simp [phConj]

lemma phConj_sub (A B : FockOp M) : phConj (A - B) = phConj A - phConj B := by
  ext ψ; simp [phConj]

lemma phConj_mul (A B : FockOp M) : phConj (A * B) = phConj A * phConj B := by
  ext ψ; simp [phConj]

lemma phConj_smul (c : ℂ) (A : FockOp M) : phConj (c • A) = c • phConj A := by
  ext ψ; simp [phConj]

lemma phConj_one : phConj (1 : FockOp M) = 1 := by
  ext ψ; simp [phConj]

/-- Particle-hole conjugation maps `c†_{m,σ}` to `c_{m,σ}`. -/
theorem phConj_createOp (m : M) (σ : Spin) :
    phConj (createOp m σ : FockOp M) = annihilateOp m σ := by
  refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
  rw [phConj_apply]
  have hlhs : phEquiv M (createOp m σ ((phEquiv M).symm ψ)) s =
      phSign sᶜ • (createOp m σ ((phEquiv M).symm ψ) sᶜ) := by
    simp [phEquiv]
  rw [hlhs]
  simp only [createOp, annihilateOp, Module.Basis.exteriorCreation_apply,
    Module.Basis.exteriorContraction_apply]
  by_cases hmem : (m, σ) ∈ s
  · have hnotc : (m, σ) ∉ sᶜ := Finset.notMem_compl.mpr hmem
    simp [hmem, hnotc]
  · have hmemc : (m, σ) ∈ sᶜ := Finset.mem_compl.mpr hmem
    simp only [hmemc, ↓reduceIte, hmem, phEquiv, LinearEquiv.coe_symm_mk]
    have hsign := basisEraseSign_mul_phSign (x := (m, σ)) (s := sᶜ) hmemc
    rw [compl_compl] at hsign
    have hsign' : phSign sᶜ *
        TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) sᶜ * phSign (sᶜ.erase (m, σ)) =
        TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) s) := by
      calc
        phSign sᶜ * TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) sᶜ * phSign (sᶜ.erase (m, σ))
            = TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) sᶜ *
                (phSign sᶜ * phSign (sᶜ.erase (m, σ))) := by
              rw [mul_comm (phSign sᶜ), mul_assoc]
        _ = TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) sᶜ *
              (TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) sᶜ *
                TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) s)) := by
              rw [hsign]
        _ = (TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) sᶜ) ^ 2 *
              TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) s) := by
              rw [← mul_assoc, ← sq]
        _ = TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) s) := by
              rw [Int.units_sq, one_mul]
    simp only [Units.smul_def, zsmul_eq_mul, ← mul_assoc]
    congr 1
    · exact_mod_cast hsign'
    · congr 1
      ext y
      by_cases hy : y = (m, σ) <;> simp [hy, hmem]

/-- Particle-hole conjugation maps `c_{m,σ}` to `c†_{m,σ}`. -/
theorem phConj_annihilateOp (m : M) (σ : Spin) :
    phConj (annihilateOp m σ : FockOp M) = createOp m σ := by
  refine LinearMap.ext fun ψ ↦ funext fun s ↦ ?_
  rw [phConj_apply]
  have hlhs : phEquiv M (annihilateOp m σ ((phEquiv M).symm ψ)) s =
      phSign sᶜ • (annihilateOp m σ ((phEquiv M).symm ψ) sᶜ) := by
    simp [phEquiv]
  rw [hlhs]
  simp only [createOp, annihilateOp, Module.Basis.exteriorCreation_apply,
    Module.Basis.exteriorContraction_apply]
  by_cases hmem : (m, σ) ∈ s
  · have hnotc : (m, σ) ∉ sᶜ := Finset.notMem_compl.mpr hmem
    simp only [hnotc, ↓reduceIte, hmem, phEquiv, LinearEquiv.coe_symm_mk]
    have hsign := basisEraseSign_mul_phSign (x := (m, σ)) (s := s) hmem
    have hsign' : phSign sᶜ *
        TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) sᶜ) *
          phSign (insert (m, σ) sᶜ) =
        TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) s := by
      have hsc : (insert (m, σ) sᶜ) = (s.erase (m, σ))ᶜ := by
        ext y; simp
      have hsign2 : phSign sᶜ * phSign (s.erase (m, σ))ᶜ =
          TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) s *
            TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) sᶜ) := by
        have h' := basisEraseSign_mul_phSign (x := (m, σ)) (s := (s.erase (m, σ))ᶜ)
          (Finset.mem_compl.mpr (Finset.notMem_erase _ _))
        have hsc2 : (s.erase (m, σ))ᶜ.erase (m, σ) = sᶜ := by
          ext y
          by_cases hy : y = (m, σ) <;> simp [hy, hmem]
        rw [compl_compl, hsc2, Finset.insert_erase hmem, ← hsc] at h'
        rw [mul_comm (phSign sᶜ), ← hsc,
          mul_comm (TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) s)]
        exact h'.symm
      calc
        phSign sᶜ * TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) sᶜ) *
            phSign (insert (m, σ) sᶜ)
            = TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) sᶜ) *
                (phSign sᶜ * phSign (s.erase (m, σ))ᶜ) := by
              rw [hsc, mul_comm (phSign sᶜ), mul_assoc]
        _ = TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) sᶜ) *
              (TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) s *
                TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) sᶜ)) := by
              rw [hsign2]
        _ = (TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) (insert (m, σ) sᶜ)) ^ 2 *
              TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) s := by
              rw [mul_comm (TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) s), ← mul_assoc, ← sq]
        _ = TauCeti.ExteriorAlgebra.basisEraseSign (m, σ) s := by
              rw [Int.units_sq, one_mul]
    simp only [Units.smul_def, zsmul_eq_mul, ← mul_assoc]
    congr 1
    · exact_mod_cast hsign'
    · congr 1
      ext y
      simp
  · have hmemc : (m, σ) ∈ sᶜ := Finset.mem_compl.mpr hmem
    simp [hmem, hmemc]

/-- Particle-hole conjugation maps `n_{m,σ}` to `1 - n_{m,σ}`. -/
theorem phConj_numOp (m : M) (σ : Spin) :
    phConj (numOp m σ : FockOp M) = 1 - numOp m σ := by
  rw [numOp, phConj_mul, phConj_createOp, phConj_annihilateOp]
  have hcar := createOp_mul_annihilateOp_add_swap (M := M) m m σ σ
  simp only [↓reduceIte] at hcar
  exact eq_sub_of_add_eq' hcar

/-- Total spin vector operator `S^i_tot = ∑_{m : N} S^i_m` (`i = 0, 1, 2`). -/
noncomputable def totalSpinComp (N : Type*) [Fintype N] [LinearOrder N] (i : Fin 3) : FockOp N :=
  ∑ m : N, spinOp m i

/-- Total spin-squared operator `S²_tot = ∑_{i=0}^2 (S^i_tot)²`. -/
noncomputable def totalSpinSq (N : Type*) [Fintype N] [LinearOrder N] : FockOp N :=
  ∑ i : Fin 3, totalSpinComp N i * totalSpinComp N i

/-- **Appendix B (`Eq. (B1)`)**: Total spin squared `S²_tot` is invariant under the
particle-hole transformation (`U^{(ph)} S²_tot (U^{(ph)})⁻¹ = S²_tot`). -/
theorem phConj_totalSpinSq :
    phConj (totalSpinSq M) = totalSpinSq M := by
  have h0 : ∀ m : M, phConj (spinOp m 0) = -spinOp m 0 := by
    intro m
    have hS0 : spinOp m 0 = ((1 / 2 : ℝ) : ℂ) •
        (createOp m .up * annihilateOp m .down + createOp m .down * annihilateOp m .up) := by
      rw [spinOp, ← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
      simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
      rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
        Fin.sum_univ_two]
      simp [TauCeti.pauli_apply]
    have hc1 : (annihilateOp m .up : FockOp M) * createOp m .down =
        -(createOp m .down * annihilateOp m .up) := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .down .up
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    have hc2 : (annihilateOp m .down : FockOp M) * createOp m .up =
        -(createOp m .up * annihilateOp m .down) := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .up .down
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [hS0, phConj_smul, phConj_add, phConj_mul, phConj_mul,
      phConj_createOp, phConj_annihilateOp, phConj_createOp, phConj_annihilateOp,
      hc1, hc2]
    module
  have h1 : ∀ m : M, phConj (spinOp m 1) = spinOp m 1 := by
    intro m
    have hS1 : spinOp m 1 = ((1 / 2 : ℝ) : ℂ) •
        ((-I) • (createOp m .up * annihilateOp m .down) +
          I • (createOp m .down * annihilateOp m .up)) := by
      rw [spinOp, ← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
      simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
      rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
        Fin.sum_univ_two]
      simp [TauCeti.pauli_apply]
    have hc1 : (annihilateOp m .up : FockOp M) * createOp m .down =
        -(createOp m .down * annihilateOp m .up) := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .down .up
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    have hc2 : (annihilateOp m .down : FockOp M) * createOp m .up =
        -(createOp m .up * annihilateOp m .down) := by
      have h := createOp_mul_annihilateOp_add_swap (M := M) m m .up .down
      simp only [Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte] at h
      exact eq_neg_of_add_eq_zero_right h
    rw [hS1, phConj_smul, phConj_add, phConj_smul, phConj_smul, phConj_mul, phConj_mul,
      phConj_createOp, phConj_annihilateOp, phConj_createOp, phConj_annihilateOp,
      hc1, hc2]
    module
  have h2 : ∀ m : M, phConj (spinOp m 2) = -spinOp m 2 := by
    intro m
    have hS2 : spinOp m 2 = ((1 / 2 : ℝ) : ℂ) • (numOp m .up - numOp m .down) := by
      rw [spinOp, ← Equiv.sum_comp spinEquivFinTwo.symm, Fin.sum_univ_two]
      simp only [spinEquivFinTwo_symm_apply, Spin.ofFin_zero, Spin.ofFin_one]
      rw [← Equiv.sum_comp spinEquivFinTwo.symm, ← Equiv.sum_comp spinEquivFinTwo.symm,
        Fin.sum_univ_two]
      simp [TauCeti.pauli_apply, numOp, sub_eq_add_neg]
    rw [hS2, phConj_smul, phConj_sub, phConj_numOp, phConj_numOp]
    module
  have phConj_sum : ∀ (f : M → FockOp M), phConj (∑ m : M, f m) = ∑ m : M, phConj (f m) := by
    intro f
    ext ψ
    simp [phConj]
  rw [totalSpinSq, Fin.sum_univ_three, phConj_add, phConj_add, phConj_mul, phConj_mul, phConj_mul]
  have hcomp0 : phConj (totalSpinComp M 0) = -totalSpinComp M 0 := by
    simp [totalSpinComp, phConj_sum, h0]
  have hcomp1 : phConj (totalSpinComp M 1) = totalSpinComp M 1 := by
    simp [totalSpinComp, phConj_sum, h1]
  have hcomp2 : phConj (totalSpinComp M 2) = -totalSpinComp M 2 := by
    simp [totalSpinComp, phConj_sum, h2]
  rw [hcomp0, hcomp1, hcomp2, neg_mul_neg, neg_mul_neg]

end BasicOperators

/-! ### Connected-Cluster Spin-Exchange Symmetrization -/

section ClusterSymmetry

variable {V : Type*} [Finite V] [DecidableEq V]

/-- Every permutation preserving connected components of a finite simple graph `G` acts
identically to a product of edge transpositions on any function invariant under edge swaps. -/
theorem invariant_of_edge_swap_invariant (G : SimpleGraph V) {α : Type*} (f : (V → α) → ℂ)
    (hedge : ∀ {u v : V}, G.Adj u v → ∀ σ : V → α, f (σ ∘ Equiv.swap u v) = f σ)
    {π : Equiv.Perm V} (hcomp : ∀ x : V, G.connectedComponentMk (π x) = G.connectedComponentMk x)
    (σ : V → α) :
    f (σ ∘ π) = f σ := by
  let _ := Fintype.ofFinite V
  have hreach : ∀ {u v : V}, G.Reachable u v → ∀ τ : V → α, f (τ ∘ Equiv.swap u v) = f τ := by
    rintro u v ⟨p⟩
    induction p with
    | nil =>
      intro τ
      simp
    | @cons a b c hadj _ ih =>
      intro τ
      by_cases hac : a = c
      · subst hac
        simp
      · by_cases hbc : b = c
        · subst hbc
          exact hedge hadj τ
        · have hab : a ≠ b := hadj.ne
          have hswap : Equiv.swap a c = Equiv.swap a b * (Equiv.swap b c * Equiv.swap a b) := by
            ext x
            simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_def]
            split_ifs <;> simp_all [hab.symm, Ne.symm hac, Ne.symm hbc]
          have hcomp_fn : τ ∘ ⇑(Equiv.swap a c) =
              ((τ ∘ ⇑(Equiv.swap a b)) ∘ ⇑(Equiv.swap b c)) ∘ ⇑(Equiv.swap a b) := by
            ext x
            simp [hswap]
          rw [hcomp_fn, hedge hadj, ih, hedge hadj]
  suffices hgen : ∀ (n : ℕ) (ρ : Equiv.Perm V),
      (Finset.univ.filter (fun x : V ↦ ρ x ≠ x)).card ≤ n →
      (∀ x : V, G.connectedComponentMk (ρ x) = G.connectedComponentMk x) →
      ∀ τ : V → α, f (τ ∘ ρ) = f τ from
    hgen (Finset.univ.filter (fun x : V ↦ π x ≠ x)).card π le_rfl hcomp σ
  intro n
  induction n with
  | zero =>
    intro ρ hn _ τ
    have hemp : Finset.univ.filter (fun x : V ↦ ρ x ≠ x) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    have hρ1 : ρ = 1 := by
      ext x
      by_contra hx
      have : x ∈ Finset.univ.filter (fun y : V ↦ ρ y ≠ y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hemp] at this
      exact Finset.notMem_empty x this
    subst hρ1
    simp
  | succ n ih =>
    intro ρ hn hcomp' τ
    by_cases hρ1 : ρ = 1
    · subst hρ1; simp
    · obtain ⟨x, hx⟩ : ∃ x : V, ρ x ≠ x := by
        by_contra hall
        push Not at hall
        exact hρ1 (Equiv.ext hall)
      let y := ρ x
      have hxy : G.Reachable x y :=
        SimpleGraph.ConnectedComponent.exact (hcomp' x).symm
      let ρ' : Equiv.Perm V := Equiv.swap x y * ρ
      have hfix : ρ' x = x := by
        simp [ρ', y]
      have hsub : Finset.univ.filter (fun z : V ↦ ρ' z ≠ z) ⊂
          Finset.univ.filter (fun z : V ↦ ρ z ≠ z) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
        · have hz' := (Finset.mem_filter.mp hz).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hρz
          apply hz'
          simp only [ρ', Equiv.Perm.coe_mul, Function.comp_apply, hρz]
          exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; exact hx hρz)
            (by rintro rfl; exact hx (by simpa [y] using hρz))
        · have hxmem : x ∈ Finset.univ.filter (fun z : V ↦ ρ z ≠ z) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
          rw [← heq] at hxmem
          exact (Finset.mem_filter.mp hxmem).2 hfix
      have hcard' : (Finset.univ.filter (fun z : V ↦ ρ' z ≠ z)).card ≤ n :=
        Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card hsub) hn)
      have hcomp'' : ∀ z : V, G.connectedComponentMk (ρ' z) = G.connectedComponentMk z := by
        intro z
        simp only [ρ', Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hρz : ρ z = x
        · rw [hρz, Equiv.swap_apply_left]
          exact (SimpleGraph.ConnectedComponent.sound hxy.symm).trans (hρz ▸ hcomp' z)
        · by_cases hρzy : ρ z = y
          · rw [hρzy, Equiv.swap_apply_right]
            exact (SimpleGraph.ConnectedComponent.sound hxy).trans (hρzy ▸ hcomp' z)
          · rw [Equiv.swap_apply_of_ne_of_ne hρz hρzy]
            exact hcomp' z
      have hρ_eq : ρ = Equiv.swap x y * ρ' := by
        simp [ρ', ← mul_assoc]
      have hfn : τ ∘ ⇑ρ = (τ ∘ ⇑(Equiv.swap x y)) ∘ ⇑ρ' := by
        ext z
        simp [hρ_eq]
      rw [hfn, ih ρ' hcard' hcomp'', hreach hxy]

end ClusterSymmetry

end Papers.arxiv_2011_10554
