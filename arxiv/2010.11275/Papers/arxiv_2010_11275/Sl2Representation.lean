module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Varchenko, "Determinant of
   $\mathbb F_p$-hypergeometric solutions under ample reduction", arXiv:2010.11275,
   https://arxiv.org/abs/2010.11275. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Papers.arxiv_2010_11275.Defs
public import TauCeti.Algebra.Lie.Sl2.Standard

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2010_11275.HypergeomSolutions

/-!
# $\mathfrak{sl}_2$ Highest-Weight Modules, Singular Vectors, and Casimir Operators

This module formalizes Sections 3.2 and 3.3 of Alexander Varchenko, *Determinant of
$\mathbb{F}_p$-hypergeometric solutions under ample reduction*
(`main.tex`, `arXiv:2010.11275v1`), under standard Lean axioms,
directly on top of the canonical highest-weight module `TauCeti.Sl2Std`.

## Main declarations

- `Papers.arxiv_2010_11275.sl2Std_isSl2Triple`,
  `Papers.arxiv_2010_11275.sl2StdLowerBasis`,
  `Papers.arxiv_2010_11275.sl2Std_irreducible`: the $\mathfrak{sl}_2$ triple
  (`TauCeti.Sl2Std.diag`, `TauCeti.Sl2Std.raise`, `TauCeti.Sl2Std.lower`) on
  `TauCeti.Sl2Std (ZMod p) m`, the $f^j v_m$ basis ($j = 0, \dots, m$), and irreducibility of
  `TauCeti.Sl2Std (ZMod p) m` over $\mathbb{F}_p$ when $m < p$.
- `Papers.arxiv_2010_11275.sl2TensorSpace`, `Papers.arxiv_2010_11275.tensorBasisVec`,
  `Papers.arxiv_2010_11275.linearIndependent_tensorBasisVec`: the tensor product
  $\bigotimes_{j=1}^n V_{m_j}$ on `TauCeti.Sl2Std` and linear independence of the vectors
  $f^{(i)} v$ of Eq. (3.5).
- `Papers.arxiv_2010_11275.weightMinusTwoSubspace`,
  `Papers.arxiv_2010_11275.singWeightMinusTwoSubspace`,
  `Papers.arxiv_2010_11275.coordToWeightMinusTwo`,
  `Papers.arxiv_2010_11275.coordToWeightMinusTwoEquiv`,
  `Papers.arxiv_2010_11275.finrank_weightMinusTwoSubspace`,
  `Papers.arxiv_2010_11275.finrank_singWeightMinusTwoSubspace`: the $n$-dimensional subspace
  $V[-2]$, the $(n-1)$-dimensional singular subspace $\mathrm{Sing}\,V[-2] = \ker(e|_{V[-2]})$,
  and the vector-space isomorphism $\iota : \mathbb{F}_p^n \xrightarrow{\sim} V[-2]$ of
  Eq. (3.6).
- `Papers.arxiv_2010_11275.iotaPoly`, `Papers.arxiv_2010_11275.iotaTensorPoly`,
  `Papers.arxiv_2010_11275.singWeightMinusTwoPolySubspace`,
  `Papers.arxiv_2010_11275.hypergeomSol_coeff_mem_singWeightMinusTwoSubspace`,
  `Papers.arxiv_2010_11275.iotaTensorPoly_hypergeomSol_mem_sing`: polynomial lifts of $\iota$
  embedding $I^{[l]}(z)$ into
  $\mathrm{Sing}\,V[-2][z] = \mathrm{Sing}\,V[-2] \otimes \mathbb{F}_p[z]$.
- `Papers.arxiv_2010_11275.casimirSl2Op`,
  `Papers.arxiv_2010_11275.casimirSl2Op_intertwines_omegaMat`,
  `Papers.arxiv_2010_11275.casimirSl2Op_mapsTo_sing`,
  `Papers.arxiv_2010_11275.casimirSl2Op_stabilizes_sing`: the Casimir operators
  $\Omega_{ij}^{\mathfrak{sl}_2}$ on $\bigotimes_{j=1}^n V_{m_j}$, intertwining $\Omega_{ij}$ via
  $\iota$, mapping $V[-2]$ into $\mathrm{Sing}\,V[-2]$, and preserving $\mathrm{Sing}\,V[-2]$.

## Source correspondence

- `main.tex` (Section 3.2, Eq. (3.5), Eq. (3.6)):
  `sl2Std_isSl2Triple`, `sl2StdLowerBasis`, `sl2Std_irreducible`, `sl2TensorSpace`, `tensorSiteOp`,
  `tensorE`, `tensorF`, `tensorH`, `tensorHighestVec`, `tensorBasisVec`,
  `linearIndependent_tensorBasisVec`, `weightMinusTwoSubspace`, `singWeightMinusTwoSubspace`,
  `coordToWeightMinusTwo`, `coordToWeightMinusTwoEquiv`, `finrank_weightMinusTwoSubspace`,
  `finrank_singWeightMinusTwoSubspace`, `finrank_singWeightMinusTwoSubspace_of_lt`, `iotaPoly`,
  `singWeightMinusTwoPolySubspace`, `iotaTensorPoly`,
  `hypergeomSol_coeff_mem_singWeightMinusTwoSubspace`, `iotaTensorPoly_hypergeomSol_mem_sing`.
- `main.tex` (Section 3.3): `casimirSl2Op`,
  `casimirSl2Op_symm`, `casimirSl2Op_intertwines_omegaMat`,
  `casimirSl2Op_mem_singWeightMinusTwoSubspace`, `casimirSl2Op_mapsTo_sing`,
  `casimirSl2Op_stabilizes_sing`.

-/

public section

namespace Papers.arxiv_2010_11275

open scoped TensorProduct Matrix

/-! ### Standard $\mathfrak{sl}_2$-Module `TauCeti.Sl2Std` Over $\mathbb{F}_p$ -/

/-- Whenever $(m : \mathbb{F}_p) \neq 0$, the canonical operators
`TauCeti.Sl2Std.diag`, `TauCeti.Sl2Std.raise`, and `TauCeti.Sl2Std.lower` form a Mathlib
`IsSl2Triple` on `TauCeti.Sl2Std (ZMod p) m`. -/
theorem sl2Std_isSl2Triple {p m : ℕ} [Fact p.Prime] (hm_nz : (m : ZMod p) ≠ 0) :
    let _ : LieRing (Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) m)) :=
      LieRing.ofAssociativeRing
    IsSl2Triple (TauCeti.Sl2Std.diag (ZMod p) m)
      (TauCeti.Sl2Std.raise (ZMod p) m) (TauCeti.Sl2Std.lower (ZMod p) m) := by
  let _ : LieRing (Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) m)) :=
    LieRing.ofAssociativeRing
  exact TauCeti.Sl2Std.isSl2Triple_diag_raise_lower hm_nz

private theorem prod_range_sub_ne_zero {p m : ℕ} [Fact p.Prime] (hmp : m < p) {k : ℕ}
    (hk : k ≤ m) :
    (∏ r ∈ Finset.range k, ((m : ZMod p) - r)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro r hr
  rw [Finset.mem_range] at hr
  rw [← Nat.cast_sub (by omega), Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

/-- When $m < p$, the lowered vectors $f^j v_m$ ($j = 0, \dots, m$) form an $\mathbb{F}_p$-basis
of `TauCeti.Sl2Std (ZMod p) m`. -/
noncomputable def sl2StdLowerBasis (p : ℕ) [Fact p.Prime] {m : ℕ} (hmp : m < p) :
    Module.Basis (Fin (m + 1)) (ZMod p) (TauCeti.Sl2Std (ZMod p) m) :=
  (TauCeti.Sl2Std.basis (ZMod p) m).unitsSMul fun j ↦
    Units.mk0 (∏ r ∈ Finset.range j.1, ((m : ZMod p) - r))
      (prod_range_sub_ne_zero hmp (Nat.lt_succ_iff.mp j.2))

@[simp]
theorem sl2StdLowerBasis_apply (p : ℕ) [Fact p.Prime] {m : ℕ} (hmp : m < p)
    (j : Fin (m + 1)) :
    sl2StdLowerBasis p hmp j =
      ((TauCeti.Sl2Std.lower (ZMod p) m) ^ j.1) (TauCeti.Sl2Std.basis (ZMod p) m 0) := by
  simp only [sl2StdLowerBasis, Module.Basis.unitsSMul_apply]
  exact (TauCeti.Sl2Std.lower_pow_basis_zero (K := ZMod p) (n := m) j).symm

/-- For $m < p$ over $\mathbb{F}_p$, any vector in `TauCeti.Sl2Std (ZMod p) m` killed by
`TauCeti.Sl2Std.raise` is a scalar multiple of the highest-weight vector
`TauCeti.Sl2Std.basis (ZMod p) m 0`. -/
theorem sl2Std_eq_smul_basis_zero_of_raise_eq_zero {p m : ℕ} [Fact p.Prime] (hmp : m < p)
    {v : TauCeti.Sl2Std (ZMod p) m} (hv : TauCeti.Sl2Std.raise (ZMod p) m v = 0) :
    v = v 0 • TauCeti.Sl2Std.basis (ZMod p) m 0 := by
  funext j
  rw [TauCeti.Sl2Std.smul_apply, TauCeti.Sl2Std.basis_apply]
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj0), mul_zero]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, j.1 = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_zero_iff.mpr hj0)
    have hkm : k < m := by omega
    have hraise_k := congr_fun hv ⟨k, by omega⟩
    simp only [TauCeti.Sl2Std.raise_apply, TauCeti.Sl2Std.zero_apply, hkm, ↓reduceDIte]
      at hraise_k
    have hne : (((k : ZMod p) + 1)) ≠ 0 := by
      rw [← Nat.cast_succ, Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega)
    have hv_eq : v ⟨k + 1, by omega⟩ = 0 := (mul_eq_zero.mp hraise_k).resolve_left hne
    rwa [show (⟨k + 1, by omega⟩ : Fin (m + 1)) = j from Fin.ext hk.symm] at hv_eq

/-- When $m < p$ with $p$ prime, `TauCeti.Sl2Std (ZMod p) m` is an irreducible
$\mathfrak{sl}_2$-module over $\mathbb{F}_p$: every nonzero submodule invariant under
`TauCeti.Sl2Std.raise` and `TauCeti.Sl2Std.lower` is all of `TauCeti.Sl2Std (ZMod p) m`. -/
theorem sl2Std_irreducible {p m : ℕ} [Fact p.Prime] (hmp : m < p)
    (W : Submodule (ZMod p) (TauCeti.Sl2Std (ZMod p) m))
    (hW_e : ∀ v ∈ W, TauCeti.Sl2Std.raise (ZMod p) m v ∈ W)
    (hW_f : ∀ v ∈ W, TauCeti.Sl2Std.lower (ZMod p) m v ∈ W)
    (hW_ne : W ≠ ⊥) :
    W = ⊤ := by
  have hpow_mem : ∀ (T : Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) m)),
      (∀ w ∈ W, T w ∈ W) → ∀ t : ℕ, ∀ w ∈ W, (T ^ t) w ∈ W := by
    intro T hT t
    induction t with
    | zero => intro w hw; simpa using hw
    | succ t ih =>
      intro w hw
      rw [pow_succ', mul_apply_eq_comp]
      exact hT _ (ih w hw)
  have hbasis0 : TauCeti.Sl2Std.basis (ZMod p) m 0 ∈ W := by
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
    classical
    have hex : ∃ k : ℕ, ((TauCeti.Sl2Std.raise (ZMod p) m) ^ k) v = 0 :=
      ⟨m + 1, by rw [TauCeti.Sl2Std.raise_pow_eq_zero]; rfl⟩
    let k : ℕ := Nat.find hex
    have hk_zero : ((TauCeti.Sl2Std.raise (ZMod p) m) ^ k) v = 0 := Nat.find_spec hex
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk ↦ hv0 (by simpa [hk] using hk_zero)
    let u : TauCeti.Sl2Std (ZMod p) m := ((TauCeti.Sl2Std.raise (ZMod p) m) ^ (k - 1)) v
    have hu_ne : u ≠ 0 := Nat.find_min hex (Nat.sub_lt hk_pos Nat.zero_lt_one)
    have hu_mem : u ∈ W := hpow_mem _ hW_e (k - 1) v hvW
    have hu_raise : TauCeti.Sl2Std.raise (ZMod p) m u = 0 := by
      have hsucc : k = (k - 1) + 1 := (Nat.succ_pred_eq_of_pos hk_pos).symm
      rw [hsucc, pow_succ', mul_apply_eq_comp] at hk_zero
      exact hk_zero
    have hu_smul := sl2Std_eq_smul_basis_zero_of_raise_eq_zero hmp hu_raise
    have hc0 : u 0 ≠ 0 := fun h0 ↦ hu_ne (by rw [hu_smul, h0, zero_smul])
    have hsmul : TauCeti.Sl2Std.basis (ZMod p) m 0 = (u 0)⁻¹ • u := by
      conv_lhs => rw [← one_smul (ZMod p) (TauCeti.Sl2Std.basis (ZMod p) m 0)]
      rw [← inv_mul_cancel₀ hc0, mul_smul, ← hu_smul]
    rw [hsmul]
    exact W.smul_mem _ hu_mem
  refine eq_top_iff.mpr ?_
  rw [← (TauCeti.Sl2Std.basis (ZMod p) m).span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hmem : ((TauCeti.Sl2Std.lower (ZMod p) m) ^ i.1)
      (TauCeti.Sl2Std.basis (ZMod p) m 0) ∈ W :=
    hpow_mem _ hW_f i.1 _ hbasis0
  rw [TauCeti.Sl2Std.lower_pow_basis_zero] at hmem
  have hne := prod_range_sub_ne_zero hmp (Nat.lt_succ_iff.mp i.2)
  have hsmul := W.smul_mem (∏ j ∈ Finset.range i.1, ((m : ZMod p) - j))⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul

/-! ### Helper Lie Relations on `TauCeti.Sl2Std` Basis Vectors -/

private theorem raise_basis_zero_eq (p m : ℕ) :
    TauCeti.Sl2Std.raise (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0) = 0 :=
  TauCeti.Sl2Std.raise_basis_zero (K := ZMod p) (n := m)

private theorem diag_basis_zero_eq (p m : ℕ) :
    TauCeti.Sl2Std.diag (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0) =
      (m : ZMod p) • TauCeti.Sl2Std.basis (ZMod p) m 0 := by
  simpa using TauCeti.Sl2Std.diag_basis (K := ZMod p) (n := m) 0

private theorem raise_lower_basis_zero_eq (p m : ℕ) :
    TauCeti.Sl2Std.raise (ZMod p) m
        (TauCeti.Sl2Std.lower (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0)) =
      (m : ZMod p) • TauCeti.Sl2Std.basis (ZMod p) m 0 := by
  have hlie := congr_arg
    (fun T : Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) m) ↦
      T (TauCeti.Sl2Std.basis (ZMod p) m 0))
    (TauCeti.Sl2Std.lie_raise_lower (K := ZMod p) (n := m))
  change TauCeti.Sl2Std.raise (ZMod p) m
      (TauCeti.Sl2Std.lower (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0)) -
    TauCeti.Sl2Std.lower (ZMod p) m
      (TauCeti.Sl2Std.raise (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0)) =
    TauCeti.Sl2Std.diag (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0) at hlie
  rw [raise_basis_zero_eq, LinearMap.map_zero, sub_zero, diag_basis_zero_eq] at hlie
  exact hlie

private theorem diag_lower_basis_zero_eq (p m : ℕ) :
    TauCeti.Sl2Std.diag (ZMod p) m
        (TauCeti.Sl2Std.lower (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0)) =
      ((m : ZMod p) - 2) •
        TauCeti.Sl2Std.lower (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0) := by
  have hlie := congr_arg
    (fun T : Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) m) ↦
      T (TauCeti.Sl2Std.basis (ZMod p) m 0))
    (TauCeti.Sl2Std.lie_diag_lower (K := ZMod p) (n := m))
  change TauCeti.Sl2Std.diag (ZMod p) m
      (TauCeti.Sl2Std.lower (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0)) -
    TauCeti.Sl2Std.lower (ZMod p) m
      (TauCeti.Sl2Std.diag (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0)) =
    -((2 : ZMod p) •
      TauCeti.Sl2Std.lower (ZMod p) m (TauCeti.Sl2Std.basis (ZMod p) m 0)) at hlie
  rw [diag_basis_zero_eq, map_smul] at hlie
  rw [sub_eq_iff_eq_add.mp hlie]
  module

/-! ### Tensor Product $\bigotimes_{j=1}^n V_{m_j}$, $V[-2]$, and $\mathrm{Sing}\,V[-2]$ -/

/-- The tensor product $\bigotimes_{j=1}^n V_{m_j}$ of highest-weight $\mathfrak{sl}_2$-modules
`TauCeti.Sl2Std (ZMod p) (m j)` over $\mathbb{F}_p$. -/
abbrev sl2TensorSpace (p : ℕ) {n : ℕ} (m : Fin n → ℕ) : Type :=
  ⨂[ZMod p] j : Fin n, TauCeti.Sl2Std (ZMod p) (m j)

/-- The operator $x^{(i)} = 1 \otimes \dots \otimes x \otimes \dots \otimes 1$ acting on the
$i$-th tensor factor. -/
@[expose]
noncomputable def tensorSiteOp (p : ℕ) {n : ℕ} (m : Fin n → ℕ)
    (i : Fin n) (T : Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) (m i))) :
    Module.End (ZMod p) (sl2TensorSpace p m) :=
  PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i T)

@[simp]
theorem tensorSiteOp_tprod (p : ℕ) {n : ℕ} (m : Fin n → ℕ)
    (i : Fin n) (T : Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) (m i)))
    (x : ∀ j : Fin n, TauCeti.Sl2Std (ZMod p) (m j)) :
    tensorSiteOp p m i T (PiTensorProduct.tprod (ZMod p) x) =
      PiTensorProduct.tprod (ZMod p) (Function.update x i (T (x i))) := by
  dsimp only [tensorSiteOp]
  rw [PiTensorProduct.map_tprod]
  refine congrArg (PiTensorProduct.tprod (ZMod p)) (funext fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Total raising operator $e = \sum_{i=1}^n e^{(i)}$ on $\bigotimes_{j=1}^n V_{m_j}$. -/
@[expose]
noncomputable def tensorE (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    Module.End (ZMod p) (sl2TensorSpace p m) :=
  ∑ i : Fin n, tensorSiteOp p m i (TauCeti.Sl2Std.raise (ZMod p) (m i))

/-- Total lowering operator $f = \sum_{i=1}^n f^{(i)}$ on $\bigotimes_{j=1}^n V_{m_j}$. -/
@[expose]
noncomputable def tensorF (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    Module.End (ZMod p) (sl2TensorSpace p m) :=
  ∑ i : Fin n, tensorSiteOp p m i (TauCeti.Sl2Std.lower (ZMod p) (m i))

/-- Total Cartan operator $h = \sum_{i=1}^n h^{(i)}$ on $\bigotimes_{j=1}^n V_{m_j}$. -/
@[expose]
noncomputable def tensorH (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    Module.End (ZMod p) (sl2TensorSpace p m) :=
  ∑ i : Fin n, tensorSiteOp p m i (TauCeti.Sl2Std.diag (ZMod p) (m i))

/-- The highest-weight vector $v = v_{m_1} \otimes \dots \otimes v_{m_n}$ of
$\bigotimes_{j=1}^n V_{m_j}$. -/
@[expose]
noncomputable def tensorHighestVec (p : ℕ) {n : ℕ} (m : Fin n → ℕ) : sl2TensorSpace p m :=
  PiTensorProduct.tprod (ZMod p) fun j ↦ TauCeti.Sl2Std.basis (ZMod p) (m j) 0

/-- The distinguished weight-$\left(\sum m_j - 2\right)$ vector
$f^{(i)} v = v_{m_1} \otimes \dots \otimes f v_{m_i} \otimes \dots \otimes v_{m_n}$ of
Eq. (3.5). -/
@[expose]
noncomputable def tensorBasisVec (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    sl2TensorSpace p m :=
  tensorSiteOp p m i (TauCeti.Sl2Std.lower (ZMod p) (m i)) (tensorHighestVec p m)

theorem tensorBasisVec_eq_tprod (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    tensorBasisVec p m i =
      PiTensorProduct.tprod (ZMod p)
        (Function.update (fun j ↦ TauCeti.Sl2Std.basis (ZMod p) (m j) 0) i
          (TauCeti.Sl2Std.lower (ZMod p) (m i) (TauCeti.Sl2Std.basis (ZMod p) (m i) 0))) := by
  dsimp only [tensorBasisVec, tensorHighestVec]
  exact tensorSiteOp_tprod p m i _ _

theorem tensorH_tensorBasisVec (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    tensorH p m (tensorBasisVec p m i) =
      ((∑ j : Fin n, (m j : ZMod p)) - 2) • tensorBasisVec p m i := by
  conv_lhs =>
    arg 2
    rw [tensorBasisVec_eq_tprod]
  simp only [tensorH, LinearMap.sum_apply, tensorSiteOp_tprod]
  have hterm : ∀ k : Fin n,
      PiTensorProduct.tprod (ZMod p)
        (Function.update
          (Function.update (fun j ↦ TauCeti.Sl2Std.basis (ZMod p) (m j) 0) i
            (TauCeti.Sl2Std.lower (ZMod p) (m i) (TauCeti.Sl2Std.basis (ZMod p) (m i) 0)))
          k
          (TauCeti.Sl2Std.diag (ZMod p) (m k)
            (Function.update (fun j ↦ TauCeti.Sl2Std.basis (ZMod p) (m j) 0) i
              (TauCeti.Sl2Std.lower (ZMod p) (m i)
                (TauCeti.Sl2Std.basis (ZMod p) (m i) 0)) k))) =
      (if k = i then (m k : ZMod p) - 2 else (m k : ZMod p)) • tensorBasisVec p m i := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte, Function.update_self, diag_lower_basis_zero_eq,
        Function.update_idem, MultilinearMap.map_update_smul (PiTensorProduct.tprod (ZMod p)),
        RingHom.id_apply]
      rw [tensorBasisVec_eq_tprod]
    · simp only [hki, ↓reduceIte, Function.update_of_ne hki, diag_basis_zero_eq,
        MultilinearMap.map_update_smul (PiTensorProduct.tprod (ZMod p)), RingHom.id_apply,
        tensorBasisVec_eq_tprod]
      congr 1
      refine congrArg (PiTensorProduct.tprod (ZMod p)) (funext fun j ↦ ?_)
      by_cases hjk : j = k
      · subst hjk; simp [hki]
      · by_cases hji : j = i
        · subst hji; simp [Ne.symm hki]
        · simp [hjk, hji]
  simp_rw [hterm, ← Finset.sum_smul]
  congr 1
  rw [Finset.sum_ite]
  have hfilter : Finset.univ.filter (fun k : Fin n ↦ k = i) = {i} := by ext k; simp
  have hfilter_ne : Finset.univ.filter (fun k : Fin n ↦ ¬ k = i) = Finset.univ.erase i := by
    ext k; simp
  rw [hfilter, hfilter_ne, Finset.sum_singleton]
  have hsum_erase := Finset.add_sum_erase Finset.univ (fun k : Fin n ↦ (m k : ZMod p))
    (Finset.mem_univ i)
  linear_combination hsum_erase

theorem tensorE_tensorBasisVec (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i : Fin n) :
    tensorE p m (tensorBasisVec p m i) =
      (m i : ZMod p) • tensorHighestVec p m := by
  simp only [tensorE, LinearMap.sum_apply, tensorBasisVec_eq_tprod, tensorSiteOp_tprod]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest :
      ∑ k ∈ Finset.univ.erase i,
        PiTensorProduct.tprod (ZMod p)
          (Function.update
            (Function.update (fun j ↦ TauCeti.Sl2Std.basis (ZMod p) (m j) 0) i
              (TauCeti.Sl2Std.lower (ZMod p) (m i) (TauCeti.Sl2Std.basis (ZMod p) (m i) 0)))
            k
            (TauCeti.Sl2Std.raise (ZMod p) (m k)
              (Function.update (fun j ↦ TauCeti.Sl2Std.basis (ZMod p) (m j) 0) i
                (TauCeti.Sl2Std.lower (ZMod p) (m i)
                  (TauCeti.Sl2Std.basis (ZMod p) (m i) 0)) k))) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    rw [Function.update_of_ne hki, raise_basis_zero_eq]
    exact MultilinearMap.map_coord_zero (PiTensorProduct.tprod (ZMod p)) k
      (Function.update_self k 0 _)
  rw [hrest, add_zero, Function.update_self, raise_lower_basis_zero_eq, Function.update_idem,
    MultilinearMap.map_update_smul (PiTensorProduct.tprod (ZMod p))]
  congr 1
  dsimp only [tensorHighestVec]
  refine congrArg (PiTensorProduct.tprod (ZMod p)) (funext fun j ↦ ?_)
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- Dual coordinate functional on $\bigotimes_{j=1}^n V_{m_j}$ picking out the $i_0$-th
weight-$\left(\sum m_j - 2\right)$ basis vector $f^{(i_0)} v$. -/
private noncomputable def tensorDualCoord (p : ℕ) {n : ℕ} {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (i₀ : Fin n) :
    sl2TensorSpace p m →ₗ[ZMod p] ZMod p :=
  let idx : ∀ j : Fin n, Fin (m j + 1) := fun j ↦
    if j = i₀ then ⟨1, Nat.lt_succ_of_le (hm₀ j)⟩ else 0
  PiTensorProduct.lift
    { toFun := fun x ↦ ∏ j : Fin n, x j (idx j)
      map_update_add' := fun x j u v ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, TauCeti.Sl2Std.add_apply]
        have hrest : ∀ w : TauCeti.Sl2Std (ZMod p) (m j),
            ∏ k ∈ Finset.univ.erase j, (Function.update x j w k) (idx k) =
            ∏ k ∈ Finset.univ.erase j, (x k) (idx k) := fun w ↦
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest, hrest, hrest]
        ring
      map_update_smul' := fun x j c u ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, TauCeti.Sl2Std.smul_apply, RingHom.id_apply]
        have hrest : ∀ w : TauCeti.Sl2Std (ZMod p) (m j),
            ∏ k ∈ Finset.univ.erase j, (Function.update x j w k) (idx k) =
            ∏ k ∈ Finset.univ.erase j, (x k) (idx k) := fun w ↦
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest, hrest]
        ring }

private theorem tensorDualCoord_tensorBasisVec (p : ℕ) {n : ℕ} {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (i₀ i : Fin n) :
    tensorDualCoord p hm₀ i₀ (tensorBasisVec p m i) =
      if i = i₀ then (m i₀ : ZMod p) else 0 := by
  dsimp only [tensorDualCoord]
  rw [tensorBasisVec_eq_tprod, PiTensorProduct.lift.tprod]
  change (∏ j : Fin n,
      (Function.update (fun j ↦ TauCeti.Sl2Std.basis (ZMod p) (m j) 0) i
        (TauCeti.Sl2Std.lower (ZMod p) (m i) (TauCeti.Sl2Std.basis (ZMod p) (m i) 0)) j)
        (if j = i₀ then ⟨1, Nat.lt_succ_of_le (hm₀ j)⟩ else 0)) =
    if i = i₀ then (m i₀ : ZMod p) else 0
  by_cases hii₀ : i = i₀
  · subst hii₀
    simp only [↓reduceIte]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hhead :
        (Function.update (fun j ↦ TauCeti.Sl2Std.basis (ZMod p) (m j) 0) i
          (TauCeti.Sl2Std.lower (ZMod p) (m i) (TauCeti.Sl2Std.basis (ZMod p) (m i) 0)) i)
          ⟨1, Nat.lt_succ_of_le (hm₀ i)⟩ = (m i : ZMod p) := by
      rw [Function.update_self,
        TauCeti.Sl2Std.lower_basis (K := ZMod p) (n := m i) 0 (hm₀ i),
        TauCeti.Sl2Std.smul_apply, TauCeti.Sl2Std.basis_apply]
      simp
    have htail : ∏ j ∈ Finset.univ.erase i,
        (Function.update (fun k ↦ TauCeti.Sl2Std.basis (ZMod p) (m k) 0) i
          (TauCeti.Sl2Std.lower (ZMod p) (m i) (TauCeti.Sl2Std.basis (ZMod p) (m i) 0)) j)
          (if j = i then ⟨1, Nat.lt_succ_of_le (hm₀ j)⟩ else 0) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [hji, TauCeti.Sl2Std.basis_apply]
    simp only [↓reduceIte]
    rw [hhead, htail, mul_one]
  · simp only [hii₀, ↓reduceIte]
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [Ne.symm hii₀, TauCeti.Sl2Std.basis_apply]

/-- Whenever all weights $m_j$ satisfy $0 < m_j$ and $(m_j : \mathbb{F}_p) \neq 0$, the vectors
$f^{(1)} v, \dots, f^{(n)} v$ in $\bigotimes_{j=1}^n V_{m_j}$ are linearly independent over
$\mathbb{F}_p$. -/
theorem linearIndependent_tensorBasisVec (p : ℕ) [Fact p.Prime] {n : ℕ} {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hm_nz : ∀ j, (m j : ZMod p) ≠ 0) :
    LinearIndependent (ZMod p) (tensorBasisVec p m) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  have heval := congr_arg (tensorDualCoord p hm₀ i₀) hg
  rw [map_sum, map_zero] at heval
  simp only [map_smul, tensorDualCoord_tensorBasisVec, smul_eq_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
  exact (mul_eq_zero.mp heval).resolve_right (hm_nz i₀)

/-- The subspace $V[-2] = \mathrm{span}_{\mathbb{F}_p}\{f^{(1)}v, \dots, f^{(n)}v\} \subset
\bigotimes_{j=1}^n V_{m_j}$. -/
@[expose]
noncomputable def weightMinusTwoSubspace (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    Submodule (ZMod p) (sl2TensorSpace p m) :=
  Submodule.span (ZMod p) (Set.range (tensorBasisVec p m))

/-- The singular subspace $\mathrm{Sing}\,V[-2] = \{w \in V[-2] \mid e(w) = 0\}$. -/
@[expose]
noncomputable def singWeightMinusTwoSubspace (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    Submodule (ZMod p) (sl2TensorSpace p m) :=
  weightMinusTwoSubspace p m ⊓ LinearMap.ker (tensorE p m)

/-- Inclusion $\mathrm{Sing}\,V[-2] \le V[-2]$. -/
theorem singWeightMinusTwoSubspace_le (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    singWeightMinusTwoSubspace p m ≤ weightMinusTwoSubspace p m :=
  inf_le_left

/-- The coordinate map $\iota : \mathbb{F}_p^n \to \bigotimes_{j=1}^n V_{m_j}$ sending
$(c_1, \dots, c_n)$ to $\sum_{i=1}^n c_i f^{(i)} v$ (Eq. (3.6)). -/
@[expose]
noncomputable def coordToWeightMinusTwo (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    (Fin n → ZMod p) →ₗ[ZMod p] sl2TensorSpace p m where
  toFun c := ∑ i : Fin n, c i • tensorBasisVec p m i
  map_add' c₁ c₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r c := by simp [smul_smul, Finset.smul_sum]

theorem coordToWeightMinusTwo_apply (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (c : Fin n → ZMod p) :
    coordToWeightMinusTwo p m c = ∑ i : Fin n, c i • tensorBasisVec p m i :=
  rfl

@[simp]
theorem coordToWeightMinusTwo_single (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (a : Fin n) :
    coordToWeightMinusTwo p m (Pi.single a 1) = tensorBasisVec p m a := by
  rw [coordToWeightMinusTwo_apply, Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    simp [Pi.single_eq_of_ne hba]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

/-- The coordinate map $\iota$ is injective whenever $0 < m_j$ and $(m_j : \mathbb{F}_p) \neq 0$
for all $j$. -/
theorem coordToWeightMinusTwo_injective (p : ℕ) [Fact p.Prime] {n : ℕ} {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hm_nz : ∀ j, (m j : ZMod p) ≠ 0) :
    Function.Injective (coordToWeightMinusTwo p m) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro c hc
  rw [LinearMap.mem_ker, coordToWeightMinusTwo_apply] at hc
  rw [Submodule.mem_bot]
  funext i
  exact Fintype.linearIndependent_iff.mp (linearIndependent_tensorBasisVec p hm₀ hm_nz) c hc i

theorem coordToWeightMinusTwo_mem_weightMinusTwoSubspace (p : ℕ) {n : ℕ} (m : Fin n → ℕ)
    (c : Fin n → ZMod p) :
    coordToWeightMinusTwo p m c ∈ weightMinusTwoSubspace p m := by
  rw [coordToWeightMinusTwo_apply]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (c i) (Submodule.subset_span (Set.mem_range_self i))

/-- The image of $\iota$ is $V[-2]$. -/
theorem range_coordToWeightMinusTwo (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    LinearMap.range (coordToWeightMinusTwo p m) = weightMinusTwoSubspace p m := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact coordToWeightMinusTwo_mem_weightMinusTwoSubspace p m c
  · dsimp only [weightMinusTwoSubspace]
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨Pi.single i 1, coordToWeightMinusTwo_single p m i⟩

/-- The linear isomorphism $\iota : \mathbb{F}_p^n \xrightarrow{\sim} V[-2]$ sending
$(c_1, \dots, c_n)$ to $\sum_{i=1}^n c_i f^{(i)} v$. -/
@[expose]
noncomputable def coordToWeightMinusTwoEquiv (p : ℕ) [Fact p.Prime] {n : ℕ} {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hm_nz : ∀ j, (m j : ZMod p) ≠ 0) :
    (Fin n → ZMod p) ≃ₗ[ZMod p] weightMinusTwoSubspace p m :=
  (LinearEquiv.ofInjective (coordToWeightMinusTwo p m)
    (coordToWeightMinusTwo_injective p hm₀ hm_nz)).trans
    (LinearEquiv.ofEq _ _ (range_coordToWeightMinusTwo p m))

@[simp]
theorem coordToWeightMinusTwoEquiv_coe (p : ℕ) [Fact p.Prime] {n : ℕ} {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hm_nz : ∀ j, (m j : ZMod p) ≠ 0) (c : Fin n → ZMod p) :
    (coordToWeightMinusTwoEquiv p hm₀ hm_nz c : sl2TensorSpace p m) =
      coordToWeightMinusTwo p m c := by
  rfl

/-- Whenever $0 < m_j$ and $(m_j : \mathbb{F}_p) \neq 0$, the subspace $V[-2]$ has dimension
$n$ over $\mathbb{F}_p$. -/
theorem finrank_weightMinusTwoSubspace {p n : ℕ} [Fact p.Prime] {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hm_nz : ∀ j, (m j : ZMod p) ≠ 0) :
    Module.finrank (ZMod p) (weightMinusTwoSubspace p m) = n := by
  rw [← (coordToWeightMinusTwoEquiv p hm₀ hm_nz).finrank_eq, Module.finrank_fin_fun]

theorem tensorE_coordToWeightMinusTwo (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (c : Fin n → ZMod p) :
    tensorE p m (coordToWeightMinusTwo p m c) =
      (∑ i : Fin n, c i * (m i : ZMod p)) • tensorHighestVec p m := by
  simp only [coordToWeightMinusTwo_apply, map_sum, map_smul, tensorE_tensorBasisVec, smul_smul,
    Finset.sum_smul]

theorem tensorHighestVec_ne_zero {p n : ℕ} [Fact p.Prime] (m : Fin n → ℕ) :
    tensorHighestVec p m ≠ 0 := by
  let Φ : MultilinearMap (RingHom.id (ZMod p))
      (fun j : Fin n ↦ TauCeti.Sl2Std (ZMod p) (m j)) (ZMod p) :=
    { toFun := fun x ↦ ∏ j : Fin n, (x j) 0
      map_update_add' := fun x j u v ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, TauCeti.Sl2Std.add_apply]
        have hrest : ∀ w : TauCeti.Sl2Std (ZMod p) (m j),
            ∏ k ∈ Finset.univ.erase j, (Function.update x j w k) 0 =
            ∏ k ∈ Finset.univ.erase j, (x k) 0 := fun w ↦
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest, hrest, hrest]
        ring
      map_update_smul' := fun x j c u ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        simp only [Function.update_self, TauCeti.Sl2Std.smul_apply, RingHom.id_apply]
        have hrest : ∀ w : TauCeti.Sl2Std (ZMod p) (m j),
            ∏ k ∈ Finset.univ.erase j, (Function.update x j w k) 0 =
            ∏ k ∈ Finset.univ.erase j, (x k) 0 := fun w ↦
          Finset.prod_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest, hrest]
        ring }
  intro h0
  have heval := congr_arg (PiTensorProduct.lift Φ) h0
  rw [tensorHighestVec, PiTensorProduct.lift.tprod, map_zero] at heval
  have hprod : Φ (fun j ↦ TauCeti.Sl2Std.basis (ZMod p) (m j) 0) = 1 := by
    simp [Φ, TauCeti.Sl2Std.basis_apply]
  rw [hprod] at heval
  exact one_ne_zero heval

theorem mem_singWeightMinusTwoSubspace_iff {p n : ℕ} [Fact p.Prime]
    (m : Fin n → ℕ) (c : Fin n → ZMod p) :
    coordToWeightMinusTwo p m c ∈ singWeightMinusTwoSubspace p m ↔
      ∑ i : Fin n, c i * (m i : ZMod p) = 0 := by
  simp only [singWeightMinusTwoSubspace, Submodule.mem_inf, LinearMap.mem_ker,
    coordToWeightMinusTwo_mem_weightMinusTwoSubspace, true_and, tensorE_coordToWeightMinusTwo,
    smul_eq_zero, tensorHighestVec_ne_zero m, or_false]

/-- Whenever $0 < m_j$ and $(m_j : \mathbb{F}_p) \neq 0$, the singular subspace
$\mathrm{Sing}\,V[-2]$ has dimension $n - 1$ over $\mathbb{F}_p$. -/
theorem finrank_singWeightMinusTwoSubspace {p n : ℕ} [Fact p.Prime] {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hm_nz : ∀ j, (m j : ZMod p) ≠ 0) :
    Module.finrank (ZMod p) (singWeightMinusTwoSubspace p m) = n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Module.Finite (ZMod p) (weightMinusTwoSubspace p m) :=
      Module.Finite.equiv (coordToWeightMinusTwoEquiv p hm₀ hm_nz)
    have hle := Submodule.finrank_mono (singWeightMinusTwoSubspace_le p m)
    rw [finrank_weightMinusTwoSubspace hm₀ hm_nz] at hle
    omega
  · let φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun c ↦ ∑ i : Fin n, c i * (m i : ZMod p)
        map_add' := fun c₁ c₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r c ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
    have hmap : Submodule.map (coordToWeightMinusTwo p m) (LinearMap.ker φ) =
        singWeightMinusTwoSubspace p m := by
      ext w
      simp only [Submodule.mem_map, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact (mem_singWeightMinusTwoSubspace_iff m c).mpr hc
      · intro hw
        have hwV : w ∈ weightMinusTwoSubspace p m := hw.1
        rw [← range_coordToWeightMinusTwo p m] at hwV
        rcases hwV with ⟨c, rfl⟩
        exact ⟨c, (mem_singWeightMinusTwoSubspace_iff m c).mp hw, rfl⟩
    have hequiv : LinearMap.ker φ ≃ₗ[ZMod p] singWeightMinusTwoSubspace p m :=
      (Submodule.equivMapOfInjective (coordToWeightMinusTwo p m)
        (coordToWeightMinusTwo_injective p hm₀ hm_nz) (LinearMap.ker φ)).trans
        (LinearEquiv.ofEq _ _ hmap)
    rw [← hequiv.finrank_eq]
    have hrange : LinearMap.range φ = ⊤ := by
      let i₀ : Fin n := ⟨0, hn⟩
      rw [eq_top_iff]
      intro r _
      refine ⟨(r * (m i₀ : ZMod p)⁻¹) • Pi.single i₀ 1, ?_⟩
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i₀]
      · simp only [Pi.single_eq_same, mul_one]
        rw [mul_assoc, inv_mul_cancel₀ (hm_nz i₀), mul_one]
      · intro j _ hji₀
        simp [Pi.single_eq_of_ne hji₀]
      · intro hi₀_mem
        exact absurd (Finset.mem_univ i₀) hi₀_mem
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    omega

/-- Under the standing bounds $q < p$ and $0 < m_j < q$, the singular subspace
$\mathrm{Sing}\,V[-2]$ has dimension $n - 1$ over $\mathbb{F}_p$. -/
theorem finrank_singWeightMinusTwoSubspace_of_lt {p q n : ℕ} [Fact p.Prime]
    (hqp : q < p) {m : Fin n → ℕ} (hm₀ : ∀ j, 0 < m j) (hmq : ∀ j, m j < q) :
    Module.finrank (ZMod p) (singWeightMinusTwoSubspace p m) = n - 1 := by
  refine finrank_singWeightMinusTwoSubspace hm₀ fun j ↦ ?_
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (hm₀ j) ((hmq j).trans hqp)

/-! ### Polynomial Lift of $\iota$ and $\mathbb{F}_p$-Hypergeometric Coefficients -/

/-- The $\mathbb{F}_p$-linear isomorphism lifting $\iota : \mathbb{F}_p^n \xrightarrow{\sim} V[-2]$
coefficientwise to polynomial vectors $I(z) \in (\mathbb{F}_p[z_1, \dots, z_n])^n$, represented as
finitely supported monomial-indexed coefficients in $V[-2]$. -/
@[expose]
noncomputable def iotaPoly (p : ℕ) [Fact p.Prime] {n : ℕ} {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hm_nz : ∀ j, (m j : ZMod p) ≠ 0) :
    (Fin n → MvPolynomial (Fin n) (ZMod p)) ≃ₗ[ZMod p]
      ((Fin n →₀ ℕ) →₀ weightMinusTwoSubspace p m) where
  toFun I :=
    Finsupp.onFinset (Finset.univ.biUnion fun j : Fin n ↦ (I j).support)
      (fun d ↦ coordToWeightMinusTwoEquiv p hm₀ hm_nz (fun j ↦ (I j).coeff d))
      (fun d hd ↦ by
        by_contra hnot
        apply hd
        have hall : (fun j : Fin n ↦ (I j).coeff d) = 0 := by
          funext j
          rw [Pi.zero_apply, ← MvPolynomial.notMem_support_iff]
          intro hmem
          exact hnot (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hmem⟩)
        rw [hall, map_zero])
  map_add' I₁ I₂ := by
    ext d : 1
    simp only [Finsupp.onFinset_apply, Finsupp.coe_add, Pi.add_apply]
    have hfun : (fun j : Fin n ↦ (I₁ j + I₂ j).coeff d) =
        (fun j ↦ (I₁ j).coeff d) + (fun j ↦ (I₂ j).coeff d) := by
      funext j; simp
    rw [hfun, map_add]
  map_smul' r I := by
    ext d : 1
    simp only [Finsupp.onFinset_apply, Finsupp.coe_smul, Pi.smul_apply, RingHom.id_apply]
    have hfun : (fun j : Fin n ↦ (r • I j).coeff d) =
        r • (fun j ↦ (I j).coeff d) := by
      funext j; simp
    rw [hfun, map_smul]
  invFun P j :=
    ∑ d ∈ P.support,
      MvPolynomial.monomial d ((coordToWeightMinusTwoEquiv p hm₀ hm_nz).symm (P d) j)
  left_inv I := by
    funext j
    ext d
    rw [MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
    split_ifs with hmem
    · simp [Finsupp.onFinset_apply]
    · rw [Finsupp.notMem_support_iff, Finsupp.onFinset_apply] at hmem
      have hzero : (fun j : Fin n ↦ (I j).coeff d) = 0 :=
        (coordToWeightMinusTwoEquiv p hm₀ hm_nz).map_eq_zero_iff.mp hmem
      exact (congr_fun hzero j).symm
  right_inv P := by
    ext d : 1
    simp only [Finsupp.onFinset_apply]
    have hcoeff : (fun j : Fin n ↦
        (∑ d' ∈ P.support,
          MvPolynomial.monomial d'
            ((coordToWeightMinusTwoEquiv p hm₀ hm_nz).symm (P d') j)).coeff d) =
        (coordToWeightMinusTwoEquiv p hm₀ hm_nz).symm (P d) := by
      funext j
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hmem
      · rfl
      · rw [Finsupp.notMem_support_iff.mp hmem, map_zero, Pi.zero_apply]
    rw [hcoeff, LinearEquiv.apply_symm_apply]

@[simp]
theorem iotaPoly_apply (p : ℕ) [Fact p.Prime] {n : ℕ} {m : Fin n → ℕ}
    (hm₀ : ∀ j, 0 < m j) (hm_nz : ∀ j, (m j : ZMod p) ≠ 0)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) (d : Fin n →₀ ℕ) :
    iotaPoly p hm₀ hm_nz I d =
      coordToWeightMinusTwoEquiv p hm₀ hm_nz (fun j ↦ (I j).coeff d) := by
  rfl

/-- The submodule $\mathrm{Sing}\,V[-2][z] = \mathrm{Sing}\,V[-2] \otimes_{\mathbb{F}_p}
\mathbb{F}_p[z_1, \dots, z_n]$ inside $\left(\bigotimes_{j=1}^n V_{m_j}\right)
\otimes_{\mathbb{F}_p} \mathbb{F}_p[z_1, \dots, z_n]$. -/
@[expose]
noncomputable def singWeightMinusTwoPolySubspace (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    Submodule (ZMod p) (sl2TensorSpace p m ⊗[ZMod p] MvPolynomial (Fin n) (ZMod p)) :=
  LinearMap.range
    (TensorProduct.map (singWeightMinusTwoSubspace p m).subtype LinearMap.id)

/-- Tensor-product realization of $\iota I(z) = \sum_{i=1}^n f^{(i)} v \otimes I_i(z)$ in
$\left(\bigotimes_{j=1}^n V_{m_j}\right) \otimes_{\mathbb{F}_p} \mathbb{F}_p[z_1, \dots, z_n]$. -/
@[expose]
noncomputable def iotaTensorPoly (p : ℕ) {n : ℕ} (m : Fin n → ℕ) :
    (Fin n → MvPolynomial (Fin n) (ZMod p)) →ₗ[ZMod p]
      (sl2TensorSpace p m ⊗[ZMod p] MvPolynomial (Fin n) (ZMod p)) where
  toFun I := ∑ i : Fin n, tensorBasisVec p m i ⊗ₜ[ZMod p] I i
  map_add' I₁ I₂ := by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]
  map_smul' r I := by simp [TensorProduct.tmul_smul, Finset.smul_sum]

@[simp]
theorem iotaTensorPoly_apply (p : ℕ) {n : ℕ} (m : Fin n → ℕ)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) :
    iotaTensorPoly p m I = ∑ i : Fin n, tensorBasisVec p m i ⊗ₜ[ZMod p] I i :=
  rfl

/-- Monomial expansion $\iota I(z) = \sum_d \iota(I_d) \otimes z^d$ in
$\left(\bigotimes_{j=1}^n V_{m_j}\right) \otimes_{\mathbb{F}_p} \mathbb{F}_p[z_1, \dots, z_n]$. -/
theorem iotaTensorPoly_eq_sum_monomial (p : ℕ) {n : ℕ} (m : Fin n → ℕ)
    (I : Fin n → MvPolynomial (Fin n) (ZMod p)) :
    iotaTensorPoly p m I =
      ∑ d ∈ Finset.univ.biUnion (fun i : Fin n ↦ (I i).support),
        coordToWeightMinusTwo p m (fun i ↦ (I i).coeff d) ⊗ₜ[ZMod p]
          MvPolynomial.monomial d 1 := by
  classical
  let S : Finset (Fin n →₀ ℕ) := Finset.univ.biUnion fun i : Fin n ↦ (I i).support
  have hI_sum : ∀ i : Fin n,
      I i = ∑ d ∈ S, (I i).coeff d • MvPolynomial.monomial d (1 : ZMod p) := by
    intro i
    conv_lhs => rw [MvPolynomial.as_sum (I i)]
    have hsub : (I i).support ⊆ S := fun d hd ↦
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hd⟩
    rw [Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro d _
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    · intro d _ hd
      rw [MvPolynomial.notMem_support_iff.mp hd, map_zero]
  rw [iotaTensorPoly_apply]
  conv_lhs =>
    arg 2
    ext i
    rw [hI_sum i, TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  rw [coordToWeightMinusTwo_apply, TensorProduct.sum_tmul]
  apply Finset.sum_congr rfl
  intro i _
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- For every $l \ge 1$ and every multi-index $d$, the $d$-th coefficient of the
$\mathbb{F}_p$-hypergeometric solution $I^{[l]}(z)$ maps under $\iota$ into
$\mathrm{Sing}\,V[-2]$. -/
theorem hypergeomSol_coeff_mem_singWeightMinusTwoSubspace {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    {l : ℕ} (hl : 1 ≤ l) (d : Fin n →₀ ℕ) :
    coordToWeightMinusTwo p m (fun j ↦ (hypergeomSol p q m l j).coeff d) ∈
      singWeightMinusTwoSubspace p m := by
  rw [mem_singWeightMinusTwoSubspace_iff]
  simpa [mul_comm] using (hypergeomSol_coeff_weight_eq hq hqp hm₀ hmq hl d).1

/-- For every $l \ge 1$, the embedded polynomial $\iota I^{[l]}(z)$ belongs to
$\mathrm{Sing}\,V[-2][z] = \mathrm{Sing}\,V[-2] \otimes_{\mathbb{F}_p} \mathbb{F}_p[z]$. -/
theorem iotaTensorPoly_hypergeomSol_mem_sing {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hqp : q < p) {m : Fin n → ℕ}
    (hm₀ : ∀ i, 0 < m i) (hmq : ∀ i, m i < q)
    {l : ℕ} (hl : 1 ≤ l) :
    iotaTensorPoly p m (hypergeomSol p q m l) ∈
      singWeightMinusTwoPolySubspace p m := by
  rw [iotaTensorPoly_eq_sum_monomial]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  refine ⟨⟨coordToWeightMinusTwo p m (fun i ↦ (hypergeomSol p q m l i).coeff d),
    hypergeomSol_coeff_mem_singWeightMinusTwoSubspace hq hqp hm₀ hmq hl d⟩ ⊗ₜ[ZMod p]
    MvPolynomial.monomial d 1, ?_⟩
  simp

/-! ### Casimir Operators $\Omega_{ij}^{\mathfrak{sl}_2}$ -/

/-- The $\mathfrak{sl}_2$ Casimir operator
$\Omega_{ij}^{\mathfrak{sl}_2} = \frac{1}{2} h^{(i)} h^{(j)} + e^{(i)} f^{(j)} +
f^{(i)} e^{(j)} - \frac{m_i m_j}{2}\mathrm{Id}$ on $\bigotimes_{k=1}^n V_{m_k}$ for $i \ne j$. -/
@[expose]
noncomputable def casimirSl2Op (p : ℕ) {n : ℕ} (m : Fin n → ℕ)
    (i j : Fin n) : Module.End (ZMod p) (sl2TensorSpace p m) :=
  if i = j then 0
  else
    ((2 : ZMod p)⁻¹) •
        (tensorSiteOp p m i (TauCeti.Sl2Std.diag (ZMod p) (m i)) *
          tensorSiteOp p m j (TauCeti.Sl2Std.diag (ZMod p) (m j))) +
      tensorSiteOp p m i (TauCeti.Sl2Std.raise (ZMod p) (m i)) *
        tensorSiteOp p m j (TauCeti.Sl2Std.lower (ZMod p) (m j)) +
      tensorSiteOp p m i (TauCeti.Sl2Std.lower (ZMod p) (m i)) *
        tensorSiteOp p m j (TauCeti.Sl2Std.raise (ZMod p) (m j)) -
      (((m i : ZMod p) * (m j : ZMod p)) * (2 : ZMod p)⁻¹) • LinearMap.id

private theorem tensorSiteOp_comp_tprod {p n : ℕ} (m : Fin n → ℕ)
    {i j : Fin n} (hij : i ≠ j)
    (Ti : Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) (m i)))
    (Tj : Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) (m j)))
    (x : ∀ r : Fin n, TauCeti.Sl2Std (ZMod p) (m r)) :
    (tensorSiteOp p m i Ti * tensorSiteOp p m j Tj) (PiTensorProduct.tprod (ZMod p) x) =
      PiTensorProduct.tprod (ZMod p)
        (Function.update (Function.update x j (Tj (x j))) i (Ti (x i))) := by
  rw [mul_apply_eq_comp, tensorSiteOp_tprod, tensorSiteOp_tprod, Function.update_of_ne hij]

private theorem tensorSiteOp_comm {p n : ℕ} (m : Fin n → ℕ)
    {i j : Fin n} (hij : i ≠ j)
    (Ti : Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) (m i)))
    (Tj : Module.End (ZMod p) (TauCeti.Sl2Std (ZMod p) (m j))) :
    tensorSiteOp p m i Ti * tensorSiteOp p m j Tj =
      tensorSiteOp p m j Tj * tensorSiteOp p m i Ti := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun x ↦ ?_)
  change (tensorSiteOp p m i Ti * tensorSiteOp p m j Tj) (PiTensorProduct.tprod (ZMod p) x) =
    (tensorSiteOp p m j Tj * tensorSiteOp p m i Ti) (PiTensorProduct.tprod (ZMod p) x)
  rw [tensorSiteOp_comp_tprod m hij, tensorSiteOp_comp_tprod m (Ne.symm hij),
    Function.update_comm hij]

theorem casimirSl2Op_symm (p : ℕ) {n : ℕ} (m : Fin n → ℕ) (i j : Fin n) :
    casimirSl2Op p m j i = casimirSl2Op p m i j := by
  by_cases hij : i = j
  · subst hij; rfl
  · dsimp only [casimirSl2Op]
    simp only [hij, Ne.symm hij, ↓reduceIte]
    rw [tensorSiteOp_comm m (Ne.symm hij)
        (TauCeti.Sl2Std.diag (ZMod p) (m j)) (TauCeti.Sl2Std.diag (ZMod p) (m i)),
      tensorSiteOp_comm m (Ne.symm hij)
        (TauCeti.Sl2Std.raise (ZMod p) (m j)) (TauCeti.Sl2Std.lower (ZMod p) (m i)),
      tensorSiteOp_comm m (Ne.symm hij)
        (TauCeti.Sl2Std.lower (ZMod p) (m j)) (TauCeti.Sl2Std.raise (ZMod p) (m i))]
    have hmul : (m j : ZMod p) * (m i : ZMod p) = (m i : ZMod p) * (m j : ZMod p) := mul_comm _ _
    rw [hmul]
    abel

private theorem casimirSl2Op_tensorBasisVec_left {p n : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (m : Fin n → ℕ) {i j : Fin n} (hij : i ≠ j) :
    casimirSl2Op p m i j (tensorBasisVec p m i) =
      (m i : ZMod p) • tensorBasisVec p m j - (m j : ZMod p) • tensorBasisVec p m i := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hdvd ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp hdvd)
  let base : ∀ r : Fin n, TauCeti.Sl2Std (ZMod p) (m r) :=
    Function.update (fun r ↦ TauCeti.Sl2Std.basis (ZMod p) (m r) 0) i
      (TauCeti.Sl2Std.lower (ZMod p) (m i) (TauCeti.Sl2Std.basis (ZMod p) (m i) 0))
  have hbj : base j = TauCeti.Sl2Std.basis (ZMod p) (m j) 0 :=
    Function.update_of_ne (Ne.symm hij) _ _
  have hbi : base i =
      TauCeti.Sl2Std.lower (ZMod p) (m i) (TauCeti.Sl2Std.basis (ZMod p) (m i) 0) :=
    Function.update_self i _ _
  have hterm1 :
      PiTensorProduct.tprod (ZMod p)
        (Function.update
          (Function.update base j (TauCeti.Sl2Std.diag (ZMod p) (m j) (base j))) i
          (TauCeti.Sl2Std.diag (ZMod p) (m i) (base i))) =
      (((m i : ZMod p) - 2) * (m j : ZMod p)) • tensorBasisVec p m i := by
    rw [hbj, hbi, diag_basis_zero_eq, diag_lower_basis_zero_eq,
      MultilinearMap.map_update_smul (PiTensorProduct.tprod (ZMod p)),
      Function.update_comm (Ne.symm hij),
      MultilinearMap.map_update_smul (PiTensorProduct.tprod (ZMod p)), smul_smul]
    congr 1
    rw [tensorBasisVec_eq_tprod]
    refine congrArg (PiTensorProduct.tprod (ZMod p)) (funext fun r ↦ ?_)
    by_cases hrj : r = j
    · subst hrj; simp [base, Ne.symm hij]
    · by_cases hri : r = i
      · subst hri; simp [base, hrj]
      · simp [base, hrj, hri]
  have hterm2 :
      PiTensorProduct.tprod (ZMod p)
        (Function.update
          (Function.update base j (TauCeti.Sl2Std.lower (ZMod p) (m j) (base j))) i
          (TauCeti.Sl2Std.raise (ZMod p) (m i) (base i))) =
      (m i : ZMod p) • tensorBasisVec p m j := by
    rw [hbj, hbi, raise_lower_basis_zero_eq,
      MultilinearMap.map_update_smul (PiTensorProduct.tprod (ZMod p))]
    congr 1
    rw [tensorBasisVec_eq_tprod]
    refine congrArg (PiTensorProduct.tprod (ZMod p)) (funext fun r ↦ ?_)
    by_cases hri : r = i
    · subst hri; simp [base, hij]
    · by_cases hrj : r = j
      · subst hrj; simp [base, hri]
      · simp [base, hri, hrj]
  have hterm3 :
      PiTensorProduct.tprod (ZMod p)
        (Function.update
          (Function.update base j (TauCeti.Sl2Std.raise (ZMod p) (m j) (base j))) i
          (TauCeti.Sl2Std.lower (ZMod p) (m i) (base i))) = 0 := by
    rw [hbj, raise_basis_zero_eq, Function.update_comm (Ne.symm hij)]
    exact MultilinearMap.map_coord_zero (PiTensorProduct.tprod (ZMod p)) j
      (Function.update_self j 0 _)
  dsimp only [casimirSl2Op]
  simp only [hij, ↓reduceIte, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  have hvec : tensorBasisVec p m i = PiTensorProduct.tprod (ZMod p) base :=
    tensorBasisVec_eq_tprod p m i
  conv_lhs =>
    arg 1; arg 1; arg 1; arg 2
    rw [hvec, tensorSiteOp_comp_tprod m hij, hterm1]
  conv_lhs =>
    arg 1; arg 1; arg 2
    rw [hvec, tensorSiteOp_comp_tprod m hij, hterm2]
  conv_lhs =>
    arg 1; arg 2
    rw [hvec, tensorSiteOp_comp_tprod m hij, hterm3]
  rw [add_zero, smul_smul]
  have hcoeff :
      (2 : ZMod p)⁻¹ * (((m i : ZMod p) - 2) * (m j : ZMod p)) -
        (m i : ZMod p) * (m j : ZMod p) * (2 : ZMod p)⁻¹ =
      -(m j : ZMod p) := by
    field_simp [h2]
    ring
  calc
    ((2 : ZMod p)⁻¹ * (((m i : ZMod p) - 2) * (m j : ZMod p))) • tensorBasisVec p m i +
        (m i : ZMod p) • tensorBasisVec p m j -
        ((m i : ZMod p) * (m j : ZMod p) * (2 : ZMod p)⁻¹) • tensorBasisVec p m i
      = (m i : ZMod p) • tensorBasisVec p m j +
          ((2 : ZMod p)⁻¹ * (((m i : ZMod p) - 2) * (m j : ZMod p)) -
            (m i : ZMod p) * (m j : ZMod p) * (2 : ZMod p)⁻¹) • tensorBasisVec p m i := by
        module
    _ = (m i : ZMod p) • tensorBasisVec p m j -
          (m j : ZMod p) • tensorBasisVec p m i := by
        rw [hcoeff]
        module

private theorem casimirSl2Op_tensorBasisVec_of_ne {p n : ℕ} (m : Fin n → ℕ)
    {i j k : Fin n} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    casimirSl2Op p m i j (tensorBasisVec p m k) = 0 := by
  let base : ∀ r : Fin n, TauCeti.Sl2Std (ZMod p) (m r) :=
    Function.update (fun r ↦ TauCeti.Sl2Std.basis (ZMod p) (m r) 0) k
      (TauCeti.Sl2Std.lower (ZMod p) (m k) (TauCeti.Sl2Std.basis (ZMod p) (m k) 0))
  have hbj : base j = TauCeti.Sl2Std.basis (ZMod p) (m j) 0 :=
    Function.update_of_ne (Ne.symm hkj) _ _
  have hbi : base i = TauCeti.Sl2Std.basis (ZMod p) (m i) 0 :=
    Function.update_of_ne (Ne.symm hki) _ _
  have hterm1 :
      PiTensorProduct.tprod (ZMod p)
        (Function.update
          (Function.update base j (TauCeti.Sl2Std.diag (ZMod p) (m j) (base j))) i
          (TauCeti.Sl2Std.diag (ZMod p) (m i) (base i))) =
      ((m i : ZMod p) * (m j : ZMod p)) • tensorBasisVec p m k := by
    rw [hbj, hbi, diag_basis_zero_eq, diag_basis_zero_eq,
      MultilinearMap.map_update_smul (PiTensorProduct.tprod (ZMod p)),
      Function.update_comm (Ne.symm hij),
      MultilinearMap.map_update_smul (PiTensorProduct.tprod (ZMod p)), smul_smul]
    congr 1
    rw [tensorBasisVec_eq_tprod]
    refine congrArg (PiTensorProduct.tprod (ZMod p)) (funext fun r ↦ ?_)
    by_cases hrj : r = j
    · subst hrj; simp [base, Ne.symm hkj]
    · by_cases hri : r = i
      · subst hri; simp [base, hrj, Ne.symm hki]
      · simp [base, hrj, hri]
  have hterm2 :
      PiTensorProduct.tprod (ZMod p)
        (Function.update
          (Function.update base j (TauCeti.Sl2Std.lower (ZMod p) (m j) (base j))) i
          (TauCeti.Sl2Std.raise (ZMod p) (m i) (base i))) = 0 := by
    rw [hbi, raise_basis_zero_eq]
    exact MultilinearMap.map_coord_zero (PiTensorProduct.tprod (ZMod p)) i
      (Function.update_self i 0 _)
  have hterm3 :
      PiTensorProduct.tprod (ZMod p)
        (Function.update
          (Function.update base j (TauCeti.Sl2Std.raise (ZMod p) (m j) (base j))) i
          (TauCeti.Sl2Std.lower (ZMod p) (m i) (base i))) = 0 := by
    rw [hbj, raise_basis_zero_eq, Function.update_comm (Ne.symm hij)]
    exact MultilinearMap.map_coord_zero (PiTensorProduct.tprod (ZMod p)) j
      (Function.update_self j 0 _)
  dsimp only [casimirSl2Op]
  simp only [hij, ↓reduceIte, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply]
  have hvec : tensorBasisVec p m k = PiTensorProduct.tprod (ZMod p) base :=
    tensorBasisVec_eq_tprod p m k
  conv_lhs =>
    arg 1; arg 1; arg 1; arg 2
    rw [hvec, tensorSiteOp_comp_tprod m hij, hterm1]
  conv_lhs =>
    arg 1; arg 1; arg 2
    rw [hvec, tensorSiteOp_comp_tprod m hij, hterm2]
  conv_lhs =>
    arg 1; arg 2
    rw [hvec, tensorSiteOp_comp_tprod m hij, hterm3]
  rw [add_zero, add_zero, smul_smul, sub_eq_zero]
  congr 1
  ring

/-- $\Omega_{ij}^{\mathfrak{sl}_2}$ intertwines the matrix $\Omega_{ij}$ via $\iota$:
$\Omega_{ij}^{\mathfrak{sl}_2}(\iota(c)) = \iota(\Omega_{ij} c)$ for all $c \in \mathbb{F}_p^n$. -/
theorem casimirSl2Op_intertwines_omegaMat {p n : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (m : Fin n → ℕ) (i j : Fin n) (c : Fin n → ZMod p) :
    casimirSl2Op p m i j (coordToWeightMinusTwo p m c) =
      coordToWeightMinusTwo p m (omegaMat p m i j *ᵥ c) := by
  by_cases hij : i = j
  · subst hij
    simp [casimirSl2Op]
  · simp only [coordToWeightMinusTwo_apply, map_sum, map_smul]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest_lhs :
        ∑ k ∈ (Finset.univ.erase i).erase j,
          c k • casimirSl2Op p m i j (tensorBasisVec p m k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      rw [casimirSl2Op_tensorBasisVec_of_ne m hij hk.2.1 hk.1, smul_zero]
    rw [hrest_lhs, casimirSl2Op_tensorBasisVec_left hp2 m hij,
      ← casimirSl2Op_symm p m i j, casimirSl2Op_tensorBasisVec_left hp2 m (Ne.symm hij),
      add_zero]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest_rhs :
        ∑ k ∈ (Finset.univ.erase i).erase j,
          (omegaMat p m i j *ᵥ c) k • tensorBasisVec p m k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_erase, Finset.mem_erase] at hk
      rw [omegaMat_mulVec_of_ne m hk.2.1 hk.1 c, zero_smul]
    rw [hrest_rhs, omegaMat_mulVec_left m hij c, omegaMat_mulVec_right m hij c, add_zero]
    module

/-- Each Casimir operator $\Omega_{ij}^{\mathfrak{sl}_2}$ maps the subspace $V[-2]$ into the
singular subspace $\mathrm{Sing}\,V[-2]$. -/
theorem casimirSl2Op_mem_singWeightMinusTwoSubspace {p n : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (m : Fin n → ℕ) (i j : Fin n)
    {w : sl2TensorSpace p m} (hw : w ∈ weightMinusTwoSubspace p m) :
    casimirSl2Op p m i j w ∈ singWeightMinusTwoSubspace p m := by
  rw [← range_coordToWeightMinusTwo p m] at hw
  rcases hw with ⟨c, rfl⟩
  rw [casimirSl2Op_intertwines_omegaMat hp2 m i j c, mem_singWeightMinusTwoSubspace_iff]
  simpa [mul_comm] using sum_m_mul_omegaMat_mulVec p m i j c

/-- Each Casimir operator $\Omega_{ij}^{\mathfrak{sl}_2}$ maps $V[-2]$ into
$\mathrm{Sing}\,V[-2]$. -/
theorem casimirSl2Op_mapsTo_sing {p n : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (m : Fin n → ℕ) (i j : Fin n) :
    Set.MapsTo (casimirSl2Op p m i j)
      (weightMinusTwoSubspace p m) (singWeightMinusTwoSubspace p m) :=
  fun _ hw ↦ casimirSl2Op_mem_singWeightMinusTwoSubspace hp2 m i j hw

/-- Each Casimir operator $\Omega_{ij}^{\mathfrak{sl}_2}$ preserves $\mathrm{Sing}\,V[-2]$. -/
theorem casimirSl2Op_stabilizes_sing {p n : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (m : Fin n → ℕ) (i j : Fin n) :
    Set.MapsTo (casimirSl2Op p m i j)
      (singWeightMinusTwoSubspace p m) (singWeightMinusTwoSubspace p m) :=
  fun _ hw ↦ casimirSl2Op_mem_singWeightMinusTwoSubspace hp2 m i j hw.1

end Papers.arxiv_2010_11275
end
