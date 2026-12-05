module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavel Gvozdevsky, "Commutator lengths in
   general linear group over a skew-field", arXiv:2008.11773 (v3),
   https://arxiv.org/abs/2008.11773, DOI: https://doi.org/10.1007/s10958-022-05975-w. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2008_11773.ConjugacyReduction
public import Papers.arxiv_2008_11773.DivisionAlgebraRescaling

import PaperLib.LinearAlgebra.GeneralLinearGroup.DieudonneDeterminant
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import Papers.arxiv_2008_11773.SylvesterRegularity

/-!
# Upper Bound on Elementary Commutator Width (Theorem 2)

Section 4 (Lemma 11 and Theorem 2) of Pavel Gvozdevsky, *Commutator lengths in general linear
group over a skew-field* (`arXiv:2008.11773v3`):

1. **Single-commutator realization of unit-commutator Gauss forms** (Lemma 11):
   * `exists_commutatorElement_eq_of_lower_mul_diag_mul_upper`,
     `isCommutatorProduct_one_gl_of_lower_mul_diag_mul_upper`: if `v ∈ V`, `u ∈ U`, and each
     `ε i` is a single commutator in `Dˣ`, then `v * diag(ε) * u` is a single commutator in
     `GL (Fin n) D` (clarifying the typographical slip `v⁻¹` → `v'⁻¹` in `[v' h₁ v'⁻¹, u' τ
     v'⁻¹]`).
   * `exists_commutatorElement_mem_elementary_eq_of_lower_mul_diag_mul_upper`,
     `isCommutatorProduct_one_elementary_of_lower_mul_diag_mul_upper`: when additionally
     `ε 0 = 1` and `ε 1 = 1`, both commutator factors belong to `E(n, D)`.
2. **Theorem 2** and unified `ℕ∞` ceiling bounds:
   * `enatCeilDiv`: extended-natural ceiling division `⌈c / m⌉` (`⊤ ↦ ⊤`).
   * `theorem_upper_gl` (`C ≤ ⌈c₀ / n⌉` for `2 ≤ n`), `theorem_upper_elementary`
     (`C' ≤ ⌈c₀ / (n - 2)⌉` for `3 ≤ n`), and unified `theorem_upper_gl_enat`,
     `theorem_upper_elementary_enat`, `theorem_upper` without finiteness assumptions on `c`.
3. **Non-vacuity witness on `ℍ[ℝ]`**:
   * `nonCentralElemGLWidth_finTwo_quatReal_le_one` (`C ≤ 1` at `n = 2`) and
     `nonCentralElemWidth_finThree_quatReal_le_one` (`C' ≤ 1` at `n = 3`) via
     `commutatorWidth_quaternion_real_units`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2008.11773v3`, Section 4, lines 507–517 and 552–593):
Lemma 11 and Theorem 2.

## Formalization notes

The typographical slip `v⁻¹` for `v'⁻¹` in the displayed commutator `[v' h₁ v'⁻¹, u' τ v⁻¹]`
on `main.tex` line 570 is clarified in `exists_commutator_factors_of_lower_mul_diag_mul_upper`;
see `README.md` (`## Formalization Notes`).
-/

public section

open scoped commutatorElement _root_.Quaternion

namespace Papers.arxiv_2008_11773

/-! ### 1. List-product and single-commutator realization (Lemma 11) -/

section LemmaOneComm

private lemma prod_ofFn_ge_two {G : Type*} [Monoid G] {n : ℕ} (hn : 2 ≤ n) (f : Fin n → G) :
    (List.ofFn f).prod =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
        (List.ofFn fun j : Fin (n - 2) ↦ f ⟨j.1 + 2, by omega⟩).prod := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, mul_assoc]
  congr 2

private lemma prod_ofFn_balanced_pairs {D : Type*} [DivisionRing D] {n : ℕ} (hn : 2 ≤ n)
    (a₀ b₀ : Fin n → Dˣ) :
    let A_tail : Dˣ := (List.ofFn fun j : Fin (n - 2) ↦ a₀ ⟨j.1 + 2, by omega⟩).prod
    let B_tail : Dˣ := (List.ofFn fun j : Fin (n - 2) ↦ b₀ ⟨j.1 + 2, by omega⟩).prod
    let a : Fin n → Dˣ := fun i ↦ if i.1 = 0 then A_tail⁻¹ else if i.1 = 1 then 1 else a₀ i
    let b : Fin n → Dˣ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then B_tail⁻¹ else b₀ i
    (List.ofFn a).prod = 1 ∧ (List.ofFn b).prod = 1 := by
  intro A_tail B_tail a b
  have ha_tail : (List.ofFn fun j : Fin (n - 2) ↦ a ⟨j.1 + 2, by omega⟩).prod = A_tail := by
    congr 1
  have hb_tail : (List.ofFn fun j : Fin (n - 2) ↦ b ⟨j.1 + 2, by omega⟩).prod = B_tail := by
    congr 1
  refine ⟨?_, ?_⟩
  · rw [prod_ofFn_ge_two hn a, ha_tail]
    have ha0 : a ⟨0, by omega⟩ = A_tail⁻¹ := by simp [a]
    have ha1 : a ⟨1, by omega⟩ = 1 := by simp [a]
    rw [ha0, ha1, mul_one, inv_mul_cancel]
  · rw [prod_ofFn_ge_two hn b, hb_tail]
    have hb0 : b ⟨0, by omega⟩ = 1 := by simp [b]
    have hb1 : b ⟨1, by omega⟩ = B_tail⁻¹ := by simp [b]
    rw [hb0, hb1, one_mul, inv_mul_cancel]

private lemma exists_commutator_factors_of_lower_mul_diag_mul_upper
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n) {v u : GL (Fin n) D}
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    {ε a b : Fin n → Dˣ} (hε : ∀ i : Fin n, ⁅a i, b i⁆ = ε i) :
    ∃ (v' u' : GL (Fin n) D) (a' : Fin n → Dˣ),
      v' ∈ Matrix.lowerUnitriangularGroup (Fin n) D ∧
      u' ∈ TauCeti.upperUnitriangularGroup (Fin n) D ∧
      (List.ofFn a').prod = (List.ofFn a).prod ∧
      ⁅v' * TauCeti.diagGL a' * v'⁻¹, u' * TauCeti.diagGL b * v'⁻¹⁆ =
        v * TauCeti.diagGL ε * u := by
  obtain ⟨t, _, _, hcomm_a', hprod_a', hinj_a'⟩ :=
    exists_central_rescaling_injective_reducedNorm hdim hn a
  let a' : Fin n → Dˣ := fun i ↦ Units.map (algebraMap K D).toMonoidHom (t i) * a i
  let h₁ : GL (Fin n) D := TauCeti.diagGL a'
  let τ : GL (Fin n) D := TauCeti.diagGL b
  let h₂ : GL (Fin n) D := τ * h₁⁻¹ * τ⁻¹
  let c : Fin n → Dˣ := fun i ↦ b i * (a' i)⁻¹ * (b i)⁻¹
  have hh₂_eq : h₂ = TauCeti.diagGL c := by
    dsimp only [h₂, τ, h₁, c]
    simp only [← map_inv, ← map_mul]
    rfl
  have hh₁₂ : h₁ * h₂ = TauCeti.diagGL ε := by
    dsimp only [h₁]
    rw [hh₂_eq, ← map_mul]
    congr 1
    funext i
    dsimp only [Pi.mul_apply, c]
    rw [← hε i, ← hcomm_a' i (b i), commutatorElement_def]
    dsimp only [a']
    group
  have hinj_c : Function.Injective (fun i : Fin n ↦ TauCeti.Algebra.reducedNorm K D (c i : D)) :=
    injective_reducedNorm_conj_inv b hinj_a'
  obtain ⟨v', hv', hv'_comm⟩ :=
    exists_lowerUnitriangularGroup_commutator_of_injective_reducedNorm hinj_a' hv
  obtain ⟨u', hu', hu'_comm⟩ :=
    exists_upperUnitriangular_commutator_of_injective_reducedNorm hinj_c hu
  have hvh : v' * h₁ * v'⁻¹ = v * h₁ := by
    change ⁅v', h₁⁆ = v at hv'_comm
    rw [← hv'_comm, commutatorElement_def]
    group
  have huh : u' * h₂ * u'⁻¹ = h₂ * u := by
    rw [← hh₂_eq] at hu'_comm
    change ⁅h₂⁻¹, u'⁆ = u at hu'_comm
    rw [← hu'_comm, commutatorElement_def]
    group
  refine ⟨v', u', a', hv', hu', hprod_a', ?_⟩
  calc
    ⁅v' * TauCeti.diagGL a' * v'⁻¹, u' * TauCeti.diagGL b * v'⁻¹⁆
        = (v' * h₁ * v'⁻¹) * (u' * h₂ * u'⁻¹) := by
            dsimp only [h₁, h₂, τ]
            rw [commutatorElement_def]
            group
    _ = (v * h₁) * (h₂ * u) := by rw [hvh, huh]
    _ = v * (h₁ * h₂) * u := by group
    _ = v * TauCeti.diagGL ε * u := by rw [hh₁₂]

/-- **Lemma 11, Part 1**: if `1 < dim_K D < ∞`, `2 ≤ n`, `v ∈ V`, `u ∈ U`,
and each `ε i` is a single commutator in `Dˣ`, then `v * diag(ε) * u` is a single commutator in
`GL (Fin n) D`. -/
theorem exists_commutatorElement_eq_of_lower_mul_diag_mul_upper
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n) {v u : GL (Fin n) D}
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    {ε : Fin n → Dˣ} (hε : ∀ i : Fin n, Group.IsCommutatorProduct 1 (ε i)) :
    ∃ x y : GL (Fin n) D, ⁅x, y⁆ = v * TauCeti.diagGL ε * u := by
  have hpair : ∀ i : Fin n, ∃ a b : Dˣ, ⁅a, b⁆ = ε i := fun i ↦
    Group.isCommutatorProduct_one_iff_mem_commutatorSet.mp (hε i)
  let a : Fin n → Dˣ := fun i ↦ (hpair i).choose
  let b : Fin n → Dˣ := fun i ↦ (hpair i).choose_spec.choose
  have hab : ∀ i : Fin n, ⁅a i, b i⁆ = ε i := fun i ↦ (hpair i).choose_spec.choose_spec
  obtain ⟨v', u', a', _, _, _, hcomm⟩ :=
    exists_commutator_factors_of_lower_mul_diag_mul_upper hdim hn hv hu hab
  exact ⟨v' * TauCeti.diagGL a' * v'⁻¹, u' * TauCeti.diagGL b * v'⁻¹, hcomm⟩

/-- `Group.IsCommutatorProduct 1` form of `exists_commutatorElement_eq_of_lower_mul_diag_mul_upper`.
-/
theorem isCommutatorProduct_one_gl_of_lower_mul_diag_mul_upper
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n) {v u : GL (Fin n) D}
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    {ε : Fin n → Dˣ} (hε : ∀ i : Fin n, Group.IsCommutatorProduct 1 (ε i)) :
    Group.IsCommutatorProduct 1 (v * TauCeti.diagGL ε * u) := by
  obtain ⟨x, y, hxy⟩ :=
    exists_commutatorElement_eq_of_lower_mul_diag_mul_upper hdim hn hv hu hε
  exact Group.isCommutatorProduct_one_iff_mem_commutatorSet.mpr ⟨x, y, hxy⟩

/-- **Lemma 11, Part 2**: if additionally `ε 0 = 1` and `ε 1 = 1`, then
`v * diag(ε) * u` is a commutator of two elements of `E(n, D)`. -/
theorem exists_commutatorElement_mem_elementary_eq_of_lower_mul_diag_mul_upper
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n) {v u : GL (Fin n) D}
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    {ε : Fin n → Dˣ} (hε : ∀ i : Fin n, Group.IsCommutatorProduct 1 (ε i))
    (hε0 : ε ⟨0, by omega⟩ = 1) (hε1 : ε ⟨1, by omega⟩ = 1) :
    ∃ x ∈ TauCeti.elementarySubgroup (Fin n) D,
      ∃ y ∈ TauCeti.elementarySubgroup (Fin n) D,
        ⁅x, y⁆ = v * TauCeti.diagGL ε * u := by
  have hpair : ∀ i : Fin n, ∃ a b : Dˣ, ⁅a, b⁆ = ε i := fun i ↦
    Group.isCommutatorProduct_one_iff_mem_commutatorSet.mp (hε i)
  let a₀ : Fin n → Dˣ := fun i ↦ (hpair i).choose
  let b₀ : Fin n → Dˣ := fun i ↦ (hpair i).choose_spec.choose
  have hab₀ : ∀ i : Fin n, ⁅a₀ i, b₀ i⁆ = ε i := fun i ↦ (hpair i).choose_spec.choose_spec
  let A_tail : Dˣ := (List.ofFn fun j : Fin (n - 2) ↦ a₀ ⟨j.1 + 2, by omega⟩).prod
  let B_tail : Dˣ := (List.ofFn fun j : Fin (n - 2) ↦ b₀ ⟨j.1 + 2, by omega⟩).prod
  let a : Fin n → Dˣ := fun i ↦ if i.1 = 0 then A_tail⁻¹ else if i.1 = 1 then 1 else a₀ i
  let b : Fin n → Dˣ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then B_tail⁻¹ else b₀ i
  have hprods := prod_ofFn_balanced_pairs hn a₀ b₀
  have hab : ∀ i : Fin n, ⁅a i, b i⁆ = ε i := by
    intro i
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      simp [a, b, hi, hε0]
    · by_cases hi1 : i.1 = 1
      · have hi : i = ⟨1, by omega⟩ := Fin.ext hi1
        simp [a, b, hi, hε1]
      · simp [a, b, hi0, hi1, hab₀ i]
  obtain ⟨v', u', a', hv', hu', hprod_a', hcomm⟩ :=
    exists_commutator_factors_of_lower_mul_diag_mul_upper hdim hn hv hu hab
  have ha'_mem : TauCeti.diagGL a' ∈ TauCeti.elementarySubgroup (Fin n) D := by
    rw [Matrix.GeneralLinearGroup.diagGL_fin_mem_elementarySubgroup_iff hn a', hprod_a', hprods.1]
    exact one_mem _
  have hb_mem : TauCeti.diagGL b ∈ TauCeti.elementarySubgroup (Fin n) D := by
    rw [Matrix.GeneralLinearGroup.diagGL_fin_mem_elementarySubgroup_iff hn b, hprods.2]
    exact one_mem _
  have hv'_mem : v' ∈ TauCeti.elementarySubgroup (Fin n) D :=
    lowerUnitriangularGroup_le_elementarySubgroup n D hv'
  have hu'_mem : u' ∈ TauCeti.elementarySubgroup (Fin n) D :=
    upperUnitriangularGroup_le_elementarySubgroup n D hu'
  refine ⟨v' * TauCeti.diagGL a' * v'⁻¹,
    mul_mem (mul_mem hv'_mem ha'_mem) (inv_mem hv'_mem),
    u' * TauCeti.diagGL b * v'⁻¹,
    mul_mem (mul_mem hu'_mem hb_mem) (inv_mem hv'_mem), hcomm⟩

/-- Subtype `Group.IsCommutatorProduct 1` form of
`exists_commutatorElement_mem_elementary_eq_of_lower_mul_diag_mul_upper` in `E(n, D)`. -/
theorem isCommutatorProduct_one_elementary_of_lower_mul_diag_mul_upper
    {K D : Type*} [Field K] [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n) {v u : GL (Fin n) D}
    (hv : v ∈ Matrix.lowerUnitriangularGroup (Fin n) D)
    (hu : u ∈ TauCeti.upperUnitriangularGroup (Fin n) D)
    {ε : Fin n → Dˣ} (hε : ∀ i : Fin n, Group.IsCommutatorProduct 1 (ε i))
    (hε0 : ε ⟨0, by omega⟩ = 1) (hε1 : ε ⟨1, by omega⟩ = 1) :
    ∃ hgE : v * TauCeti.diagGL ε * u ∈ TauCeti.elementarySubgroup (Fin n) D,
      Group.IsCommutatorProduct 1
        (⟨v * TauCeti.diagGL ε * u, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) := by
  obtain ⟨x, hxE, y, hyE, hxy⟩ :=
    exists_commutatorElement_mem_elementary_eq_of_lower_mul_diag_mul_upper
      hdim hn hv hu hε hε0 hε1
  have hgE : v * TauCeti.diagGL ε * u ∈ TauCeti.elementarySubgroup (Fin n) D := by
    rw [← hxy, commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hxE hyE) (inv_mem hxE)) (inv_mem hyE)
  refine ⟨hgE, Group.isCommutatorProduct_one_iff_mem_commutatorSet.mpr ?_⟩
  refine ⟨⟨x, hxE⟩, ⟨y, hyE⟩, Subtype.ext hxy⟩

end LemmaOneComm

/-! ### 2. Diagonal commutator-product lifting helpers -/

section DiagCommutatorLifting

private lemma diagGL_commutatorElement {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
    (a b : ι → Rˣ) :
    ⁅TauCeti.diagGL a, TauCeti.diagGL b⁆ = TauCeti.diagGL (fun i ↦ ⁅a i, b i⁆) := by
  rw [commutatorElement_def, ← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul]
  rfl

private lemma isCommutatorProduct_diagGL_of_forall {D : Type*} [DivisionRing D] {n : ℕ} :
    ∀ (k : ℕ) (ε : Fin n → Dˣ),
      (∀ i : Fin n, Group.IsCommutatorProduct k (ε i)) →
        Group.IsCommutatorProduct k (TauCeti.diagGL ε)
  | 0, ε, hε => by
    have h1 : ε = 1 := funext fun i ↦ Group.isCommutatorProduct_zero_iff.mp (hε i)
    rw [h1, map_one]
    exact Group.isCommutatorProduct_zero_iff.mpr rfl
  | k + 1, ε, hε => by
    have hsplit : ∀ i : Fin n,
        ∃ α β : Dˣ, Group.IsCommutatorProduct k α ∧ Group.IsCommutatorProduct 1 β ∧
          ε i = α * β := fun i ↦ exists_mul_isCommutatorProduct_of_add (hε i)
    let α : Fin n → Dˣ := fun i ↦ (hsplit i).choose
    let β : Fin n → Dˣ := fun i ↦ (hsplit i).choose_spec.choose
    have hα : ∀ i : Fin n, Group.IsCommutatorProduct k (α i) :=
      fun i ↦ (hsplit i).choose_spec.choose_spec.1
    have hβ : ∀ i : Fin n, ∃ a b : Dˣ, ⁅a, b⁆ = β i := fun i ↦
      Group.isCommutatorProduct_one_iff_mem_commutatorSet.mp
        (hsplit i).choose_spec.choose_spec.2.1
    let a : Fin n → Dˣ := fun i ↦ (hβ i).choose
    let b : Fin n → Dˣ := fun i ↦ (hβ i).choose_spec.choose
    have hε_eq : ε = α * β := funext fun i ↦ (hsplit i).choose_spec.choose_spec.2.2
    have hβ_eq : β = fun i ↦ ⁅a i, b i⁆ := funext fun i ↦ (hβ i).choose_spec.choose_spec.symm
    have hdiag_β : Group.IsCommutatorProduct 1 (TauCeti.diagGL β) := by
      rw [hβ_eq, ← diagGL_commutatorElement a b]
      exact Group.isCommutatorProduct_one_iff_mem_commutatorSet.mpr
        ⟨TauCeti.diagGL a, TauCeti.diagGL b, rfl⟩
    rw [hε_eq, map_mul]
    exact (isCommutatorProduct_diagGL_of_forall k α hα).mul hdiag_β

private lemma isCommutatorProduct_diagGL_elementary_of_forall {D : Type*} [DivisionRing D]
    {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (ε : Fin n → Dˣ),
      ε ⟨0, by omega⟩ = 1 → ε ⟨1, by omega⟩ = 1 →
      (∀ i : Fin n, Group.IsCommutatorProduct k (ε i)) →
        ∃ hE : TauCeti.diagGL ε ∈ TauCeti.elementarySubgroup (Fin n) D,
          Group.IsCommutatorProduct k
            (⟨TauCeti.diagGL ε, hE⟩ : TauCeti.elementarySubgroup (Fin n) D)
  | 0, ε, _, _, hε => by
    have h1 : ε = 1 := funext fun i ↦ Group.isCommutatorProduct_zero_iff.mp (hε i)
    have hE : TauCeti.diagGL ε ∈ TauCeti.elementarySubgroup (Fin n) D := by
      rw [h1, map_one]; exact one_mem _
    refine ⟨hE, Group.isCommutatorProduct_zero_iff.mpr (Subtype.ext ?_)⟩
    simp [h1]
  | k + 1, ε, hε0, hε1, hε => by
    have hsplit : ∀ i : Fin n,
        ∃ α β : Dˣ, Group.IsCommutatorProduct k α ∧ Group.IsCommutatorProduct 1 β ∧
          ε i = α * β := fun i ↦ exists_mul_isCommutatorProduct_of_add (hε i)
    let α : Fin n → Dˣ := fun i ↦ if i.1 < 2 then 1 else (hsplit i).choose
    let β : Fin n → Dˣ := fun i ↦ if i.1 < 2 then 1 else (hsplit i).choose_spec.choose
    have hα0 : α ⟨0, by omega⟩ = 1 := by simp [α]
    have hα1 : α ⟨1, by omega⟩ = 1 := by simp [α]
    have hα : ∀ i : Fin n, Group.IsCommutatorProduct k (α i) := by
      intro i
      by_cases hi : i.1 < 2
      · simp only [α, hi, ↓reduceIte]
        exact (Group.isCommutatorProduct_zero_iff.mpr rfl).mono (Nat.zero_le k)
      · simp only [α, hi, ↓reduceIte]
        exact (hsplit i).choose_spec.choose_spec.1
    obtain ⟨hαE, hα_prod⟩ :=
      isCommutatorProduct_diagGL_elementary_of_forall hn k α hα0 hα1 hα
    have hβ_pair : ∀ i : Fin n, ∃ a b : Dˣ, ⁅a, b⁆ = (hsplit i).choose_spec.choose :=
      fun i ↦ Group.isCommutatorProduct_one_iff_mem_commutatorSet.mp
        (hsplit i).choose_spec.choose_spec.2.1
    let a₀ : Fin n → Dˣ := fun i ↦ (hβ_pair i).choose
    let b₀ : Fin n → Dˣ := fun i ↦ (hβ_pair i).choose_spec.choose
    let A_tail : Dˣ := (List.ofFn fun j : Fin (n - 2) ↦ a₀ ⟨j.1 + 2, by omega⟩).prod
    let B_tail : Dˣ := (List.ofFn fun j : Fin (n - 2) ↦ b₀ ⟨j.1 + 2, by omega⟩).prod
    let ha : Fin n → Dˣ := fun i ↦ if i.1 = 0 then A_tail⁻¹ else if i.1 = 1 then 1 else a₀ i
    let hb : Fin n → Dˣ := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then B_tail⁻¹ else b₀ i
    have hprods := prod_ofFn_balanced_pairs hn a₀ b₀
    have haE : TauCeti.diagGL ha ∈ TauCeti.elementarySubgroup (Fin n) D := by
      rw [Matrix.GeneralLinearGroup.diagGL_fin_mem_elementarySubgroup_iff hn ha, hprods.1]
      exact one_mem _
    have hbE : TauCeti.diagGL hb ∈ TauCeti.elementarySubgroup (Fin n) D := by
      rw [Matrix.GeneralLinearGroup.diagGL_fin_mem_elementarySubgroup_iff hn hb, hprods.2]
      exact one_mem _
    have hβ_eq : β = fun i ↦ ⁅ha i, hb i⁆ := by
      funext i
      by_cases hi0 : i.1 = 0
      · simp [β, ha, hb, hi0]
      · by_cases hi1 : i.1 = 1
        · simp [β, ha, hb, hi1]
        · have hge : ¬ i.1 < 2 := by omega
          simp only [β, ha, hb, hi0, hi1, hge, ↓reduceIte]
          exact (hβ_pair i).choose_spec.choose_spec.symm
    have hβ_comm : TauCeti.diagGL β = ⁅TauCeti.diagGL ha, TauCeti.diagGL hb⁆ := by
      rw [hβ_eq, diagGL_commutatorElement]
    have hβE : TauCeti.diagGL β ∈ TauCeti.elementarySubgroup (Fin n) D := by
      rw [hβ_comm, commutatorElement_def]
      exact mul_mem (mul_mem (mul_mem haE hbE) (inv_mem haE)) (inv_mem hbE)
    have hβ_prod : Group.IsCommutatorProduct 1
        (⟨TauCeti.diagGL β, hβE⟩ : TauCeti.elementarySubgroup (Fin n) D) :=
      Group.isCommutatorProduct_one_iff_mem_commutatorSet.mpr
        ⟨⟨TauCeti.diagGL ha, haE⟩, ⟨TauCeti.diagGL hb, hbE⟩, Subtype.ext hβ_comm.symm⟩
    have hε_eq : ε = α * β := by
      funext i
      by_cases hi : i.1 < 2
      · have hi01 : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ := by
          rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
          · exact Or.inl (Fin.ext h0)
          · exact Or.inr (Fin.ext h1)
        rcases hi01 with hi_eq | hi_eq
        · rw [hi_eq]; simp [α, β, hε0]
        · rw [hi_eq]; simp [α, β, hε1]
      · simp only [Pi.mul_apply, α, β, hi, ↓reduceIte]
        exact (hsplit i).choose_spec.choose_spec.2.2
    have hεE : TauCeti.diagGL ε ∈ TauCeti.elementarySubgroup (Fin n) D := by
      rw [hε_eq, map_mul]
      exact mul_mem hαE hβE
    refine ⟨hεE, ?_⟩
    have hsub_eq : (⟨TauCeti.diagGL ε, hεE⟩ : TauCeti.elementarySubgroup (Fin n) D) =
        ⟨TauCeti.diagGL α, hαE⟩ * ⟨TauCeti.diagGL β, hβE⟩ := by
      apply Subtype.ext
      change TauCeti.diagGL ε = TauCeti.diagGL α * TauCeti.diagGL β
      rw [hε_eq, map_mul]
    rw [hsub_eq]
    exact hα_prod.mul hβ_prod

end DiagCommutatorLifting

/-! ### 3. Theorem 2 and unified `ℕ∞` ceiling bounds -/

section TheoremUpper

/-- Extended-natural ceiling division `⌈c / m⌉` (`enatCeilDiv ⊤ m = ⊤` and
`enatCeilDiv (c₀ : ℕ∞) m = (Nat.ceil ((c₀ : ℝ) / (m : ℝ)) : ℕ∞)`). -/
noncomputable def enatCeilDiv (c : ℕ∞) (m : ℕ) : ℕ∞ :=
  WithTop.recTopCoe ⊤ (fun c₀ : ℕ ↦ (Nat.ceil ((c₀ : ℝ) / (m : ℝ)) : ℕ∞)) c

/-- Definitional unfolding of `enatCeilDiv`. -/
theorem enatCeilDiv_def (c : ℕ∞) (m : ℕ) :
    enatCeilDiv c m =
      WithTop.recTopCoe ⊤ (fun c₀ : ℕ ↦ (Nat.ceil ((c₀ : ℝ) / (m : ℝ)) : ℕ∞)) c := by
  rfl

@[simp]
theorem enatCeilDiv_top (m : ℕ) : enatCeilDiv ⊤ m = ⊤ := by
  rfl

@[simp]
theorem enatCeilDiv_coe (c₀ m : ℕ) :
    enatCeilDiv (c₀ : ℕ∞) m = (Nat.ceil ((c₀ : ℝ) / (m : ℝ)) : ℕ∞) := by
  rfl

private lemma one_le_ceil_and_le_mul {c₀ m : ℕ} (hc : 1 ≤ c₀) (hm : 1 ≤ m) :
    1 ≤ Nat.ceil ((c₀ : ℝ) / (m : ℝ)) ∧ c₀ ≤ m * Nat.ceil ((c₀ : ℝ) / (m : ℝ)) := by
  have hcR : (0 : ℝ) < (c₀ : ℝ) := by exact_mod_cast hc
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < (c₀ : ℝ) / (m : ℝ) := div_pos hcR hmR
  have hd_pos : 1 ≤ Nat.ceil ((c₀ : ℝ) / (m : ℝ)) := Nat.ceil_pos.mpr hpos
  have hleR : (c₀ : ℝ) ≤ (Nat.ceil ((c₀ : ℝ) / (m : ℝ)) : ℝ) * (m : ℝ) :=
    (div_le_iff₀ hmR).mp (Nat.le_ceil _)
  have hleN : c₀ ≤ m * Nat.ceil ((c₀ : ℝ) / (m : ℝ)) := by
    have hleR' : (c₀ : ℝ) ≤ ((m * Nat.ceil ((c₀ : ℝ) / (m : ℝ)) : ℕ) : ℝ) := by
      simpa [Nat.cast_mul, mul_comm] using hleR
    exact_mod_cast hleR'
  exact ⟨hd_pos, hleN⟩

private lemma one_le_divUnitsCommutatorWidth {K D : Type*} [Field K] [DivisionRing D]
    [Algebra K D] [Algebra.IsCentral K D] (hdim : 1 < Module.finrank K D) :
    1 ≤ divUnitsCommutatorWidth D := by
  rw [divUnitsCommutatorWidth_def]
  exact one_le_commutatorWidth_units_of_one_lt_finrank hdim

private lemma sum_if_lt_two {n : ℕ} (hn : 2 ≤ n) (a : ℕ) :
    (∑ i : Fin n, if i.1 < 2 then 0 else a) = (n - 2) * a := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [Finset.sum_const, smul_eq_mul]

/-- **Theorem 2, `GL(n, D)` bound (finite `c₀`)**: if `1 < dim_K D < ∞`,
`2 ≤ n`, and `divUnitsCommutatorWidth D ≤ c₀`, then `nonCentralElemGLWidth n D ≤ ⌈c₀ / n⌉`. -/
theorem theorem_upper_gl {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n c₀ : ℕ} (hn : 2 ≤ n) (hc : divUnitsCommutatorWidth D ≤ (c₀ : ℕ∞)) :
    nonCentralElemGLWidth n D ≤ ((Nat.ceil ((c₀ : ℝ) / (n : ℝ)) : ℕ) : ℕ∞) := by
  have hc1 : 1 ≤ c₀ := Nat.cast_le.mp (le_trans (one_le_divUnitsCommutatorWidth hdim) hc)
  let d₀ : ℕ := Nat.ceil ((c₀ : ℝ) / (n : ℝ))
  have hceil := one_le_ceil_and_le_mul hc1 (by omega : 1 ≤ n)
  have hd₀_pos : 1 ≤ d₀ := hceil.1
  have hc_le : c₀ ≤ n * d₀ := hceil.2
  rw [nonCentralElemGLWidth_le_iff]
  intro g hgE hnc
  let d : Fin n → ℕ := fun _ ↦ d₀
  have hsum : ∑ i : Fin n, d i = n * d₀ := by simp [d]
  have hd_width : divUnitsCommutatorWidth D ≤ ((∑ i : Fin n, d i : ℕ) : ℕ∞) :=
    le_trans hc (Nat.cast_le.mpr (by rw [hsum]; exact hc_le))
  obtain ⟨γ, _, v, hv, u, hu, ε, hconj, hε⟩ :=
    exists_conj_elementary_eq_lower_mul_diag_mul_upper_of_sum_eq_width hn hgE hnc d hd_width
  have hsplit : ∀ i : Fin n, ∃ a b : Dˣ,
      Group.IsCommutatorProduct (d₀ - 1) a ∧ Group.IsCommutatorProduct 1 b ∧ ε i = a * b := by
    intro i
    have hi := hε i
    rw [show d i = (d₀ - 1) + 1 by dsimp only [d]; omega] at hi
    exact exists_mul_isCommutatorProduct_of_add hi
  let ε' : Fin n → Dˣ := fun i ↦ (hsplit i).choose
  let ε'' : Fin n → Dˣ := fun i ↦ (hsplit i).choose_spec.choose
  have hε' : ∀ i : Fin n, Group.IsCommutatorProduct (d₀ - 1) (ε' i) :=
    fun i ↦ (hsplit i).choose_spec.choose_spec.1
  have hε'' : ∀ i : Fin n, Group.IsCommutatorProduct 1 (ε'' i) :=
    fun i ↦ (hsplit i).choose_spec.choose_spec.2.1
  have hε_mul : ε = ε' * ε'' := funext fun i ↦ (hsplit i).choose_spec.choose_spec.2.2
  let h' : GL (Fin n) D := TauCeti.diagGL ε'
  let h'' : GL (Fin n) D := TauCeti.diagGL ε''
  let v_tilde : GL (Fin n) D := h'⁻¹ * v * h'
  have hv_tilde : v_tilde ∈ Matrix.lowerUnitriangularGroup (Fin n) D := by
    have heq : v_tilde = TauCeti.diagGL ε'⁻¹ * v * (TauCeti.diagGL ε'⁻¹)⁻¹ := by
      dsimp only [v_tilde, h']; rw [map_inv, inv_inv]
    rw [heq]
    exact diagGL_conj_mem_lowerUnitriangularGroup ε'⁻¹ hv
  have hprod_eq : v * TauCeti.diagGL ε * u = h' * (v_tilde * h'' * u) := by
    have hdiag_mul : TauCeti.diagGL ε = h' * h'' := by rw [hε_mul, map_mul]
    rw [hdiag_mul]
    dsimp only [v_tilde]
    group
  have htail : Group.IsCommutatorProduct 1 (v_tilde * h'' * u) :=
    isCommutatorProduct_one_gl_of_lower_mul_diag_mul_upper hdim hn hv_tilde hu hε''
  have hhead : Group.IsCommutatorProduct (d₀ - 1) h' :=
    isCommutatorProduct_diagGL_of_forall (d₀ - 1) ε' hε'
  have hconj_prod : Group.IsCommutatorProduct d₀ (γ⁻¹ * (g : GL (Fin n) D) * γ) := by
    rw [hconj, hprod_eq, show d₀ = (d₀ - 1) + 1 by omega]
    exact hhead.mul htail
  have hg_prod : Group.IsCommutatorProduct d₀ (g : GL (Fin n) D) :=
    (isCommutatorProduct_conj_inv_iff γ).mp hconj_prod
  exact Nat.cast_le.mpr (Group.commutatorLength_le_of_isCommutatorProduct hg_prod)

/-- **Theorem 2, `E(n, D)` bound (finite `c₀`)**: if `1 < dim_K D < ∞`,
`3 ≤ n`, and `divUnitsCommutatorWidth D ≤ c₀`, then
`nonCentralElemWidth n D ≤ ⌈c₀ / (n - 2)⌉`. -/
theorem theorem_upper_elementary {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n c₀ : ℕ} (hn : 3 ≤ n) (hc : divUnitsCommutatorWidth D ≤ (c₀ : ℕ∞)) :
    nonCentralElemWidth n D ≤ ((Nat.ceil ((c₀ : ℝ) / ((n - 2 : ℕ) : ℝ)) : ℕ) : ℕ∞) := by
  have hc1 : 1 ≤ c₀ := Nat.cast_le.mp (le_trans (one_le_divUnitsCommutatorWidth hdim) hc)
  let d₀ : ℕ := Nat.ceil ((c₀ : ℝ) / ((n - 2 : ℕ) : ℝ))
  have hceil := one_le_ceil_and_le_mul hc1 (by omega : 1 ≤ n - 2)
  have hd₀_pos : 1 ≤ d₀ := hceil.1
  have hc_le : c₀ ≤ (n - 2) * d₀ := hceil.2
  rw [nonCentralElemWidth_le_iff]
  intro g hnc
  let gGL : GL (Fin n) D := ((g : TauCeti.elementarySubgroup (Fin n) D) : GL (Fin n) D)
  have hgE : gGL ∈ TauCeti.elementarySubgroup (Fin n) D := g.1.2
  have hnc' : (⟨gGL, hgE⟩ : TauCeti.elementarySubgroup (Fin n) D) ∉
      Subgroup.center (TauCeti.elementarySubgroup (Fin n) D) := by simpa [gGL] using hnc
  let d : Fin n → ℕ := fun i ↦ if i.1 < 2 then 0 else d₀
  have hsum : ∑ i : Fin n, d i = (n - 2) * d₀ := sum_if_lt_two (by omega) d₀
  have hd_width : divUnitsCommutatorWidth D ≤ ((∑ i : Fin n, d i : ℕ) : ℕ∞) :=
    le_trans hc (Nat.cast_le.mpr (by rw [hsum]; exact hc_le))
  obtain ⟨γ, hγ, v, hv, u, hu, ε, hconj, hε⟩ :=
    exists_conj_elementary_eq_lower_mul_diag_mul_upper_of_sum_eq_width
      (by omega : 2 ≤ n) hgE hnc' d hd_width
  have hsplit : ∀ i : Fin n, ∃ a b : Dˣ,
      Group.IsCommutatorProduct (d₀ - 1) a ∧ Group.IsCommutatorProduct 1 b ∧ ε i = a * b := by
    intro i
    by_cases hi : i.1 < 2
    · have hεi1 : ε i = 1 := by
        have h0 := hε i
        simp only [d, hi, ↓reduceIte] at h0
        exact Group.isCommutatorProduct_zero_iff.mp h0
      exact ⟨1, 1, (Group.isCommutatorProduct_zero_iff.mpr rfl).mono (Nat.zero_le _),
        (Group.isCommutatorProduct_zero_iff.mpr rfl).mono (Nat.zero_le _), by simp [hεi1]⟩
    · have hi' := hε i
      simp only [d, hi, ↓reduceIte] at hi'
      rw [show d₀ = (d₀ - 1) + 1 by omega] at hi'
      exact exists_mul_isCommutatorProduct_of_add hi'
  let ε' : Fin n → Dˣ := fun i ↦ if i.1 < 2 then 1 else (hsplit i).choose
  let ε'' : Fin n → Dˣ := fun i ↦ if i.1 < 2 then 1 else (hsplit i).choose_spec.choose
  have hε'0 : ε' ⟨0, by omega⟩ = 1 := by simp [ε']
  have hε'1 : ε' ⟨1, by omega⟩ = 1 := by simp [ε']
  have hε''0 : ε'' ⟨0, by omega⟩ = 1 := by simp [ε'']
  have hε''1 : ε'' ⟨1, by omega⟩ = 1 := by simp [ε'']
  have hε' : ∀ i : Fin n, Group.IsCommutatorProduct (d₀ - 1) (ε' i) := by
    intro i
    by_cases hi : i.1 < 2
    · simp only [ε', hi, ↓reduceIte]
      exact (Group.isCommutatorProduct_zero_iff.mpr rfl).mono (Nat.zero_le _)
    · simp only [ε', hi, ↓reduceIte]
      exact (hsplit i).choose_spec.choose_spec.1
  have hε'' : ∀ i : Fin n, Group.IsCommutatorProduct 1 (ε'' i) := by
    intro i
    by_cases hi : i.1 < 2
    · simp only [ε'', hi, ↓reduceIte]
      exact (Group.isCommutatorProduct_zero_iff.mpr rfl).mono (Nat.zero_le _)
    · simp only [ε'', hi, ↓reduceIte]
      exact (hsplit i).choose_spec.choose_spec.2.1
  have hε_mul : ε = ε' * ε'' := by
    funext i
    by_cases hi : i.1 < 2
    · have h0 := hε i
      simp only [d, hi, ↓reduceIte] at h0
      simp only [Pi.mul_apply, ε', ε'', hi, ↓reduceIte, mul_one,
        Group.isCommutatorProduct_zero_iff.mp h0]
    · simp only [Pi.mul_apply, ε', ε'', hi, ↓reduceIte]
      exact (hsplit i).choose_spec.choose_spec.2.2
  let h' : GL (Fin n) D := TauCeti.diagGL ε'
  let h'' : GL (Fin n) D := TauCeti.diagGL ε''
  let v_tilde : GL (Fin n) D := h'⁻¹ * v * h'
  have hv_tilde : v_tilde ∈ Matrix.lowerUnitriangularGroup (Fin n) D := by
    have heq : v_tilde = TauCeti.diagGL ε'⁻¹ * v * (TauCeti.diagGL ε'⁻¹)⁻¹ := by
      dsimp only [v_tilde, h']; rw [map_inv, inv_inv]
    rw [heq]
    exact diagGL_conj_mem_lowerUnitriangularGroup ε'⁻¹ hv
  obtain ⟨hh'E, hhead⟩ :=
    isCommutatorProduct_diagGL_elementary_of_forall (by omega : 2 ≤ n) (d₀ - 1) ε' hε'0 hε'1 hε'
  obtain ⟨hmE, htail⟩ :=
    isCommutatorProduct_one_elementary_of_lower_mul_diag_mul_upper
      hdim (by omega : 2 ≤ n) hv_tilde hu hε'' hε''0 hε''1
  have hconj_sub : (⟨γ, hγ⟩ : TauCeti.elementarySubgroup (Fin n) D)⁻¹ * g.1 * ⟨γ, hγ⟩ =
      ⟨h', hh'E⟩ * ⟨v_tilde * h'' * u, hmE⟩ := by
    apply Subtype.ext
    change γ⁻¹ * gGL * γ = h' * (v_tilde * h'' * u)
    have hdiag_mul : TauCeti.diagGL ε = h' * h'' := by rw [hε_mul, map_mul]
    rw [hconj, hdiag_mul]
    dsimp only [v_tilde]
    group
  have hconj_prod : Group.IsCommutatorProduct d₀
      ((⟨γ, hγ⟩ : TauCeti.elementarySubgroup (Fin n) D)⁻¹ * g.1 * ⟨γ, hγ⟩) := by
    rw [hconj_sub, show d₀ = (d₀ - 1) + 1 by omega]
    exact hhead.mul htail
  have hg_prod : Group.IsCommutatorProduct d₀ g.1 :=
    (isCommutatorProduct_conj_inv_iff (⟨γ, hγ⟩ : TauCeti.elementarySubgroup (Fin n) D)).mp
      hconj_prod
  exact Nat.cast_le.mpr (Group.commutatorLength_le_of_isCommutatorProduct hg_prod)

/-- **Theorem 2, unified `GL(n, D)` bound**: for every finite-dimensional
central division `K`-algebra `D` with `1 < dim_K D` and every `2 ≤ n`,
`nonCentralElemGLWidth n D ≤ enatCeilDiv (divUnitsCommutatorWidth D) n` (holding unconditionally,
including when `divUnitsCommutatorWidth D = ⊤`). -/
theorem theorem_upper_gl_enat {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n) :
    nonCentralElemGLWidth n D ≤ enatCeilDiv (divUnitsCommutatorWidth D) n := by
  cases hc : divUnitsCommutatorWidth D with
  | top => simp
  | coe c₀ =>
    rw [enatCeilDiv_coe]
    exact theorem_upper_gl hdim hn (le_of_eq hc)

/-- **Theorem 2, unified `E(n, D)` bound**: for every finite-dimensional
central division `K`-algebra `D` with `1 < dim_K D` and every `3 ≤ n`,
`nonCentralElemWidth n D ≤ enatCeilDiv (divUnitsCommutatorWidth D) (n - 2)` (holding
unconditionally, including when `divUnitsCommutatorWidth D = ⊤`). -/
theorem theorem_upper_elementary_enat {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 3 ≤ n) :
    nonCentralElemWidth n D ≤ enatCeilDiv (divUnitsCommutatorWidth D) (n - 2) := by
  cases hc : divUnitsCommutatorWidth D with
  | top => simp
  | coe c₀ =>
    rw [enatCeilDiv_coe]
    exact theorem_upper_elementary hdim hn (le_of_eq hc)

/-- **Theorem 2**: unified statement combining both upper bounds over `GL(n, D)`
(`2 ≤ n`) and `E(n, D)` (`3 ≤ n`) in `ℕ∞` via `enatCeilDiv`. -/
theorem theorem_upper {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]
    [Algebra.IsCentral K D] [FiniteDimensional K D] (hdim : 1 < Module.finrank K D)
    {n : ℕ} (hn : 2 ≤ n) :
    nonCentralElemGLWidth n D ≤ enatCeilDiv (divUnitsCommutatorWidth D) n ∧
      (3 ≤ n → nonCentralElemWidth n D ≤ enatCeilDiv (divUnitsCommutatorWidth D) (n - 2)) :=
  ⟨theorem_upper_gl_enat hdim hn, fun hn3 ↦ theorem_upper_elementary_enat hdim hn3⟩

end TheoremUpper

/-! ### 4. Non-vacuity witness on Hamilton quaternions `ℍ[ℝ]` -/

section Witness

/-- Over the real Hamilton quaternions `ℍ[ℝ]` (where `c = 1`), `nonCentralElemGLWidth 2 ℍ[ℝ] ≤ 1`.
-/
theorem nonCentralElemGLWidth_finTwo_quatReal_le_one : nonCentralElemGLWidth 2 ℍ[ℝ] ≤ 1 := by
  have h1 := (theorem_upper one_lt_finrank_real_quaternion (by decide : 2 ≤ 2)).1
  have hw : divUnitsCommutatorWidth ℍ[ℝ] = ((1 : ℕ) : ℕ∞) := by
    rw [divUnitsCommutatorWidth_def, commutatorWidth_quaternion_real_units]; rfl
  have hceil : Nat.ceil (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = 1 :=
    (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by norm_num, by norm_num⟩
  rw [hw, enatCeilDiv_coe, hceil] at h1
  exact h1

/-- Over the real Hamilton quaternions `ℍ[ℝ]` (where `c = 1`), `nonCentralElemWidth 3 ℍ[ℝ] ≤ 1`.
-/
theorem nonCentralElemWidth_finThree_quatReal_le_one : nonCentralElemWidth 3 ℍ[ℝ] ≤ 1 := by
  have h2 := (theorem_upper one_lt_finrank_real_quaternion (by decide : 2 ≤ 3)).2 (by decide)
  have hw : divUnitsCommutatorWidth ℍ[ℝ] = ((1 : ℕ) : ℕ∞) := by
    rw [divUnitsCommutatorWidth_def, commutatorWidth_quaternion_real_units]; rfl
  have hceil : Nat.ceil (((1 : ℕ) : ℝ) / ((3 - 2 : ℕ) : ℝ)) = 1 :=
    (Nat.ceil_eq_iff one_ne_zero).mpr ⟨by norm_num, by norm_num⟩
  rw [hw, enatCeilDiv_coe, hceil] at h2
  exact h2

/-- Combined non-vacuity check on `ℍ[ℝ]`: both `C ≤ 1` (`n = 2`) and `C' ≤ 1` (`n = 3`) hold. -/
theorem upperBound_witness_quatReal :
    nonCentralElemGLWidth 2 ℍ[ℝ] ≤ 1 ∧ nonCentralElemWidth 3 ℍ[ℝ] ≤ 1 :=
  ⟨nonCentralElemGLWidth_finTwo_quatReal_le_one, nonCentralElemWidth_finThree_quatReal_le_one⟩

end Witness

end Papers.arxiv_2008_11773
