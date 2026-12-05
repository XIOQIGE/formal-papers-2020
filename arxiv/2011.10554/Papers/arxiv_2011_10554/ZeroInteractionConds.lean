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

public import Papers.arxiv_2011_10554.PercolationOperators
import all Papers.arxiv_2011_10554.PercolationOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Zero-Interaction-Energy Conditions and Cluster Spin-Exchange Symmetry

Formalizes the many-body dual-operator basis expansion, zero-interaction-energy constraints,
and connected-cluster spin-permutation invariance on the periodic `L₁ × L₂` honeycomb-triangular
lattice (Section III.B, `Eqs. (15)–(19)`, of `arXiv:2011.10554v4`):

* Deterministic order `fCellLE` on `FCell L₁ L₂`, ordered creation products
  `prodLocalizedCreate` / `prodLocalizedState` and single-occupancy products
  `prodSpinCreate` / `prodSpinState`, dual annihilation action, canonical coefficient extractors
  `dualCoeff` and `spinConfigCoeff`, and linear independence.
* Exact equality `flatBandFockSpan t_f t_fp n = localizedBasisSpan t_f t_fp n` and basis
  expansion via `dualCoeff`.
* Intra-orbital `f`-site Hubbard condition eliminating double occupancy, reduction to
  `singleOccupancySpan` with exact `spinConfigCoeff` reconstruction, and vanishing above half
  filling of the flat band.
* Intra-orbital `p_x`/`p_y` Hubbard and Hund singlet conditions at shared honeycomb vertices
  (`hexVertex R₀ 0` and `hexVertex R₀ 3`), pairwise spin-exchange symmetry along `overlapGraph`,
  edge-swap invariance, and connected-component permutation invariance of `spinConfigCoeff`.

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section III.B (`Eqs. (15)–(19)`, lines 382–444), formalized
  under standard Lean axioms.
-/

namespace Papers.arxiv_2011_10554

open Complex
open scoped ComplexConjugate

public section

section ZeroInteraction

variable {L₁ L₂ : ℕ} [NeZero L₁] [NeZero L₂]

/-! ### Ordering on `FCell`, CAR Identities, and Vacuum Annihilation -/

/-- Canonical linear order relation on `FCell L₁ L₂` induced by `OrbitalSite.fSite`. -/
def fCellLE (R₁ R₂ : FCell L₁ L₂) : Prop := OrbitalSite.fSite R₁ ≤ OrbitalSite.fSite R₂

/-- Definitional characterization of `fCellLE`. -/
lemma fCellLE_def (R₁ R₂ : FCell L₁ L₂) :
    fCellLE R₁ R₂ ↔ OrbitalSite.fSite R₁ ≤ OrbitalSite.fSite R₂ := Iff.rfl

instance instDecidableRelFCellLE : DecidableRel (@fCellLE L₁ L₂ _ _) :=
  fun R₁ R₂ ↦ inferInstanceAs (Decidable (OrbitalSite.fSite R₁ ≤ OrbitalSite.fSite R₂))

instance instIsTransFCellLE : IsTrans (FCell L₁ L₂) (@fCellLE L₁ L₂ _ _) := ⟨fun _ _ _ ↦ le_trans⟩

instance instAntisymmFCellLE : Std.Antisymm (@fCellLE L₁ L₂ _ _) :=
  ⟨fun _ _ h₁ h₂ ↦ OrbitalSite.fSite.inj (le_antisymm h₁ h₂)⟩

instance instTotalFCellLE : Std.Total (@fCellLE L₁ L₂ _ _) :=
  ⟨fun R₁ R₂ ↦ le_total (OrbitalSite.fSite R₁) (OrbitalSite.fSite R₂)⟩

/-- Localized flat-band creation operators anticommute: `{a†_{R,σ}, a†_{R',σ'}} = 0`. -/
theorem localizedCreate_mul_localizedCreate_add_swap (t_f t_fp : ℝ)
    (R R' : FCell L₁ L₂) (σ σ' : Spin) :
    localizedCreate t_f t_fp R σ * localizedCreate t_f t_fp R' σ' +
      localizedCreate t_f t_fp R' σ' * localizedCreate t_f t_fp R σ = 0 := by
  simp only [localizedCreate_def, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    Finset.smul_sum]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun m' _ ↦ ?_
  have hcar := createOp_mul_createOp_add_swap m' m σ σ'
  calc
    (localizedWavefn t_f t_fp R' m : ℂ) • ((localizedWavefn t_f t_fp R m' : ℂ) •
        (createOp m' σ * createOp m σ')) +
      (localizedWavefn t_f t_fp R m' : ℂ) • ((localizedWavefn t_f t_fp R' m : ℂ) •
        (createOp m σ' * createOp m' σ))
        = ((localizedWavefn t_f t_fp R' m * localizedWavefn t_f t_fp R m' : ℝ) : ℂ) •
            (createOp m' σ * createOp m σ' + createOp m σ' * createOp m' σ) := by
          push_cast; simp only [mul_smul]; module
    _ = 0 := by rw [hcar, smul_zero]

private lemma eq_zero_of_add_self {α : Type*} [AddCommGroup α] [Module ℂ α] {a : α}
    (h : a + a = 0) : a = 0 := by
  have h2 : (2 : ℂ) • a = 0 := by rw [two_smul, h]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Square of a localized creation operator vanishes: `a†_{R,σ} a†_{R,σ} = 0`. -/
theorem localizedCreate_mul_self (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    localizedCreate t_f t_fp R σ * localizedCreate t_f t_fp R σ = 0 :=
  eq_zero_of_add_self
    (localizedCreate_mul_localizedCreate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp R R σ σ)

/-- Square of a dual annihilation operator vanishes: `b_{R,σ} b_{R,σ} = 0`. -/
theorem dualAnnihilate_mul_self (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    dualAnnihilate t_f t_fp R σ * dualAnnihilate t_f t_fp R σ = 0 :=
  eq_zero_of_add_self
    (dualAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp R R σ σ)

private lemma annihilateOp_mul_dualAnnihilate_add_swap (t_f t_fp : ℝ)
    (m : OrbitalSite L₁ L₂) (R : FCell L₁ L₂) (σ σ' : Spin) :
    annihilateOp m σ * dualAnnihilate t_f t_fp R σ' +
      dualAnnihilate t_f t_fp R σ' * annihilateOp m σ = 0 := by
  rw [annihilateOp_eq_sum_dualAnnihilate_add_orthAnnihilate t_f t_fp m σ]
  simp only [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  rw [add_add_add_comm, ← Finset.sum_add_distrib]
  have h1 : (∑ R' : FCell L₁ L₂, ((localizedWavefn t_f t_fp R' m : ℂ) •
        (dualAnnihilate t_f t_fp R' σ * dualAnnihilate t_f t_fp R σ') +
      (localizedWavefn t_f t_fp R' m : ℂ) •
        (dualAnnihilate t_f t_fp R σ' * dualAnnihilate t_f t_fp R' σ))) = 0 :=
    Finset.sum_eq_zero fun R' _ ↦ by
      rw [← smul_add, dualAnnihilate_mul_dualAnnihilate_add_swap, smul_zero]
  rw [h1, zero_add, orthAnnihilate_mul_dualAnnihilate_add_swap]

private lemma annihilateOp_vac (m : OrbitalSite L₁ L₂) (σ : Spin) :
    annihilateOp m σ (vacuumState : FockSpace (OrbitalSite L₁ L₂)) = 0 := by
  convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) m σ using 2
  ext s; simp [vacuumState_apply]

/-- Dual annihilation operators annihilate the vacuum: `b_{R,σ} |0⟩ = 0`. -/
@[simp]
theorem dualAnnihilate_vacuumState (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin) :
    dualAnnihilate t_f t_fp R σ vacuumState = 0 := by
  have hann : ∀ m σ', annihilateOp m σ' (dualAnnihilate t_f t_fp R σ vacuumState) = 0 :=
    fun m σ' ↦ by
      have h := LinearMap.congr_fun
        (annihilateOp_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp m R σ' σ)
        vacuumState
      simpa [mul_apply_eq_comp, annihilateOp_vac] using h
  have hv : dualAnnihilate t_f t_fp R σ vacuumState =
      (dualAnnihilate t_f t_fp R σ vacuumState ∅) • vacuumState := by
    ext s
    by_cases hs : s = ∅
    · subst hs; simp [vacuumState_apply]
    · simp only [Pi.smul_apply, vacuumState_apply, hs, ↓reduceIte, smul_zero]
      obtain ⟨⟨m, σ'⟩, hmem⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hnum : numOp m σ' (dualAnnihilate t_f t_fp R σ vacuumState) s =
          dualAnnihilate t_f t_fp R σ vacuumState s := by simp [numOp_apply, hmem]
      have hzero : numOp m σ' (dualAnnihilate t_f t_fp R σ vacuumState) = 0 := by
        rw [numOp_def, mul_apply_eq_comp, hann m σ', map_zero]
      rw [← hnum, hzero, Pi.zero_apply]
  have hsq : dualAnnihilate t_f t_fp R σ (dualAnnihilate t_f t_fp R σ vacuumState) = 0 :=
    LinearMap.congr_fun (dualAnnihilate_mul_self (L₁ := L₁) (L₂ := L₂) t_f t_fp R σ) vacuumState
  conv_lhs at hsq => arg 2; rw [hv]
  rw [map_smul] at hsq
  conv_lhs at hsq => arg 2; rw [hv]
  have hev := congrFun hsq ∅
  simp only [Pi.smul_apply, vacuumState_apply, ↓reduceIte, smul_eq_mul, mul_one,
    Pi.zero_apply, mul_self_eq_zero] at hev
  rw [hv, hev, zero_smul]

/-- Orthogonal-complement annihilation operators annihilate the vacuum: `d_σ(m) |0⟩ = 0`. -/
@[simp]
theorem orthAnnihilate_vacuumState (t_f t_fp : ℝ) (m : OrbitalSite L₁ L₂) (σ : Spin) :
    orthAnnihilate t_f t_fp m σ vacuumState = 0 := by
  have h := LinearMap.congr_fun
    (annihilateOp_eq_sum_dualAnnihilate_add_orthAnnihilate (L₁ := L₁) (L₂ := L₂) t_f t_fp m σ)
    vacuumState
  rw [annihilateOp_vac] at h
  simpa using h.symm

/-! ### Ordered Multi-Particle Products and Dual Coefficient Extraction -/

private noncomputable def listLocalizedCreate (t_f t_fp : ℝ)
    (l : List (FCell L₁ L₂ × Spin)) : FockOp (OrbitalSite L₁ L₂) :=
  l.foldr (fun x acc ↦ localizedCreate t_f t_fp x.1 x.2 * acc) 1

private lemma listLocalizedCreate_nil (t_f t_fp : ℝ) :
    listLocalizedCreate (L₁ := L₁) (L₂ := L₂) t_f t_fp [] = 1 := rfl

private lemma listLocalizedCreate_cons (t_f t_fp : ℝ) (x : FCell L₁ L₂ × Spin)
    (l : List (FCell L₁ L₂ × Spin)) :
    listLocalizedCreate t_f t_fp (x :: l) =
      localizedCreate t_f t_fp x.1 x.2 * listLocalizedCreate t_f t_fp l := rfl

private lemma listLocalizedCreate_append (t_f t_fp : ℝ) (l₁ l₂ : List (FCell L₁ L₂ × Spin)) :
    listLocalizedCreate t_f t_fp (l₁ ++ l₂) =
      listLocalizedCreate t_f t_fp l₁ * listLocalizedCreate t_f t_fp l₂ := by
  induction l₁ with
  | nil => simp [listLocalizedCreate_nil]
  | cons x xs ih => simp [listLocalizedCreate_cons, ih, mul_assoc]

private noncomputable def listDualAnnihilate (t_f t_fp : ℝ)
    (l : List (FCell L₁ L₂ × Spin)) : FockOp (OrbitalSite L₁ L₂) :=
  l.foldl (fun acc x ↦ dualAnnihilate t_f t_fp x.1 x.2 * acc) 1

private lemma listDualAnnihilate_foldl (t_f t_fp : ℝ)
    (l : List (FCell L₁ L₂ × Spin)) (A : FockOp (OrbitalSite L₁ L₂)) :
    l.foldl (fun acc x ↦ dualAnnihilate t_f t_fp x.1 x.2 * acc) A =
      listDualAnnihilate t_f t_fp l * A := by
  induction l generalizing A with
  | nil => simp [listDualAnnihilate]
  | cons x xs ih =>
    simp only [listDualAnnihilate, List.foldl_cons]
    rw [ih (dualAnnihilate t_f t_fp x.1 x.2 * A), ih (dualAnnihilate t_f t_fp x.1 x.2 * 1),
      mul_one, mul_assoc]

private lemma listDualAnnihilate_cons (t_f t_fp : ℝ)
    (x : FCell L₁ L₂ × Spin) (l : List (FCell L₁ L₂ × Spin)) :
    listDualAnnihilate t_f t_fp (x :: l) =
      listDualAnnihilate t_f t_fp l * dualAnnihilate t_f t_fp x.1 x.2 := by
  simp only [listDualAnnihilate, List.foldl_cons, mul_one]
  exact listDualAnnihilate_foldl t_f t_fp l (dualAnnihilate t_f t_fp x.1 x.2)

private lemma listDualAnnihilate_perm (t_f t_fp : ℝ)
    {l₁ l₂ : List (FCell L₁ L₂ × Spin)} (hp : l₁.Perm l₂) :
    ∃ sgn : ℤˣ, listDualAnnihilate t_f t_fp l₁ = (sgn : ℂ) • listDualAnnihilate t_f t_fp l₂ := by
  induction hp with
  | nil => exact ⟨1, by simp⟩
  | cons x _ ih =>
    obtain ⟨sgn, hs⟩ := ih
    exact ⟨sgn, by simp only [listDualAnnihilate_cons, hs, smul_mul_assoc]⟩
  | swap x y l =>
    refine ⟨-1, ?_⟩
    simp only [listDualAnnihilate_cons, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul, mul_assoc]
    rw [eq_neg_of_add_eq_zero_left
      (dualAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp x.1 y.1 x.2 y.2),
      mul_neg]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁⟩ := ih₁; obtain ⟨s₂, hs₂⟩ := ih₂
    exact ⟨s₁ * s₂, by rw [hs₁, hs₂, smul_smul]; push_cast; rfl⟩

private lemma listLocalizedCreate_perm (t_f t_fp : ℝ)
    {l₁ l₂ : List (FCell L₁ L₂ × Spin)} (hp : l₁.Perm l₂) :
    ∃ sgn : ℤˣ, listLocalizedCreate t_f t_fp l₁ =
      (sgn : ℂ) • listLocalizedCreate t_f t_fp l₂ := by
  induction hp with
  | nil => exact ⟨1, by simp⟩
  | cons x _ ih =>
    obtain ⟨sgn, hs⟩ := ih
    exact ⟨sgn, by simp only [listLocalizedCreate_cons, hs, mul_smul_comm]⟩
  | swap x y l =>
    refine ⟨-1, ?_⟩
    simp only [listLocalizedCreate_cons, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_one_smul, ← mul_assoc]
    rw [eq_neg_of_add_eq_zero_left
      (localizedCreate_mul_localizedCreate_add_swap (L₁ := L₁) (L₂ := L₂)
        t_f t_fp y.1 x.1 y.2 x.2),
      neg_mul]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨s₁, hs₁⟩ := ih₁; obtain ⟨s₂, hs₂⟩ := ih₂
    exact ⟨s₁ * s₂, by rw [hs₁, hs₂, smul_smul]; push_cast; rfl⟩

private lemma dualAnnihilate_listLocalizedCreate_of_not_mem (t_f : ℝ) {t_fp : ℝ}
    (ht_fp : t_fp ≠ 0) (x : FCell L₁ L₂ × Spin) (l : List (FCell L₁ L₂ × Spin)) (hx : x ∉ l) :
    dualAnnihilate t_f t_fp x.1 x.2 (listLocalizedCreate t_f t_fp l vacuumState) = 0 := by
  induction l with
  | nil => simp [listLocalizedCreate_nil]
  | cons y ys ih =>
    have hne : ¬ (y.1 = x.1 ∧ y.2 = x.2) := fun ⟨h1, h2⟩ ↦ hx (by simp [Prod.ext h1 h2])
    have hcar := dualAnnihilate_mul_localizedCreate_add_swap (L₁ := L₁) (L₂ := L₂) (t_f := t_f)
      ht_fp y.1 x.1 y.2 x.2
    simp only [hne, ↓reduceIte] at hcar
    rw [listLocalizedCreate_cons, mul_apply_eq_comp, ← mul_apply_eq_comp,
      eq_neg_of_add_eq_zero_left hcar, LinearMap.neg_apply, mul_apply_eq_comp,
      ih (fun h ↦ hx (List.mem_cons_of_mem y h)), map_zero, neg_zero]

private lemma dualAnnihilate_listLocalizedCreate_cons (t_f : ℝ) {t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (x : FCell L₁ L₂ × Spin) (l : List (FCell L₁ L₂ × Spin)) (hx : x ∉ l) :
    dualAnnihilate t_f t_fp x.1 x.2 (listLocalizedCreate t_f t_fp (x :: l) vacuumState) =
      listLocalizedCreate t_f t_fp l vacuumState := by
  have hcar := dualAnnihilate_mul_localizedCreate_add_swap (L₁ := L₁) (L₂ := L₂) (t_f := t_f)
    ht_fp x.1 x.1 x.2 x.2
  simp only [and_self, ↓reduceIte] at hcar
  rw [listLocalizedCreate_cons, mul_apply_eq_comp, ← mul_apply_eq_comp,
    eq_sub_of_add_eq hcar, LinearMap.sub_apply, one_apply_eq_self, mul_apply_eq_comp,
    dualAnnihilate_listLocalizedCreate_of_not_mem t_f ht_fp x l hx, map_zero, sub_zero]

private lemma dualAnnihilate_listLocalizedCreate_mem (t_f : ℝ) {t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (x : FCell L₁ L₂ × Spin) (l l' : List (FCell L₁ L₂ × Spin)) (hn : l.Nodup)
    (hx : x ∈ l) (hp : (l.erase x).Perm l') :
    ∃ sgn : ℤˣ, dualAnnihilate t_f t_fp x.1 x.2 (listLocalizedCreate t_f t_fp l vacuumState) =
      (sgn : ℂ) • listLocalizedCreate t_f t_fp l' vacuumState := by
  obtain ⟨s₁, hs₁⟩ := listLocalizedCreate_perm t_f t_fp (List.perm_cons_erase hx)
  obtain ⟨s₂, hs₂⟩ := listLocalizedCreate_perm t_f t_fp hp
  refine ⟨s₁ * s₂, ?_⟩
  rw [hs₁, LinearMap.smul_apply, map_smul,
    dualAnnihilate_listLocalizedCreate_cons t_f ht_fp x (l.erase x) (List.Nodup.not_mem_erase hn),
    hs₂, LinearMap.smul_apply, smul_smul]
  push_cast; rfl

private lemma localizedCreate_apply_empty (t_f t_fp : ℝ) (R : FCell L₁ L₂) (σ : Spin)
    (φ : FockSpace (OrbitalSite L₁ L₂)) :
    localizedCreate t_f t_fp R σ φ ∅ = 0 := by
  simp only [localizedCreate_def, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hcr : createOp m σ φ ∅ = 0 := by simp [createOp_def, Module.Basis.exteriorCreation_apply]
  rw [hcr, mul_zero]

private lemma listDualAnnihilate_listLocalizedCreate_append (t_f : ℝ) {t_fp : ℝ}
    (ht_fp : t_fp ≠ 0) {l₁ l₂ : List (FCell L₁ L₂ × Spin)} (hn : l₁.Nodup)
    (hd : l₁.Disjoint l₂) :
    listDualAnnihilate t_f t_fp l₁ (listLocalizedCreate t_f t_fp (l₁ ++ l₂) vacuumState) =
      listLocalizedCreate t_f t_fp l₂ vacuumState := by
  induction l₁ with
  | nil => simp [listDualAnnihilate]
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    have hx_not : x ∉ xs ++ l₂ := by
      simp only [List.mem_append, not_or]; exact ⟨hn.1, fun h ↦ hd List.mem_cons_self h⟩
    rw [List.cons_append, listDualAnnihilate_cons, mul_apply_eq_comp,
      dualAnnihilate_listLocalizedCreate_cons t_f ht_fp x (xs ++ l₂) hx_not]
    exact ih hn.2 (fun _ ha ↦ hd (List.mem_cons_of_mem x ha))

private lemma listDualAnnihilate_empty_self (t_f : ℝ) {t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    {l : List (FCell L₁ L₂ × Spin)} (hn : l.Nodup) :
    (listDualAnnihilate t_f t_fp l (listLocalizedCreate t_f t_fp l vacuumState)) ∅ = 1 := by
  have h := listDualAnnihilate_listLocalizedCreate_append t_f ht_fp hn (List.disjoint_nil_right l)
  rw [List.append_nil] at h
  rw [h]; simp [listLocalizedCreate_nil, vacuumState_apply]

private lemma listDualAnnihilate_empty_ne (t_f : ℝ) {t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    {l₁ l₂ : List (FCell L₁ L₂ × Spin)} (hn₁ : l₁.Nodup) (hn₂ : l₂.Nodup)
    (hne : l₁.toFinset ≠ l₂.toFinset) :
    (listDualAnnihilate t_f t_fp l₁ (listLocalizedCreate t_f t_fp l₂ vacuumState)) ∅ = 0 := by
  by_cases hsub : ∃ x, x ∈ l₁ ∧ x ∉ l₂
  · obtain ⟨x, hx1, hx2⟩ := hsub
    obtain ⟨sgn, hs⟩ := listDualAnnihilate_perm t_f t_fp (List.perm_cons_erase hx1)
    rw [hs, LinearMap.smul_apply, listDualAnnihilate_cons, mul_apply_eq_comp,
      dualAnnihilate_listLocalizedCreate_of_not_mem t_f ht_fp x l₂ hx2, map_zero, smul_zero,
      Pi.zero_apply]
  · push Not at hsub
    obtain ⟨y, hy2, hy1⟩ : ∃ y, y ∈ l₂ ∧ y ∉ l₁ := by
      by_contra hnone; push Not at hnone; apply hne; ext x
      simpa [List.mem_toFinset] using ⟨fun hx ↦ hsub x hx, fun hx ↦ hnone x hx⟩
    let lrem : List (FCell L₁ L₂ × Spin) := l₂.filter (fun z ↦ decide (z ∉ l₁))
    have hdisj : l₁.Disjoint lrem := fun z hz1 hz2 ↦ by
      simp only [lrem, List.mem_filter, decide_eq_true_eq] at hz2; exact hz2.2 hz1
    have hperm : l₂.Perm (l₁ ++ lrem) := by
      refine (List.perm_ext_iff_of_nodup hn₂ (hn₁.append (hn₂.filter _) hdisj)).mpr fun z ↦ ?_
      simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun hz2 ↦ if hz1 : z ∈ l₁ then Or.inl hz1 else Or.inr ⟨hz2, hz1⟩,
        fun h ↦ h.elim (fun hz1 ↦ hsub z hz1) (fun h ↦ h.1)⟩
    obtain ⟨sgn, hs⟩ := listLocalizedCreate_perm t_f t_fp hperm
    rw [hs, LinearMap.smul_apply, map_smul,
      listDualAnnihilate_listLocalizedCreate_append t_f ht_fp hn₁ hdisj]
    have hy_rem : y ∈ lrem := List.mem_filter.mpr ⟨hy2, decide_eq_true hy1⟩
    obtain ⟨sgn', hs'⟩ := listLocalizedCreate_perm t_f t_fp (List.perm_cons_erase hy_rem)
    rw [hs', LinearMap.smul_apply, listLocalizedCreate_cons, mul_apply_eq_comp]
    simp [localizedCreate_apply_empty]

/-- Ordered multi-particle localized creation operator for spin-up cells `A_up` and spin-down
cells `A_down`, placing spin-up operators to the left of spin-down operators. -/
noncomputable def prodLocalizedCreate (t_f t_fp : ℝ)
    (A_up A_down : Finset (FCell L₁ L₂)) : FockOp (OrbitalSite L₁ L₂) :=
  ((A_up.sort fCellLE).foldr (fun R acc ↦ localizedCreate t_f t_fp R .up * acc) 1) *
    ((A_down.sort fCellLE).foldr (fun R acc ↦ localizedCreate t_f t_fp R .down * acc) 1)

/-- Ordered multi-particle localized flat-band state
`prodLocalizedCreate t_f t_fp A_up A_down |0⟩`. -/
noncomputable def prodLocalizedState (t_f t_fp : ℝ)
    (A_up A_down : Finset (FCell L₁ L₂)) : FockSpace (OrbitalSite L₁ L₂) :=
  prodLocalizedCreate t_f t_fp A_up A_down vacuumState

/-- Definitional expansion of `prodLocalizedCreate`. -/
lemma prodLocalizedCreate_def (t_f t_fp : ℝ) (A_up A_down : Finset (FCell L₁ L₂)) :
    prodLocalizedCreate t_f t_fp A_up A_down =
      ((A_up.sort fCellLE).foldr (fun R acc ↦ localizedCreate t_f t_fp R .up * acc) 1) *
        ((A_down.sort fCellLE).foldr
          (fun R acc ↦ localizedCreate t_f t_fp R .down * acc) 1) := by
  unfold prodLocalizedCreate; rfl

/-- Definitional expansion of `prodLocalizedState`. -/
lemma prodLocalizedState_def (t_f t_fp : ℝ) (A_up A_down : Finset (FCell L₁ L₂)) :
    prodLocalizedState t_f t_fp A_up A_down =
      prodLocalizedCreate t_f t_fp A_up A_down vacuumState := by
  unfold prodLocalizedState; rfl

private def upDownList (A_up A_down : Finset (FCell L₁ L₂)) : List (FCell L₁ L₂ × Spin) :=
  (A_up.sort fCellLE).map (·, .up) ++ (A_down.sort fCellLE).map (·, .down)

private lemma upDownList_nodup (A_up A_down : Finset (FCell L₁ L₂)) :
    (upDownList A_up A_down).Nodup := by
  refine List.Nodup.append ((A_up.sort_nodup fCellLE).map fun _ _ h ↦ (Prod.ext_iff.mp h).1)
    ((A_down.sort_nodup fCellLE).map fun _ _ h ↦ (Prod.ext_iff.mp h).1) fun x hx1 hx2 ↦ ?_
  simp only [List.mem_map, Finset.mem_sort] at hx1 hx2
  rcases hx1 with ⟨_, _, rfl⟩; rcases hx2 with ⟨_, _, h2⟩
  exact absurd (congrArg Prod.snd h2) (by simp)

private lemma mem_upDownList_iff (A_up A_down : Finset (FCell L₁ L₂)) (x : FCell L₁ L₂ × Spin) :
    x ∈ upDownList A_up A_down ↔
      (x.2 = .up ∧ x.1 ∈ A_up) ∨ (x.2 = .down ∧ x.1 ∈ A_down) := by
  simp only [upDownList, List.mem_append, List.mem_map, Finset.mem_sort]
  rcases x with ⟨R, σ⟩; cases σ <;> simp [Prod.ext_iff]

private lemma prodLocalizedCreate_eq_list (t_f t_fp : ℝ) (A_up A_down : Finset (FCell L₁ L₂)) :
    prodLocalizedCreate t_f t_fp A_up A_down =
      listLocalizedCreate t_f t_fp (upDownList A_up A_down) := by
  rw [prodLocalizedCreate_def, upDownList, listLocalizedCreate_append]
  congr 1 <;> simp [listLocalizedCreate, List.foldr_map]

/-- The empty localized product state equals the vacuum state. -/
@[simp]
theorem prodLocalizedState_empty (t_f t_fp : ℝ) :
    prodLocalizedState (L₁ := L₁) (L₂ := L₂) t_f t_fp ∅ ∅ = vacuumState := by
  simp [prodLocalizedState_def, prodLocalizedCreate_def, Finset.sort_empty]

/-- Ordered dual annihilation operator matching `prodLocalizedCreate t_f t_fp A_up A_down`. -/
noncomputable def prodDualAnnihilate (t_f t_fp : ℝ)
    (A_up A_down : Finset (FCell L₁ L₂)) : FockOp (OrbitalSite L₁ L₂) :=
  listDualAnnihilate t_f t_fp (upDownList A_up A_down)

/-- Canonical expansion coefficient of `ψ` along `prodLocalizedState t_f t_fp A_up A_down`. -/
noncomputable def dualCoeff (t_f t_fp : ℝ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (A_up A_down : Finset (FCell L₁ L₂)) : ℂ :=
  (prodDualAnnihilate t_f t_fp A_up A_down ψ) ∅

/-- Definitional expansion of `dualCoeff`. -/
lemma dualCoeff_def (t_f t_fp : ℝ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (A_up A_down : Finset (FCell L₁ L₂)) :
    dualCoeff t_f t_fp ψ A_up A_down = (prodDualAnnihilate t_f t_fp A_up A_down ψ) ∅ := by
  unfold dualCoeff; rfl

/-- Action of `dualAnnihilate` on `prodLocalizedState` when the mode is absent. -/
theorem dualAnnihilate_prodLocalizedState_of_not_mem {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A_up A_down : Finset (FCell L₁ L₂)) (R : FCell L₁ L₂) (σ : Spin)
    (hnot : (σ = .up ∧ R ∉ A_up) ∨ (σ = .down ∧ R ∉ A_down)) :
    dualAnnihilate t_f t_fp R σ (prodLocalizedState t_f t_fp A_up A_down) = 0 := by
  rw [prodLocalizedState_def, prodLocalizedCreate_eq_list]
  exact dualAnnihilate_listLocalizedCreate_of_not_mem t_f ht_fp (R, σ) (upDownList A_up A_down)
    (by rw [mem_upDownList_iff]; rcases hnot with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [h])

/-- Action of `dualAnnihilate` on `prodLocalizedState` when `(R, .up)` is present. -/
theorem dualAnnihilate_up_prodLocalizedState_mem {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A_up A_down : Finset (FCell L₁ L₂)) {R : FCell L₁ L₂} (hR : R ∈ A_up) :
    ∃ sgn : ℤˣ, dualAnnihilate t_f t_fp R .up (prodLocalizedState t_f t_fp A_up A_down) =
      (sgn : ℂ) • prodLocalizedState t_f t_fp (A_up.erase R) A_down := by
  rw [prodLocalizedState_def, prodLocalizedCreate_eq_list]
  have h := dualAnnihilate_listLocalizedCreate_mem t_f ht_fp (R, .up) (upDownList A_up A_down)
    (upDownList (A_up.erase R) A_down) (upDownList_nodup A_up A_down)
    ((mem_upDownList_iff A_up A_down (R, .up)).mpr (Or.inl ⟨rfl, hR⟩)) (by
      refine (List.perm_ext_iff_of_nodup ((upDownList_nodup A_up A_down).erase _)
        (upDownList_nodup (A_up.erase R) A_down)).mpr fun ⟨Q, τ⟩ ↦ ?_
      rw [List.Nodup.mem_erase_iff (upDownList_nodup A_up A_down), mem_upDownList_iff,
        mem_upDownList_iff]
      cases τ <;> simp [Finset.mem_erase, Prod.ext_iff, eq_comm])
  simpa only [← prodLocalizedCreate_eq_list, ← prodLocalizedState_def] using h

/-- Action of `dualAnnihilate` on `prodLocalizedState` when `(R, .down)` is present. -/
theorem dualAnnihilate_down_prodLocalizedState_mem {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A_up A_down : Finset (FCell L₁ L₂)) {R : FCell L₁ L₂} (hR : R ∈ A_down) :
    ∃ sgn : ℤˣ, dualAnnihilate t_f t_fp R .down (prodLocalizedState t_f t_fp A_up A_down) =
      (sgn : ℂ) • prodLocalizedState t_f t_fp A_up (A_down.erase R) := by
  rw [prodLocalizedState_def, prodLocalizedCreate_eq_list]
  have h := dualAnnihilate_listLocalizedCreate_mem t_f ht_fp (R, .down) (upDownList A_up A_down)
    (upDownList A_up (A_down.erase R)) (upDownList_nodup A_up A_down)
    ((mem_upDownList_iff A_up A_down (R, .down)).mpr (Or.inr ⟨rfl, hR⟩)) (by
      refine (List.perm_ext_iff_of_nodup ((upDownList_nodup A_up A_down).erase _)
        (upDownList_nodup A_up (A_down.erase R))).mpr fun ⟨Q, τ⟩ ↦ ?_
      rw [List.Nodup.mem_erase_iff (upDownList_nodup A_up A_down), mem_upDownList_iff,
        mem_upDownList_iff]
      cases τ <;> simp [Finset.mem_erase, Prod.ext_iff, eq_comm])
  simpa only [← prodLocalizedCreate_eq_list, ← prodLocalizedState_def] using h

/-- Bi-orthogonality of `dualCoeff` on `prodLocalizedState` basis states. -/
theorem dualCoeff_prodLocalizedState {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A_up A_down A_up' A_down' : Finset (FCell L₁ L₂)) :
    dualCoeff t_f t_fp (prodLocalizedState t_f t_fp A_up' A_down') A_up A_down =
      if A_up = A_up' ∧ A_down = A_down' then 1 else 0 := by
  rw [dualCoeff_def, prodDualAnnihilate, prodLocalizedState_def, prodLocalizedCreate_eq_list]
  by_cases h : A_up = A_up' ∧ A_down = A_down'
  · rcases h with ⟨rfl, rfl⟩; simp only [and_self, ↓reduceIte]
    exact listDualAnnihilate_empty_self t_f ht_fp (upDownList_nodup A_up A_down)
  · simp only [h, ↓reduceIte]
    refine listDualAnnihilate_empty_ne t_f ht_fp (upDownList_nodup A_up A_down)
      (upDownList_nodup A_up' A_down') fun hset ↦ h ⟨?_, ?_⟩
    · ext R; simpa only [List.mem_toFinset, mem_upDownList_iff, true_and, reduceCtorEq, false_and,
        or_false, eq_iff_iff] using congrArg ((R, Spin.up) ∈ ·) hset
    · ext R; simpa only [List.mem_toFinset, mem_upDownList_iff, reduceCtorEq, false_and, true_and,
        false_or, eq_iff_iff] using congrArg ((R, Spin.down) ∈ ·) hset

/-- Linear independence of the localized flat-band Fock states `prodLocalizedState`. -/
theorem linearIndependent_prodLocalizedState {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0) :
    LinearIndependent ℂ (fun p : Finset (FCell L₁ L₂) × Finset (FCell L₁ L₂) ↦
      prodLocalizedState t_f t_fp p.1 p.2) := by
  rw [linearIndependent_iff']
  intro s g hg p hp
  have hcoeff := congrArg (dualCoeff t_f t_fp · p.1 p.2) hg
  simp only [dualCoeff_def, map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · change g p * dualCoeff t_f t_fp (prodLocalizedState t_f t_fp p.1 p.2) p.1 p.2 = 0 at hcoeff
    simpa [dualCoeff_prodLocalizedState ht_fp] using hcoeff
  · intro q _ hqp
    have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hqp (Prod.ext h1 h2).symm
    change g q * dualCoeff t_f t_fp (prodLocalizedState t_f t_fp q.1 q.2) p.1 p.2 = 0
    simp [dualCoeff_prodLocalizedState ht_fp, hne]
  · intro hp'; exact absurd hp hp'

/-! ### Single-Occupancy Spin Configurations and Canonical Reconstruction -/

/-- Total extension of a spin assignment `σ : A → Spin` to `FCell L₁ L₂ → Spin`. -/
def extendSpin {A : Finset (FCell L₁ L₂)} (σ : A → Spin) (R : FCell L₁ L₂) : Spin :=
  if h : R ∈ A then σ ⟨R, h⟩ else .up

omit [NeZero L₁] [NeZero L₂] in
/-- Evaluation of `extendSpin` on cells inside `A`. -/
@[simp]
lemma extendSpin_apply_mem {A : Finset (FCell L₁ L₂)} (σ : A → Spin) {R : FCell L₁ L₂}
    (h : R ∈ A) : extendSpin σ R = σ ⟨R, h⟩ := by simp [extendSpin, h]

omit [NeZero L₁] [NeZero L₂] in
/-- Evaluation of `extendSpin` on cells outside `A`. -/
@[simp]
lemma extendSpin_apply_of_not_mem {A : Finset (FCell L₁ L₂)} (σ : A → Spin) {R : FCell L₁ L₂}
    (h : R ∉ A) : extendSpin σ R = .up := by simp [extendSpin, h]

/-- Ordered single-occupancy creation operator over `A : Finset (FCell L₁ L₂)`. -/
noncomputable def prodSpinCreate (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (σ : FCell L₁ L₂ → Spin) : FockOp (OrbitalSite L₁ L₂) :=
  (A.sort fCellLE).foldr (fun R acc ↦ localizedCreate t_f t_fp R (σ R) * acc) 1

/-- Ordered single-occupancy state `prodSpinCreate t_f t_fp A σ vacuumState`. -/
noncomputable def prodSpinState (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (σ : FCell L₁ L₂ → Spin) : FockSpace (OrbitalSite L₁ L₂) :=
  prodSpinCreate t_f t_fp A σ vacuumState

/-- Definitional expansion of `prodSpinCreate`. -/
lemma prodSpinCreate_def (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) (σ : FCell L₁ L₂ → Spin) :
    prodSpinCreate t_f t_fp A σ =
      (A.sort fCellLE).foldr (fun R acc ↦ localizedCreate t_f t_fp R (σ R) * acc) 1 := by
  unfold prodSpinCreate; rfl

/-- Definitional expansion of `prodSpinState`. -/
lemma prodSpinState_def (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂)) (σ : FCell L₁ L₂ → Spin) :
    prodSpinState t_f t_fp A σ = prodSpinCreate t_f t_fp A σ vacuumState := by
  unfold prodSpinState; rfl

private def spinList (A : Finset (FCell L₁ L₂)) (σ : FCell L₁ L₂ → Spin) :
    List (FCell L₁ L₂ × Spin) := (A.sort fCellLE).map (fun R ↦ (R, σ R))

private lemma spinList_nodup (A : Finset (FCell L₁ L₂)) (σ : FCell L₁ L₂ → Spin) :
    (spinList A σ).Nodup := (A.sort_nodup fCellLE).map fun _ _ h ↦ (Prod.ext_iff.mp h).1

private lemma mem_spinList_iff (A : Finset (FCell L₁ L₂)) (σ : FCell L₁ L₂ → Spin)
    (x : FCell L₁ L₂ × Spin) : x ∈ spinList A σ ↔ x.1 ∈ A ∧ x.2 = σ x.1 := by
  simp only [spinList, List.mem_map, Finset.mem_sort]
  exact ⟨fun ⟨R, hR, h⟩ ↦ ⟨h ▸ hR, h ▸ rfl⟩, fun ⟨h1, h2⟩ ↦ ⟨x.1, h1, Prod.ext rfl h2.symm⟩⟩

private lemma prodSpinCreate_eq_list (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (σ : FCell L₁ L₂ → Spin) :
    prodSpinCreate t_f t_fp A σ = listLocalizedCreate t_f t_fp (spinList A σ) := by
  simp [prodSpinCreate_def, spinList, listLocalizedCreate, List.foldr_map]

/-- Ordered dual annihilation operator matching `prodSpinCreate t_f t_fp A (extendSpin σ)`. -/
noncomputable def spinDualAnnihilate (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (σ : A → Spin) : FockOp (OrbitalSite L₁ L₂) :=
  listDualAnnihilate t_f t_fp (spinList A (extendSpin σ))

/-- Canonical single-occupancy coefficient functional for `ψ` on configuration `(A, σ)`. -/
noncomputable def spinConfigCoeff (t_f t_fp : ℝ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (A : Finset (FCell L₁ L₂)) (σ : A → Spin) : ℂ :=
  (spinDualAnnihilate t_f t_fp A σ ψ) ∅

/-- Definitional expansion of `spinConfigCoeff`. -/
lemma spinConfigCoeff_def (t_f t_fp : ℝ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (A : Finset (FCell L₁ L₂)) (σ : A → Spin) :
    spinConfigCoeff t_f t_fp ψ A σ = (spinDualAnnihilate t_f t_fp A σ ψ) ∅ := by
  unfold spinConfigCoeff; rfl

/-- Action of `dualAnnihilate` on `prodSpinState` when the mode `(R, σ')` is absent. -/
theorem dualAnnihilate_prodSpinState_of_not_mem {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂)) (σ : FCell L₁ L₂ → Spin) (R : FCell L₁ L₂) (σ' : Spin)
    (hnot : R ∉ A ∨ σ' ≠ σ R) :
    dualAnnihilate t_f t_fp R σ' (prodSpinState t_f t_fp A σ) = 0 := by
  rw [prodSpinState_def, prodSpinCreate_eq_list]
  exact dualAnnihilate_listLocalizedCreate_of_not_mem t_f ht_fp (R, σ') (spinList A σ)
    (by rw [mem_spinList_iff]; rintro ⟨h1, h2⟩; exact hnot.elim (· h1) (· h2))

/-- Action of `dualAnnihilate` on `prodSpinState` when `R ∈ A` and spin matches `σ R`. -/
theorem dualAnnihilate_prodSpinState_mem {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂)) (σ : FCell L₁ L₂ → Spin) {R : FCell L₁ L₂} (hR : R ∈ A) :
    ∃ sgn : ℤˣ, dualAnnihilate t_f t_fp R (σ R) (prodSpinState t_f t_fp A σ) =
      (sgn : ℂ) • prodSpinState t_f t_fp (A.erase R) σ := by
  rw [prodSpinState_def, prodSpinCreate_eq_list]
  have h := dualAnnihilate_listLocalizedCreate_mem t_f ht_fp (R, σ R) (spinList A σ)
    (spinList (A.erase R) σ) (spinList_nodup A σ) ((mem_spinList_iff A σ (R, σ R)).mpr ⟨hR, rfl⟩)
    (by
      refine (List.perm_ext_iff_of_nodup ((spinList_nodup A σ).erase _)
        (spinList_nodup (A.erase R) σ)).mpr fun ⟨Q, τ⟩ ↦ ?_
      rw [List.Nodup.mem_erase_iff (spinList_nodup A σ), mem_spinList_iff, mem_spinList_iff,
        Finset.mem_erase, ne_eq, ne_eq, Prod.ext_iff]
      exact ⟨fun ⟨hne, h1, h2⟩ ↦ ⟨⟨fun heq ↦ hne ⟨heq, h2.trans (congrArg σ heq)⟩, h1⟩, h2⟩,
        fun ⟨⟨hne, h1⟩, h2⟩ ↦ ⟨fun h ↦ hne h.1, h1, h2⟩⟩)
  simpa only [← prodSpinCreate_eq_list, ← prodSpinState_def] using h

/-- Vanishing of `spinConfigCoeff` on `prodSpinState` when the occupied subsets differ. -/
theorem spinConfigCoeff_prodSpinState_ne {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    {A A' : Finset (FCell L₁ L₂)} (hne : A ≠ A') (σ : A → Spin) (σ' : A' → Spin) :
    spinConfigCoeff t_f t_fp (prodSpinState t_f t_fp A' (extendSpin σ')) A σ = 0 := by
  rw [spinConfigCoeff_def, spinDualAnnihilate, prodSpinState_def, prodSpinCreate_eq_list]
  refine listDualAnnihilate_empty_ne t_f ht_fp (spinList_nodup A _) (spinList_nodup A' _)
    fun hset ↦ hne ?_
  ext R; constructor <;> intro hR
  · have hm : (R, extendSpin σ R) ∈ (spinList A (extendSpin σ)).toFinset := by
      simp [mem_spinList_iff, hR]
    rw [hset, List.mem_toFinset, mem_spinList_iff] at hm; exact hm.1
  · have hm : (R, extendSpin σ' R) ∈ (spinList A' (extendSpin σ')).toFinset := by
      simp [mem_spinList_iff, hR]
    rw [← hset, List.mem_toFinset, mem_spinList_iff] at hm; exact hm.1

/-- Bi-orthogonality of `spinConfigCoeff` on `prodSpinState` for the same subset `A`. -/
theorem spinConfigCoeff_prodSpinState_eq {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂)) (σ σ' : A → Spin) :
    spinConfigCoeff t_f t_fp (prodSpinState t_f t_fp A (extendSpin σ')) A σ =
      if σ = σ' then 1 else 0 := by
  rw [spinConfigCoeff_def, spinDualAnnihilate, prodSpinState_def, prodSpinCreate_eq_list]
  by_cases h : σ = σ'
  · subst h; simp only [↓reduceIte]
    exact listDualAnnihilate_empty_self t_f ht_fp (spinList_nodup A (extendSpin σ))
  · simp only [h, ↓reduceIte]
    refine listDualAnnihilate_empty_ne t_f ht_fp (spinList_nodup A _) (spinList_nodup A _)
      fun hset ↦ h (funext fun ⟨R, hR⟩ ↦ ?_)
    have hm : (R, extendSpin σ R) ∈ (spinList A (extendSpin σ)).toFinset := by
      simp [mem_spinList_iff, hR]
    rw [hset, List.mem_toFinset, mem_spinList_iff] at hm
    simpa [extendSpin_apply_mem _ hR] using hm.2

private lemma prodLocalizedState_eq_smul_prodSpinState_of_disjoint (t_f t_fp : ℝ)
    {A_up A_down : Finset (FCell L₁ L₂)} (hdisj : Disjoint A_up A_down) :
    ∃ sgn : ℤˣ, prodLocalizedState t_f t_fp A_up A_down =
      (sgn : ℂ) • prodSpinState t_f t_fp (A_up ∪ A_down)
        (fun R ↦ if R ∈ A_up then .up else .down) := by
  let σ : FCell L₁ L₂ → Spin := fun R ↦ if R ∈ A_up then .up else .down
  have hp : (upDownList A_up A_down).Perm (spinList (A_up ∪ A_down) σ) := by
    refine (List.perm_ext_iff_of_nodup (upDownList_nodup A_up A_down)
      (spinList_nodup (A_up ∪ A_down) σ)).mpr fun ⟨Q, τ⟩ ↦ ?_
    rw [mem_upDownList_iff, mem_spinList_iff]
    by_cases ha : Q ∈ A_up <;> cases τ <;>
      simp [σ, ha, Finset.disjoint_left.mp hdisj, Finset.mem_union]
  obtain ⟨sgn, hs⟩ := listLocalizedCreate_perm t_f t_fp hp
  exact ⟨sgn, by
    rw [prodLocalizedState_def, prodLocalizedCreate_eq_list, hs, LinearMap.smul_apply,
      ← prodSpinCreate_eq_list, ← prodSpinState_def]⟩

/-! ### Flat-Band Basis Expansion and No-Double-Occupancy Reduction -/

/-- `ℂ`-linear span of all ordered `n`-particle localized flat-band states
`prodLocalizedState`. -/
noncomputable def localizedBasisSpan (t_f t_fp : ℝ) (n : ℕ) :
    Submodule ℂ (FockSpace (OrbitalSite L₁ L₂)) :=
  Submodule.span ℂ { φ | ∃ (A_up A_down : Finset (FCell L₁ L₂)),
    A_up.card + A_down.card = n ∧ φ = prodLocalizedState t_f t_fp A_up A_down }

/-- Definitional expansion of `localizedBasisSpan`. -/
lemma localizedBasisSpan_def (t_f t_fp : ℝ) (n : ℕ) :
    localizedBasisSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp n =
      Submodule.span ℂ { φ | ∃ (A_up A_down : Finset (FCell L₁ L₂)),
        A_up.card + A_down.card = n ∧ φ = prodLocalizedState t_f t_fp A_up A_down } := by
  unfold localizedBasisSpan; rfl

/-- `ℂ`-linear span of all `n`-particle single-occupancy spin-configuration states. -/
noncomputable def singleOccupancySpan (t_f t_fp : ℝ) (n : ℕ) :
    Submodule ℂ (FockSpace (OrbitalSite L₁ L₂)) :=
  Submodule.span ℂ { φ | ∃ (A : Finset (FCell L₁ L₂)) (σ : A → Spin),
    A.card = n ∧ φ = prodSpinState t_f t_fp A (extendSpin σ) }

/-- Definitional expansion of `singleOccupancySpan`. -/
lemma singleOccupancySpan_def (t_f t_fp : ℝ) (n : ℕ) :
    singleOccupancySpan (L₁ := L₁) (L₂ := L₂) t_f t_fp n =
      Submodule.span ℂ { φ | ∃ (A : Finset (FCell L₁ L₂)) (σ : A → Spin),
        A.card = n ∧ φ = prodSpinState t_f t_fp A (extendSpin σ) } := by
  unfold singleOccupancySpan; rfl

/-- Any `prodSpinState t_f t_fp A (extendSpin σ)` belongs to
`singleOccupancySpan t_f t_fp A.card`. -/
theorem prodSpinState_mem_singleOccupancySpan (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (σ : A → Spin) :
    prodSpinState t_f t_fp A (extendSpin σ) ∈ singleOccupancySpan t_f t_fp A.card := by
  rw [singleOccupancySpan_def]; exact Submodule.subset_span ⟨A, σ, rfl, rfl⟩

private lemma flatBandFockSpan_zero_eq (t_f t_fp : ℝ) :
    (flatBandFockSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp 0 :
      Submodule ℂ (FockSpace (OrbitalSite L₁ L₂))) = Submodule.span ℂ {vacuumState} := rfl

private lemma flatBandFockSpan_succ_eq (t_f t_fp : ℝ) (n : ℕ) :
    (flatBandFockSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp (n + 1) :
      Submodule ℂ (FockSpace (OrbitalSite L₁ L₂))) =
      ⨆ (R : FCell L₁ L₂) (σ : Spin),
        (flatBandFockSpan t_f t_fp n).map (localizedCreate t_f t_fp R σ) := rfl

private lemma localizedCreate_prodLocalizedState_mem (t_f t_fp : ℝ) (n : ℕ)
    (R : FCell L₁ L₂) (σ : Spin) {A_up A_down : Finset (FCell L₁ L₂)}
    (hcard : A_up.card + A_down.card = n) :
    localizedCreate t_f t_fp R σ (prodLocalizedState t_f t_fp A_up A_down) ∈
      localizedBasisSpan t_f t_fp (n + 1) := by
  by_cases hx : (R, σ) ∈ upDownList A_up A_down
  · obtain ⟨sgn, hs⟩ := listLocalizedCreate_perm t_f t_fp (List.perm_cons_erase hx)
    rw [prodLocalizedState_def, prodLocalizedCreate_eq_list, hs, LinearMap.smul_apply, map_smul]
    change (sgn : ℂ) • ((localizedCreate t_f t_fp R σ * (localizedCreate t_f t_fp R σ *
      listLocalizedCreate t_f t_fp ((upDownList A_up A_down).erase (R, σ)))) vacuumState) ∈ _
    rw [← mul_assoc, localizedCreate_mul_self, zero_mul, LinearMap.zero_apply, smul_zero]
    exact Submodule.zero_mem _
  · let B_up := if σ = .up then insert R A_up else A_up
    let B_down := if σ = .down then insert R A_down else A_down
    have hperm : ((R, σ) :: upDownList A_up A_down).Perm (upDownList B_up B_down) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨hx, upDownList_nodup A_up A_down⟩)
        (upDownList_nodup B_up B_down)).mpr fun ⟨Q, τ⟩ ↦ ?_
      cases σ <;> cases τ <;> simp [B_up, B_down, mem_upDownList_iff, Prod.ext_iff, eq_comm]
    have hb : B_up.card + B_down.card = n + 1 := by
      cases σ
      · have hR : R ∉ A_up := fun h ↦
          hx ((mem_upDownList_iff A_up A_down (R, .up)).mpr (.inl ⟨rfl, h⟩))
        simp only [B_up, B_down, ↓reduceIte, Finset.card_insert_of_notMem hR, reduceCtorEq]; omega
      · have hR : R ∉ A_down := fun h ↦
          hx ((mem_upDownList_iff A_up A_down (R, .down)).mpr (.inr ⟨rfl, h⟩))
        simp only [B_up, B_down, reduceCtorEq, ↓reduceIte, Finset.card_insert_of_notMem hR]; omega
    obtain ⟨sgn, hs⟩ := listLocalizedCreate_perm t_f t_fp hperm
    have heq : localizedCreate t_f t_fp R σ (prodLocalizedState t_f t_fp A_up A_down) =
        (sgn : ℂ) • prodLocalizedState t_f t_fp B_up B_down := by
      rw [prodLocalizedState_def, prodLocalizedCreate_eq_list, ← mul_apply_eq_comp]
      change listLocalizedCreate t_f t_fp ((R, σ) :: upDownList A_up A_down) vacuumState = _
      rw [hs, LinearMap.smul_apply, ← prodLocalizedCreate_eq_list, ← prodLocalizedState_def]
    rw [heq]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨B_up, B_down, hb, rfl⟩)

/-- `flatBandFockSpan t_f t_fp n` is contained in `localizedBasisSpan t_f t_fp n`. -/
theorem flatBandFockSpan_le_localizedBasisSpan (t_f t_fp : ℝ) (n : ℕ) :
    flatBandFockSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp n ≤ localizedBasisSpan t_f t_fp n := by
  induction n with
  | zero =>
    rw [flatBandFockSpan_zero_eq, Submodule.span_le]
    intro φ hφ; rw [Set.mem_singleton_iff.mp hφ]
    exact Submodule.subset_span ⟨∅, ∅, rfl, (prodLocalizedState_empty t_f t_fp).symm⟩
  | succ n ih =>
    rw [flatBandFockSpan_succ_eq]
    refine iSup₂_le fun R σ ↦ Submodule.map_le_iff_le_comap.mpr (le_trans ih ?_)
    rw [localizedBasisSpan, Submodule.span_le]
    rintro φ ⟨A_up, A_down, hcard, rfl⟩
    exact localizedCreate_prodLocalizedState_mem t_f t_fp n R σ hcard

private lemma listLocalizedCreate_mem_flatBandFockSpan (t_f t_fp : ℝ)
    (l : List (FCell L₁ L₂ × Spin)) :
    listLocalizedCreate t_f t_fp l vacuumState ∈ flatBandFockSpan t_f t_fp l.length := by
  induction l with
  | nil =>
    rw [listLocalizedCreate_nil, one_apply_eq_self, List.length_nil, flatBandFockSpan_zero_eq]
    exact Submodule.subset_span rfl
  | cons x xs ih =>
    rw [listLocalizedCreate_cons, mul_apply_eq_comp, List.length_cons, flatBandFockSpan_succ_eq]
    exact Submodule.mem_iSup_of_mem x.1 (Submodule.mem_iSup_of_mem x.2 ⟨_, ih, rfl⟩)

/-- Every single-occupancy product state `prodSpinState t_f t_fp A σ` belongs to
`flatBandFockSpan t_f t_fp A.card`. -/
theorem prodSpinState_mem_flatBandFockSpan (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (σ : FCell L₁ L₂ → Spin) :
    prodSpinState t_f t_fp A σ ∈ flatBandFockSpan t_f t_fp A.card := by
  have hlen : (spinList A σ).length = A.card := by simp [spinList, Finset.length_sort]
  rw [prodSpinState_def, prodSpinCreate_eq_list, ← hlen]
  exact listLocalizedCreate_mem_flatBandFockSpan t_f t_fp (spinList A σ)

/-- `singleOccupancySpan t_f t_fp n` is contained in `flatBandFockSpan t_f t_fp n`. -/
theorem singleOccupancySpan_le_flatBandFockSpan (t_f t_fp : ℝ) (n : ℕ) :
    singleOccupancySpan (L₁ := L₁) (L₂ := L₂) t_f t_fp n ≤ flatBandFockSpan t_f t_fp n := by
  rw [singleOccupancySpan, Submodule.span_le]
  rintro φ ⟨A, σ, rfl, rfl⟩
  exact prodSpinState_mem_flatBandFockSpan t_f t_fp A (extendSpin σ)

/-- `localizedBasisSpan t_f t_fp n` is contained in `flatBandFockSpan t_f t_fp n`. -/
theorem localizedBasisSpan_le_flatBandFockSpan (t_f t_fp : ℝ) (n : ℕ) :
    localizedBasisSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp n ≤ flatBandFockSpan t_f t_fp n := by
  rw [localizedBasisSpan, Submodule.span_le]
  rintro φ ⟨A_up, A_down, hcard, rfl⟩
  have hlen : (upDownList A_up A_down).length = n := by
    simp [upDownList, Finset.length_sort, hcard]
  rw [prodLocalizedState_def, prodLocalizedCreate_eq_list, ← hlen]
  exact listLocalizedCreate_mem_flatBandFockSpan t_f t_fp (upDownList A_up A_down)

/-- Exact equality between `flatBandFockSpan t_f t_fp n` and `localizedBasisSpan t_f t_fp n`. -/
theorem flatBandFockSpan_eq_localizedBasisSpan (t_f t_fp : ℝ) (n : ℕ) :
    flatBandFockSpan (L₁ := L₁) (L₂ := L₂) t_f t_fp n = localizedBasisSpan t_f t_fp n :=
  le_antisymm (flatBandFockSpan_le_localizedBasisSpan t_f t_fp n)
    (localizedBasisSpan_le_flatBandFockSpan t_f t_fp n)

private noncomputable def dualProjector (t_f t_fp : ℝ) (n : ℕ) :
    FockSpace (OrbitalSite L₁ L₂) →ₗ[ℂ] FockSpace (OrbitalSite L₁ L₂) where
  toFun ψ := ∑ p ∈ (Finset.univ : Finset (Finset (FCell L₁ L₂) × Finset (FCell L₁ L₂))).filter
      (fun p ↦ p.1.card + p.2.card = n),
    dualCoeff t_f t_fp ψ p.1 p.2 • prodLocalizedState t_f t_fp p.1 p.2
  map_add' _ _ := by simp [dualCoeff_def, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [dualCoeff_def, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]

private noncomputable def spinProjector (t_f t_fp : ℝ) (n : ℕ) :
    FockSpace (OrbitalSite L₁ L₂) →ₗ[ℂ] FockSpace (OrbitalSite L₁ L₂) where
  toFun ψ := ∑ A ∈ (Finset.univ : Finset (FCell L₁ L₂)).powersetCard n, ∑ σ : A → Spin,
    spinConfigCoeff t_f t_fp ψ A σ • prodSpinState t_f t_fp A (extendSpin σ)
  map_add' _ _ := by simp [spinConfigCoeff_def, add_smul, Finset.sum_add_distrib]
  map_smul' c ψ := by
    simp only [spinConfigCoeff_def, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul]

/-- Basis expansion: every `ψ ∈ flatBandFockSpan t_f t_fp n` expands uniquely as a
`ℂ`-linear combination of `prodLocalizedState` with coefficients `dualCoeff`. -/
theorem eq_sum_dualCoeff_prodLocalizedState {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n) :
    ψ = ∑ p ∈ (Finset.univ : Finset (Finset (FCell L₁ L₂) × Finset (FCell L₁ L₂))).filter
        (fun p ↦ p.1.card + p.2.card = n),
      dualCoeff t_f t_fp ψ p.1 p.2 • prodLocalizedState t_f t_fp p.1 p.2 := by
  rw [flatBandFockSpan_eq_localizedBasisSpan] at hψ
  have hle : localizedBasisSpan t_f t_fp n ≤
      LinearMap.eqLocus (LinearMap.id : FockSpace (OrbitalSite L₁ L₂) →ₗ[ℂ] _)
        (dualProjector t_f t_fp n) := by
    rw [localizedBasisSpan, Submodule.span_le]
    rintro φ ⟨A_up, A_down, hcard, rfl⟩
    change prodLocalizedState t_f t_fp A_up A_down =
      dualProjector t_f t_fp n (prodLocalizedState t_f t_fp A_up A_down)
    dsimp [dualProjector]; symm; rw [Finset.sum_eq_single (A_up, A_down)]
    · simp [dualCoeff_prodLocalizedState ht_fp]
    · intro q _ hq
      have hne : ¬ (q.1 = A_up ∧ q.2 = A_down) := fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)
      simp [dualCoeff_prodLocalizedState ht_fp, hne]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (A_up, A_down), hcard⟩) hnot
  exact hle hψ

/-- Every state in `flatBandFockSpan t_f t_fp n` is annihilated by all `orthAnnihilate`. -/
theorem orthAnnihilate_eq_zero_of_mem_flatBandFockSpan {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n) :
    ∀ m σ, orthAnnihilate t_f t_fp m σ ψ = 0 := by
  rw [flatBandFockSpan_eq_localizedBasisSpan] at hψ
  have hker : ∀ m σ, localizedBasisSpan t_f t_fp n ≤
      LinearMap.ker (orthAnnihilate (L₁ := L₁) (L₂ := L₂) t_f t_fp m σ) := by
    intro m σ; rw [localizedBasisSpan, Submodule.span_le]
    rintro φ ⟨A_up, A_down, _, rfl⟩
    change orthAnnihilate t_f t_fp m σ (prodLocalizedState t_f t_fp A_up A_down) = 0
    rw [prodLocalizedState_def, prodLocalizedCreate_eq_list]
    induction (upDownList A_up A_down) with
    | nil => simp [listLocalizedCreate_nil]
    | cons x xs ih =>
      have hcar := orthAnnihilate_mul_localizedCreate_add_swap (L₁ := L₁) (L₂ := L₂) (t_f := t_f)
        ht_fp m x.1 σ x.2
      rw [listLocalizedCreate_cons, mul_apply_eq_comp, ← mul_apply_eq_comp,
        eq_neg_of_add_eq_zero_left hcar, LinearMap.neg_apply, mul_apply_eq_comp, ih,
        map_zero, neg_zero]
  exact fun m σ ↦ hker m σ hψ

/-- `f`-site Hubbard condition: for `t_fp ≠ 0`, any `ψ ∈ flatBandFockSpan t_f t_fp n`
annihilated by `c_{R,f,↑} c_{R,f,↓}` satisfies `b_{R,↑} b_{R,↓} ψ = 0`. -/
theorem dualAnnihilate_up_down_eq_zero_of_fHubbard {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0)
    (R : FCell L₁ L₂) :
    dualAnnihilate t_f t_fp R .up (dualAnnihilate t_f t_fp R .down ψ) = 0 := by
  have horth := orthAnnihilate_eq_zero_of_mem_flatBandFockSpan ht_fp n hψ
  let cf : ℂ := ((t_fp / normFactor t_f t_fp : ℝ) : ℂ)
  have hcf : cf ≠ 0 := by
    dsimp [cf]; exact_mod_cast div_ne_zero ht_fp (normFactor_ne_zero (Or.inr ht_fp))
  have hann_eq : ∀ σ, annihilateOp (.fSite R) σ =
      cf • dualAnnihilate t_f t_fp R σ + orthAnnihilate t_f t_fp (.fSite R) σ := fun σ ↦ by
    rw [annihilateOp_eq_sum_dualAnnihilate_add_orthAnnihilate t_f t_fp (.fSite R) σ]; congr 1
    rw [Finset.sum_eq_single R]
    · simp [localizedWavefn_fSite, cf]
    · intro R' _ hne; simp [localizedWavefn_fSite, hne.symm]
    · intro hR; exact absurd (Finset.mem_univ R) hR
  have hdown : annihilateOp (.fSite R) .down ψ = cf • dualAnnihilate t_f t_fp R .down ψ := by
    rw [hann_eq .down, LinearMap.add_apply, LinearMap.smul_apply, horth, add_zero]
  have horth_down : orthAnnihilate t_f t_fp (.fSite R) .up
      (dualAnnihilate t_f t_fp R .down ψ) = 0 := by
    have hswap := LinearMap.congr_fun
      (orthAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp (.fSite R) R
        .up .down) ψ
    simpa [mul_apply_eq_comp, horth] using hswap
  have h0 := hf R
  rw [hdown, map_smul, hann_eq .up, LinearMap.add_apply, LinearMap.smul_apply, horth_down,
    add_zero, smul_smul, smul_eq_zero] at h0
  exact h0.resolve_left (mul_ne_zero hcf hcf)

/-- Double-occupancy coefficient `dualCoeff t_f t_fp ψ A_up A_down` vanishes when
`¬ Disjoint A_up A_down` and `∀ R, b_{R,↑} b_{R,↓} ψ = 0`. -/
theorem dualCoeff_eq_zero_of_not_disjoint (t_f t_fp : ℝ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)}
    (hf_dual : ∀ R, dualAnnihilate t_f t_fp R .up (dualAnnihilate t_f t_fp R .down ψ) = 0)
    {A_up A_down : Finset (FCell L₁ L₂)} (hnd : ¬ Disjoint A_up A_down) :
    dualCoeff t_f t_fp ψ A_up A_down = 0 := by
  rw [Finset.not_disjoint_iff] at hnd; obtain ⟨R, hup, hdown⟩ := hnd
  have h1 : (R, Spin.up) ∈ upDownList A_up A_down :=
    (mem_upDownList_iff A_up A_down (R, .up)).mpr (Or.inl ⟨rfl, hup⟩)
  have h2 : (R, Spin.down) ∈ (upDownList A_up A_down).erase (R, Spin.up) := by
    rw [List.Nodup.mem_erase_iff (upDownList_nodup A_up A_down)]
    exact ⟨by simp, (mem_upDownList_iff A_up A_down (R, .down)).mpr (Or.inr ⟨rfl, hdown⟩)⟩
  have hp : (upDownList A_up A_down).Perm ((R, Spin.down) :: (R, Spin.up) ::
      (((upDownList A_up A_down).erase (R, Spin.up)).erase (R, Spin.down))) :=
    (List.perm_cons_erase h1).trans (List.Perm.cons _ (List.perm_cons_erase h2)) |>.trans
      (List.Perm.swap _ _ _)
  obtain ⟨sgn, hs⟩ := listDualAnnihilate_perm t_f t_fp hp
  rw [dualCoeff_def, prodDualAnnihilate, hs]
  simp only [listDualAnnihilate_cons, LinearMap.smul_apply, mul_apply_eq_comp, hf_dual R,
    map_zero, smul_zero, Pi.zero_apply]

/-- A state in `flatBandFockSpan t_f t_fp n` satisfying the `f`-site Hubbard condition belongs
to `singleOccupancySpan t_f t_fp n`. -/
theorem mem_singleOccupancySpan_of_fHubbard {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0) :
    ψ ∈ singleOccupancySpan t_f t_fp n := by
  have hf_dual := dualAnnihilate_up_down_eq_zero_of_fHubbard ht_fp n hψ hf
  rw [eq_sum_dualCoeff_prodLocalizedState ht_fp n hψ]
  refine Submodule.sum_mem _ fun p hp ↦ ?_
  by_cases hdisj : Disjoint p.1 p.2
  · obtain ⟨sgn, hs⟩ := prodLocalizedState_eq_smul_prodSpinState_of_disjoint t_f t_fp hdisj
    rw [hs, smul_smul]; refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨p.1 ∪ p.2, fun R ↦ if R.1 ∈ p.1 then .up else .down,
      by rw [Finset.card_union_of_disjoint hdisj]; exact (Finset.mem_filter.mp hp).2, ?_⟩
    have hlist : spinList (p.1 ∪ p.2)
          (extendSpin fun R : ↥(p.1 ∪ p.2) ↦ if R.1 ∈ p.1 then .up else .down) =
        spinList (p.1 ∪ p.2) (fun R ↦ if R ∈ p.1 then .up else .down) := by
      simp only [spinList, List.map_inj_left, Finset.mem_sort]
      intro R hR; rw [extendSpin_apply_mem _ hR]
    simp only [prodSpinState_def, prodSpinCreate_eq_list, hlist]
  · rw [dualCoeff_eq_zero_of_not_disjoint t_f t_fp hf_dual hdisj, zero_smul]
    exact Submodule.zero_mem _

/-- Exact reconstruction of any single-occupancy state in terms of `spinConfigCoeff`. -/
theorem eq_sum_spinConfigCoeff_of_mem_singleOccupancySpan {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (n : ℕ) {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ singleOccupancySpan t_f t_fp n) :
    ψ = ∑ A ∈ (Finset.univ : Finset (FCell L₁ L₂)).powersetCard n, ∑ σ : A → Spin,
      spinConfigCoeff t_f t_fp ψ A σ • prodSpinState t_f t_fp A (extendSpin σ) := by
  have hle : singleOccupancySpan t_f t_fp n ≤
      LinearMap.eqLocus (LinearMap.id : FockSpace (OrbitalSite L₁ L₂) →ₗ[ℂ] _)
        (spinProjector t_f t_fp n) := by
    rw [singleOccupancySpan, Submodule.span_le]
    rintro φ ⟨A, σ, hcard, rfl⟩
    change prodSpinState t_f t_fp A (extendSpin σ) =
      spinProjector t_f t_fp n (prodSpinState t_f t_fp A (extendSpin σ))
    dsimp [spinProjector]; symm; rw [Finset.sum_eq_single A]
    · rw [Finset.sum_eq_single σ]
      · simp [spinConfigCoeff_prodSpinState_eq ht_fp]
      · intro τ _ hτσ
        have hite : (if τ = σ then (1 : ℂ) else 0) = 0 :=
          ite_eq_right_iff.mpr (fun h ↦ absurd h hτσ)
        rw [spinConfigCoeff_prodSpinState_eq ht_fp, hite, zero_smul]
      · intro hσ'; exact absurd (Finset.mem_univ σ) hσ'
    · intro A' _ hA'
      refine Finset.sum_eq_zero fun τ _ ↦ ?_
      rw [spinConfigCoeff_prodSpinState_ne ht_fp hA' τ σ, zero_smul]
    · intro hA'; exact absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hcard⟩) hA'
  exact hle hψ

/-- Exact `spinConfigCoeff` reconstruction for states in `flatBandFockSpan` satisfying the
`f`-site Hubbard condition. -/
theorem eq_sum_spinConfigCoeff_of_fHubbard {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0) :
    ψ = ∑ A ∈ (Finset.univ : Finset (FCell L₁ L₂)).powersetCard n, ∑ σ : A → Spin,
      spinConfigCoeff t_f t_fp ψ A σ • prodSpinState t_f t_fp A (extendSpin σ) :=
  eq_sum_spinConfigCoeff_of_mem_singleOccupancySpan ht_fp n
    (mem_singleOccupancySpan_of_fHubbard ht_fp n hψ hf)

/-- Vanishing above half filling of the flat band (`|Λ_f| < n`) under the `f`-site Hubbard
condition. -/
theorem eq_zero_of_card_lt_of_fHubbard {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0) (n : ℕ)
    (hlt : Fintype.card (FCell L₁ L₂) < n) {ψ : FockSpace (OrbitalSite L₁ L₂)}
    (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0) :
    ψ = 0 := by
  rw [eq_sum_spinConfigCoeff_of_fHubbard ht_fp n hψ hf]
  refine Finset.sum_eq_zero fun A hA ↦ ?_
  have hcard : A.card = n := (Finset.mem_powersetCard.mp hA).2
  have hle : A.card ≤ Fintype.card (FCell L₁ L₂) := Finset.card_le_univ A
  omega

/-! ### `p_x`/`p_y`/Hund Zero-Interaction Conditions and Cluster Permutation Invariance -/

/-- Dual spin-exchange annihilation operator `b_{R,↑} b_{R',↓} - b_{R,↓} b_{R',↑}`. -/
noncomputable def dualSpinExchange (t_f t_fp : ℝ) (R R' : FCell L₁ L₂) :
    FockOp (OrbitalSite L₁ L₂) :=
  dualAnnihilate t_f t_fp R .up * dualAnnihilate t_f t_fp R' .down -
    dualAnnihilate t_f t_fp R .down * dualAnnihilate t_f t_fp R' .up

/-- Definitional expansion of `dualSpinExchange`. -/
lemma dualSpinExchange_def (t_f t_fp : ℝ) (R R' : FCell L₁ L₂) :
    dualSpinExchange t_f t_fp R R' =
      dualAnnihilate t_f t_fp R .up * dualAnnihilate t_f t_fp R' .down -
        dualAnnihilate t_f t_fp R .down * dualAnnihilate t_f t_fp R' .up := by
  unfold dualSpinExchange; rfl

/-- Symmetry of `dualSpinExchange`: `E_{R, R'} = E_{R', R}`. -/
theorem dualSpinExchange_symm (t_f t_fp : ℝ) (R R' : FCell L₁ L₂) :
    dualSpinExchange t_f t_fp R R' = dualSpinExchange t_f t_fp R' R := by
  have h1 := eq_neg_of_add_eq_zero_left
    (dualAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp R R' .up .down)
  have h2 := eq_neg_of_add_eq_zero_left
    (dualAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp R R' .down .up)
  rw [dualSpinExchange_def, dualSpinExchange_def, h1, h2]; abel

private lemma annihilateOp_pSite_eq_triple {t_f t_fp : ℝ} (r : PSite L₁ L₂) (o : POrbital)
    (A B C : FCell L₁ L₂) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hsupp : ∀ R, R ≠ A → R ≠ B → R ≠ C → localizedWavefn t_f t_fp R (.pSite r o) = 0)
    (σ : Spin) :
    annihilateOp (.pSite r o) σ =
      (localizedWavefn t_f t_fp A (.pSite r o) : ℂ) • dualAnnihilate t_f t_fp A σ +
      (localizedWavefn t_f t_fp B (.pSite r o) : ℂ) • dualAnnihilate t_f t_fp B σ +
      (localizedWavefn t_f t_fp C (.pSite r o) : ℂ) • dualAnnihilate t_f t_fp C σ +
      orthAnnihilate t_f t_fp (.pSite r o) σ := by
  rw [annihilateOp_eq_sum_dualAnnihilate_add_orthAnnihilate]; congr 1
  rw [← Finset.sum_subset (Finset.subset_univ ({A, B, C} : Finset (FCell L₁ L₂)))]
  · rw [Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_insert (by simp [hBC]),
      Finset.sum_singleton]; abel
  · intro R _ hR; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hR
    rw [hsupp R hR.1 hR.2.1 hR.2.2, ofReal_zero, zero_smul]

private lemma dualSpinExchange_sum_swap (t_f t_fp : ℝ) (X Y : FCell L₁ L₂) :
    dualAnnihilate t_f t_fp X .up * dualAnnihilate t_f t_fp Y .down +
      dualAnnihilate t_f t_fp Y .up * dualAnnihilate t_f t_fp X .down =
      dualSpinExchange t_f t_fp X Y := by
  rw [eq_neg_of_add_eq_zero_left
    (dualAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp Y X .up .down),
    dualSpinExchange_def]; abel

private lemma dualSpinExchange_of_triple {t_f t_fp : ℝ} (ht_f : t_f ≠ 0)
    (r : PSite L₁ L₂) (A B C : FCell L₁ L₂) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hsupp : ∀ R o, R ≠ A → R ≠ B → R ≠ C → localizedWavefn t_f t_fp R (.pSite r o) = 0)
    (hAx : localizedWavefn t_f t_fp A (.pSite r .px) = 0)
    (hAy : localizedWavefn t_f t_fp A (.pSite r .py) = t_f / normFactor t_f t_fp)
    (hBx : localizedWavefn t_f t_fp B (.pSite r .px) =
      (t_f / normFactor t_f t_fp) * (Real.sqrt 3 / 2))
    (hBy : localizedWavefn t_f t_fp B (.pSite r .py) = (t_f / normFactor t_f t_fp) * (-1 / 2))
    (hCx : localizedWavefn t_f t_fp C (.pSite r .px) =
      (t_f / normFactor t_f t_fp) * (-Real.sqrt 3 / 2))
    (hCy : localizedWavefn t_f t_fp C (.pSite r .py) = (t_f / normFactor t_f t_fp) * (-1 / 2))
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (horth : ∀ m σ, orthAnnihilate t_f t_fp m σ ψ = 0)
    (hf_dual : ∀ R, dualAnnihilate t_f t_fp R .up (dualAnnihilate t_f t_fp R .down ψ) = 0) :
    (annihilateOp (.pSite r .px) .up (annihilateOp (.pSite r .px) .down ψ) = 0 →
      dualSpinExchange t_f t_fp B C ψ = 0) ∧
    (dualSpinExchange t_f t_fp B C ψ = 0 →
      annihilateOp (.pSite r .py) .up (annihilateOp (.pSite r .py) .down ψ) = 0 →
      dualSpinExchange t_f t_fp B A ψ + dualSpinExchange t_f t_fp C A ψ = 0) ∧
    (dualSpinExchange t_f t_fp B C ψ = 0 →
      singletAnnihilate (.pSite r .px) (.pSite r .py) ψ = 0 →
      dualSpinExchange t_f t_fp B A ψ - dualSpinExchange t_f t_fp C A ψ = 0) := by
  let α : ℂ := ((t_f / normFactor t_f t_fp : ℝ) : ℂ)
  let s3 : ℂ := ((Real.sqrt 3 / 2 : ℝ) : ℂ)
  let opX (σ : Spin) := dualAnnihilate t_f t_fp B σ - dualAnnihilate t_f t_fp C σ
  let opY (σ : Spin) := dualAnnihilate t_f t_fp A σ -
    (1 / 2 : ℂ) • (dualAnnihilate t_f t_fp B σ + dualAnnihilate t_f t_fp C σ)
  have hα : α ≠ 0 := by
    dsimp [α]; exact_mod_cast div_ne_zero ht_f (normFactor_ne_zero (Or.inl ht_f))
  have hs3 : s3 ≠ 0 := by
    dsimp [s3]; exact_mod_cast div_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (by norm_num)
  have hx_op : ∀ σ, annihilateOp (.pSite r .px) σ =
      (α * s3) • opX σ + orthAnnihilate t_f t_fp (.pSite r .px) σ := fun σ ↦ by
    rw [annihilateOp_pSite_eq_triple r .px A B C hAB hAC hBC (fun R ↦ hsupp R .px) σ,
      hAx, hBx, hCx]
    simp only [α, s3, opX, ofReal_zero, zero_smul, zero_add, ofReal_mul, ofReal_div, ofReal_neg,
      ofReal_ofNat]; module
  have hy_op : ∀ σ, annihilateOp (.pSite r .py) σ =
      α • opY σ + orthAnnihilate t_f t_fp (.pSite r .py) σ := fun σ ↦ by
    rw [annihilateOp_pSite_eq_triple r .py A B C hAB hAC hBC (fun R ↦ hsupp R .py) σ,
      hAy, hBy, hCy]
    simp only [α, opY, ofReal_mul, ofReal_neg, ofReal_div, ofReal_one, ofReal_ofNat]; module
  have hod : ∀ m R σ₁ σ₂, orthAnnihilate t_f t_fp m σ₁ (dualAnnihilate t_f t_fp R σ₂ ψ) = 0 :=
    fun m R σ₁ σ₂ ↦ by
      have h := LinearMap.congr_fun
        (orthAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp m R σ₁ σ₂) ψ
      simpa [mul_apply_eq_comp, horth] using h
  have horthX : ∀ σ₁ σ₂, orthAnnihilate t_f t_fp (.pSite r .px) σ₁ (opX σ₂ ψ) = 0 :=
    fun _ _ ↦ by simp [opX, hod]
  have horthY : ∀ o σ₁ σ₂, orthAnnihilate t_f t_fp (.pSite r o) σ₁ (opY σ₂ ψ) = 0 :=
    fun _ _ _ ↦ by simp [opY, hod]
  have hy_app : ∀ σ, annihilateOp (.pSite r .py) σ ψ = α • opY σ ψ := fun σ ↦ by
    rw [hy_op σ, LinearMap.add_apply, LinearMap.smul_apply, horth, add_zero]
  have hf_mul : ∀ R, (dualAnnihilate t_f t_fp R .up * dualAnnihilate t_f t_fp R .down) ψ = 0 :=
    hf_dual
  have hf_rev : ∀ R, (dualAnnihilate t_f t_fp R .down * dualAnnihilate t_f t_fp R .up) ψ = 0 :=
    fun R ↦ by
      have hs := LinearMap.congr_fun
        (dualAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂)
          t_f t_fp R R .up .down) ψ
      simpa [hf_mul R] using hs
  refine ⟨fun hpx ↦ ?_, fun hBC_ex hpy ↦ ?_, fun hBC_ex hhund ↦ ?_⟩
  · have hd : annihilateOp (.pSite r .px) .down ψ = (α * s3) • opX .down ψ := by
      rw [hx_op .down, LinearMap.add_apply, LinearMap.smul_apply, horth, add_zero]
    rw [hd, map_smul, hx_op .up, LinearMap.add_apply, LinearMap.smul_apply, horthX, add_zero,
      smul_smul, smul_eq_zero] at hpx
    have hmid := hpx.resolve_left (by simp [hα, hs3])
    have hBCsum := LinearMap.congr_fun (dualSpinExchange_sum_swap t_f t_fp B C) ψ
    ext s; have hm_s := congrFun hmid s; have hsum_s := congrFun hBCsum s
    simp only [opX, LinearMap.sub_apply, LinearMap.add_apply, map_sub, sub_mul,
      ← mul_apply_eq_comp, hf_mul, Pi.zero_apply, Pi.sub_apply, Pi.add_apply] at hm_s hsum_s ⊢
    linear_combination -hm_s - hsum_s
  · rw [hy_app .down, map_smul, hy_op .up, LinearMap.add_apply, LinearMap.smul_apply, horthY,
      add_zero, smul_smul, smul_eq_zero] at hpy
    have hmid := hpy.resolve_left (by simp [hα])
    have hBA := LinearMap.congr_fun (dualSpinExchange_sum_swap t_f t_fp B A) ψ
    have hCA := LinearMap.congr_fun (dualSpinExchange_sum_swap t_f t_fp C A) ψ
    have hBCsum := LinearMap.congr_fun (dualSpinExchange_sum_swap t_f t_fp B C) ψ
    rw [hBC_ex] at hBCsum
    ext s; have hm_s := congrFun hmid s; have hBA_s := congrFun hBA s
    have hCA_s := congrFun hCA s; have hBC_s := congrFun hBCsum s
    simp only [opY, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, map_sub,
      map_add, map_smul, sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc,
      ← mul_apply_eq_comp, hf_mul, Pi.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul] at hm_s hBA_s hCA_s hBC_s ⊢
    linear_combination -2 * hm_s - hBA_s - hCA_s + (1 / 2 : ℂ) * hBC_s
  · rw [singletAnnihilate_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      hy_app .down, hy_app .up, map_smul, map_smul, hx_op .up, hx_op .down, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, horthY, horthY, add_zero,
      add_zero, smul_smul, smul_smul, ← smul_sub, smul_eq_zero] at hhund
    have hmid := hhund.resolve_left (by simp [hα, hs3])
    have hCB_ex : dualSpinExchange t_f t_fp C B ψ = 0 := by rw [dualSpinExchange_symm, hBC_ex]
    ext s
    have hm_s := congrFun hmid s; have h1_s := congrFun hBC_ex s; have h2_s := congrFun hCB_ex s
    simp only [opX, opY, dualSpinExchange_def, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_sub, map_add, map_smul, sub_mul, mul_sub, mul_add,
      ← mul_apply_eq_comp, hf_mul, hf_rev, Pi.zero_apply, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hm_s h1_s h2_s ⊢
    linear_combination hm_s + (1 / 2 : ℂ) * h1_s - (1 / 2 : ℂ) * h2_s

private lemma zmod_one_ne_zero {L : ℕ} (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h; have hv := congrArg ZMod.val h
  rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma dualSpinExchange_triple_hexVertex_zero (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (R₀ : FCell L₁ L₂) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0) :
    (annihilateOp (.pSite (hexVertex R₀ 0) .px) .up
        (annihilateOp (.pSite (hexVertex R₀ 0) .px) .down ψ) = 0 →
      dualSpinExchange t_f t_fp (fNeighbor R₀ 0) (fNeighbor R₀ 5) ψ = 0) ∧
    (dualSpinExchange t_f t_fp (fNeighbor R₀ 0) (fNeighbor R₀ 5) ψ = 0 →
      annihilateOp (.pSite (hexVertex R₀ 0) .py) .up
        (annihilateOp (.pSite (hexVertex R₀ 0) .py) .down ψ) = 0 →
      dualSpinExchange t_f t_fp (fNeighbor R₀ 0) R₀ ψ +
        dualSpinExchange t_f t_fp (fNeighbor R₀ 5) R₀ ψ = 0) ∧
    (dualSpinExchange t_f t_fp (fNeighbor R₀ 0) (fNeighbor R₀ 5) ψ = 0 →
      singletAnnihilate (.pSite (hexVertex R₀ 0) .px) (.pSite (hexVertex R₀ 0) .py) ψ = 0 →
      dualSpinExchange t_f t_fp (fNeighbor R₀ 0) R₀ ψ -
        dualSpinExchange t_f t_fp (fNeighbor R₀ 5) R₀ ψ = 0) := by
  refine dualSpinExchange_of_triple ht_f (hexVertex R₀ 0) R₀ (fNeighbor R₀ 0) (fNeighbor R₀ 5)
    (overlapGraph_adj_fNeighbor hL₁ hL₂ R₀ 0).ne (overlapGraph_adj_fNeighbor hL₁ hL₂ R₀ 5).ne
    (fun heq ↦ zmod_one_ne_zero hL₂ (by
      have hs := congrArg Prod.snd heq; simp only [fNeighbor_zero, fNeighbor_five] at hs
      linear_combination hs))
    (fun R o hR0 hR1 hR5 ↦ by
      rw [localizedWavefn_pSite, lowerLoopWavefn_pSite_of_forall_ne, mul_zero]
      intro i heq
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hexVertex_zero,
        hexVertex_one, hexVertex_two, hexVertex_three, hexVertex_four, hexVertex_five,
        Prod.mk.injEq, reduceCtorEq, false_and, true_and] at heq
      · exact hR0 (Prod.ext heq.1 heq.2).symm
      · exact hR5 (Prod.ext (by simp [fNeighbor_five]; linear_combination -heq.1)
          (by simp [fNeighbor_five]; linear_combination -heq.2))
      · exact hR1 (Prod.ext (by simp [fNeighbor_zero]; linear_combination -heq.1)
          (by simp [fNeighbor_zero, heq.2])))
    (by rw [localizedWavefn_hexVertex_px hL₁ hL₂ t_f t_fp R₀ 0, uPerpVec_zero]; ring)
    (by rw [localizedWavefn_hexVertex_py hL₁ hL₂ t_f t_fp R₀ 0, uPerpVec_zero]; simp)
    (by rw [← (hexVertex_zero_shared R₀).1, localizedWavefn_hexVertex_px hL₁ hL₂ _ _ _ 4,
      uPerpVec_four]; norm_num)
    (by rw [← (hexVertex_zero_shared R₀).1, localizedWavefn_hexVertex_py hL₁ hL₂ _ _ _ 4,
      uPerpVec_four]; norm_num)
    (by rw [← (hexVertex_zero_shared R₀).2, localizedWavefn_hexVertex_px hL₁ hL₂ _ _ _ 2,
      uPerpVec_two]; norm_num)
    (by rw [← (hexVertex_zero_shared R₀).2, localizedWavefn_hexVertex_py hL₁ hL₂ _ _ _ 2,
      uPerpVec_two]; norm_num)
    (orthAnnihilate_eq_zero_of_mem_flatBandFockSpan ht_fp n hψ)
    (dualAnnihilate_up_down_eq_zero_of_fHubbard ht_fp n hψ hf)

private lemma dualSpinExchange_triple_hexVertex_three (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (R₀ : FCell L₁ L₂) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0) :
    (annihilateOp (.pSite (hexVertex R₀ 3) .px) .up
        (annihilateOp (.pSite (hexVertex R₀ 3) .px) .down ψ) = 0 →
      dualSpinExchange t_f t_fp (fNeighbor R₀ 3) (fNeighbor R₀ 2) ψ = 0) ∧
    (dualSpinExchange t_f t_fp (fNeighbor R₀ 3) (fNeighbor R₀ 2) ψ = 0 →
      annihilateOp (.pSite (hexVertex R₀ 3) .py) .up
        (annihilateOp (.pSite (hexVertex R₀ 3) .py) .down ψ) = 0 →
      dualSpinExchange t_f t_fp (fNeighbor R₀ 3) R₀ ψ +
        dualSpinExchange t_f t_fp (fNeighbor R₀ 2) R₀ ψ = 0) ∧
    (dualSpinExchange t_f t_fp (fNeighbor R₀ 3) (fNeighbor R₀ 2) ψ = 0 →
      singletAnnihilate (.pSite (hexVertex R₀ 3) .px) (.pSite (hexVertex R₀ 3) .py) ψ = 0 →
      dualSpinExchange t_f t_fp (fNeighbor R₀ 3) R₀ ψ -
        dualSpinExchange t_f t_fp (fNeighbor R₀ 2) R₀ ψ = 0) := by
  refine dualSpinExchange_of_triple ht_f (hexVertex R₀ 3) R₀ (fNeighbor R₀ 3) (fNeighbor R₀ 2)
    (overlapGraph_adj_fNeighbor hL₁ hL₂ R₀ 3).ne (overlapGraph_adj_fNeighbor hL₁ hL₂ R₀ 2).ne
    (fun heq ↦ zmod_one_ne_zero hL₂ (by
      have hs := congrArg Prod.snd heq; simp only [fNeighbor_three, fNeighbor_two] at hs
      linear_combination -hs))
    (fun R o hR0 hR3 hR2 ↦ by
      rw [localizedWavefn_pSite, lowerLoopWavefn_pSite_of_forall_ne, mul_zero]
      intro i heq
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hexVertex_zero,
        hexVertex_one, hexVertex_two, hexVertex_three, hexVertex_four, hexVertex_five,
        Prod.mk.injEq, reduceCtorEq, false_and, true_and] at heq
      · exact hR3 (Prod.ext (by simp [fNeighbor_three, heq.1])
          (by simp [fNeighbor_three, heq.2]))
      · exact hR0 (Prod.ext (by linear_combination -heq.1) heq.2.symm)
      · exact hR2 (Prod.ext (by simp [fNeighbor_two, heq.1])
          (by simp [fNeighbor_two]; linear_combination -heq.2)))
    (by rw [localizedWavefn_hexVertex_px hL₁ hL₂ t_f t_fp R₀ 3, uPerpVec_three]; ring)
    (by rw [localizedWavefn_hexVertex_py hL₁ hL₂ t_f t_fp R₀ 3, uPerpVec_three]; norm_num; ring)
    (by rw [← (hexVertex_three_shared R₀).1, localizedWavefn_hexVertex_px hL₁ hL₂ _ _ _ 1,
      uPerpVec_one]; norm_num; ring)
    (by rw [← (hexVertex_three_shared R₀).1, localizedWavefn_hexVertex_py hL₁ hL₂ _ _ _ 1,
      uPerpVec_one]; norm_num; ring)
    (by rw [← (hexVertex_three_shared R₀).2, localizedWavefn_hexVertex_px hL₁ hL₂ _ _ _ 5,
      uPerpVec_five]; norm_num; ring)
    (by rw [← (hexVertex_three_shared R₀).2, localizedWavefn_hexVertex_py hL₁ hL₂ _ _ _ 5,
      uPerpVec_five]; norm_num; ring)
    (orthAnnihilate_eq_zero_of_mem_flatBandFockSpan ht_fp n hψ)
    (dualAnnihilate_up_down_eq_zero_of_fHubbard ht_fp n hψ hf)

/-- `p_x` zero-interaction condition at `hexVertex R₀ 0`. -/
theorem dualSpinExchange_px_hexVertex_zero (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (R₀ : FCell L₁ L₂) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0)
    (hpx : annihilateOp (.pSite (hexVertex R₀ 0) .px) .up
      (annihilateOp (.pSite (hexVertex R₀ 0) .px) .down ψ) = 0) :
    dualSpinExchange t_f t_fp (fNeighbor R₀ 0) (fNeighbor R₀ 5) ψ = 0 :=
  (dualSpinExchange_triple_hexVertex_zero hL₁ hL₂ ht_f ht_fp R₀ n hψ hf).1 hpx

/-- `p_x` zero-interaction condition at `hexVertex R₀ 3`. -/
theorem dualSpinExchange_px_hexVertex_three (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (R₀ : FCell L₁ L₂) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0)
    (hpx : annihilateOp (.pSite (hexVertex R₀ 3) .px) .up
      (annihilateOp (.pSite (hexVertex R₀ 3) .px) .down ψ) = 0) :
    dualSpinExchange t_f t_fp (fNeighbor R₀ 3) (fNeighbor R₀ 2) ψ = 0 :=
  (dualSpinExchange_triple_hexVertex_three hL₁ hL₂ ht_f ht_fp R₀ n hψ hf).1 hpx

/-- `p_y` zero-interaction condition at `hexVertex R₀ 0`. -/
theorem dualSpinExchange_py_hexVertex_zero (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (R₀ : FCell L₁ L₂) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0)
    (hpx : annihilateOp (.pSite (hexVertex R₀ 0) .px) .up
      (annihilateOp (.pSite (hexVertex R₀ 0) .px) .down ψ) = 0)
    (hpy : annihilateOp (.pSite (hexVertex R₀ 0) .py) .up
      (annihilateOp (.pSite (hexVertex R₀ 0) .py) .down ψ) = 0) :
    dualSpinExchange t_f t_fp (fNeighbor R₀ 0) R₀ ψ +
      dualSpinExchange t_f t_fp (fNeighbor R₀ 5) R₀ ψ = 0 :=
  (dualSpinExchange_triple_hexVertex_zero hL₁ hL₂ ht_f ht_fp R₀ n hψ hf).2.1
    (dualSpinExchange_px_hexVertex_zero hL₁ hL₂ ht_f ht_fp R₀ n hψ hf hpx) hpy

/-- `p_y` zero-interaction condition at `hexVertex R₀ 3`. -/
theorem dualSpinExchange_py_hexVertex_three (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (R₀ : FCell L₁ L₂) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0)
    (hpx : annihilateOp (.pSite (hexVertex R₀ 3) .px) .up
      (annihilateOp (.pSite (hexVertex R₀ 3) .px) .down ψ) = 0)
    (hpy : annihilateOp (.pSite (hexVertex R₀ 3) .py) .up
      (annihilateOp (.pSite (hexVertex R₀ 3) .py) .down ψ) = 0) :
    dualSpinExchange t_f t_fp (fNeighbor R₀ 3) R₀ ψ +
      dualSpinExchange t_f t_fp (fNeighbor R₀ 2) R₀ ψ = 0 :=
  (dualSpinExchange_triple_hexVertex_three hL₁ hL₂ ht_f ht_fp R₀ n hψ hf).2.1
    (dualSpinExchange_px_hexVertex_three hL₁ hL₂ ht_f ht_fp R₀ n hψ hf hpx) hpy

/-- Hund singlet zero-interaction condition at `hexVertex R₀ 0`. -/
theorem dualSpinExchange_hund_hexVertex_zero (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (R₀ : FCell L₁ L₂) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0)
    (hpx : annihilateOp (.pSite (hexVertex R₀ 0) .px) .up
      (annihilateOp (.pSite (hexVertex R₀ 0) .px) .down ψ) = 0)
    (hhund : singletAnnihilate (.pSite (hexVertex R₀ 0) .px) (.pSite (hexVertex R₀ 0) .py) ψ =
      0) :
    dualSpinExchange t_f t_fp (fNeighbor R₀ 0) R₀ ψ -
      dualSpinExchange t_f t_fp (fNeighbor R₀ 5) R₀ ψ = 0 :=
  (dualSpinExchange_triple_hexVertex_zero hL₁ hL₂ ht_f ht_fp R₀ n hψ hf).2.2
    (dualSpinExchange_px_hexVertex_zero hL₁ hL₂ ht_f ht_fp R₀ n hψ hf hpx) hhund

/-- Hund singlet zero-interaction condition at `hexVertex R₀ 3`. -/
theorem dualSpinExchange_hund_hexVertex_three (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (R₀ : FCell L₁ L₂) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0)
    (hpx : annihilateOp (.pSite (hexVertex R₀ 3) .px) .up
      (annihilateOp (.pSite (hexVertex R₀ 3) .px) .down ψ) = 0)
    (hhund : singletAnnihilate (.pSite (hexVertex R₀ 3) .px) (.pSite (hexVertex R₀ 3) .py) ψ =
      0) :
    dualSpinExchange t_f t_fp (fNeighbor R₀ 3) R₀ ψ -
      dualSpinExchange t_f t_fp (fNeighbor R₀ 2) R₀ ψ = 0 :=
  (dualSpinExchange_triple_hexVertex_three hL₁ hL₂ ht_f ht_fp R₀ n hψ hf).2.2
    (dualSpinExchange_px_hexVertex_three hL₁ hL₂ ht_f ht_fp R₀ n hψ hf hpx) hhund

omit [NeZero L₁] [NeZero L₂] in
private lemma overlapGraph_adj_iff (R R' : FCell L₁ L₂) :
    (overlapGraph L₁ L₂).Adj R R' ↔ R ≠ R' ∧ ∃ k : Fin 6, R' = fNeighbor R k := Iff.rfl

/-- Combined edge spin-exchange symmetry: along every edge of `overlapGraph L₁ L₂`, the
zero-interaction conditions force `(b_{R,↑} b_{R',↓} - b_{R,↓} b_{R',↑}) ψ = 0`. -/
theorem dualSpinExchange_eq_zero_of_overlapGraph_adj (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0)
    (hp : ∀ r o, annihilateOp (.pSite r o) .up (annihilateOp (.pSite r o) .down ψ) = 0)
    (hj : ∀ r, singletAnnihilate (.pSite r .px) (.pSite r .py) ψ = 0)
    {R R' : FCell L₁ L₂} (hadj : (overlapGraph L₁ L₂).Adj R R') :
    dualSpinExchange t_f t_fp R R' ψ = 0 := by
  have hpair : ∀ (A B C : FCell L₁ L₂),
      dualSpinExchange t_f t_fp A C ψ + dualSpinExchange t_f t_fp B C ψ = 0 →
      dualSpinExchange t_f t_fp A C ψ - dualSpinExchange t_f t_fp B C ψ = 0 →
      dualSpinExchange t_f t_fp C A ψ = 0 ∧ dualSpinExchange t_f t_fp C B ψ = 0 := by
    intro A B C hadd hsub
    rw [dualSpinExchange_symm t_f t_fp C A, dualSpinExchange_symm t_f t_fp C B]
    constructor <;> ext s <;>
      [have h := congrFun hadd s; have h := congrFun hadd s] <;>
      [have h' := congrFun hsub s; have h' := congrFun hsub s] <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h h' ⊢ <;>
      [linear_combination (1 / 2 : ℂ) * (h + h'); linear_combination (1 / 2 : ℂ) * (h - h')]
  have h05 : ∀ Q : FCell L₁ L₂,
      dualSpinExchange t_f t_fp Q (fNeighbor Q 0) ψ = 0 ∧
        dualSpinExchange t_f t_fp Q (fNeighbor Q 5) ψ = 0 := fun Q ↦
    hpair (fNeighbor Q 0) (fNeighbor Q 5) Q
      (dualSpinExchange_py_hexVertex_zero hL₁ hL₂ ht_f ht_fp Q n hψ hf (hp _ .px) (hp _ .py))
      (dualSpinExchange_hund_hexVertex_zero hL₁ hL₂ ht_f ht_fp Q n hψ hf (hp _ .px) (hj _))
  have h23 : ∀ Q : FCell L₁ L₂,
      dualSpinExchange t_f t_fp Q (fNeighbor Q 3) ψ = 0 ∧
        dualSpinExchange t_f t_fp Q (fNeighbor Q 2) ψ = 0 := fun Q ↦
    hpair (fNeighbor Q 3) (fNeighbor Q 2) Q
      (dualSpinExchange_py_hexVertex_three hL₁ hL₂ ht_f ht_fp Q n hψ hf (hp _ .px) (hp _ .py))
      (dualSpinExchange_hund_hexVertex_three hL₁ hL₂ ht_f ht_fp Q n hψ hf (hp _ .px) (hj _))
  have h1 : ∀ Q : FCell L₁ L₂, dualSpinExchange t_f t_fp Q (fNeighbor Q 1) ψ = 0 := fun Q ↦ by
    have hpx := dualSpinExchange_px_hexVertex_zero hL₁ hL₂ ht_f ht_fp (Q.1 - 1, Q.2 + 1) n hψ hf
      (hp _ .px)
    have hB : fNeighbor (Q.1 - 1, Q.2 + 1) 0 = fNeighbor Q 1 := by ext <;> simp
    have hC : fNeighbor (Q.1 - 1, Q.2 + 1) 5 = Q := by ext <;> simp
    rwa [hB, hC, dualSpinExchange_symm] at hpx
  have h4 : ∀ Q : FCell L₁ L₂, dualSpinExchange t_f t_fp Q (fNeighbor Q 4) ψ = 0 := fun Q ↦ by
    have hpx := dualSpinExchange_px_hexVertex_zero hL₁ hL₂ ht_f ht_fp (Q.1 - 1, Q.2) n hψ hf
      (hp _ .px)
    have hB : fNeighbor (Q.1 - 1, Q.2) 0 = Q := by ext <;> simp
    have hC : fNeighbor (Q.1 - 1, Q.2) 5 = fNeighbor Q 4 := by ext <;> simp
    rwa [hB, hC] at hpx
  obtain ⟨_, k, rfl⟩ := (overlapGraph_adj_iff R R').mp hadj
  fin_cases k
  · exact (h05 R).1
  · exact h1 R
  · exact (h23 R).2
  · exact (h23 R).1
  · exact h4 R
  · exact (h05 R).2

private lemma listDualAnnihilate_erase_extract {α : Type*} [DecidableEq α]
    (t_f t_fp : ℝ) (r : α) (l : List α) (hr : r ∈ l) :
    ∃ k : ℕ, ∀ f : α → FCell L₁ L₂ × Spin,
      listDualAnnihilate t_f t_fp (l.map f) =
        ((-1 : ℂ) ^ k) • (listDualAnnihilate t_f t_fp ((l.erase r).map f) *
          dualAnnihilate t_f t_fp (f r).1 (f r).2) := by
  induction l with
  | nil => simp at hr
  | cons x xs ih =>
    by_cases hxr : x = r
    · subst hxr; exact ⟨0, fun f ↦ by simp [listDualAnnihilate_cons]⟩
    · obtain ⟨k, hk⟩ := ih ((List.mem_cons.mp hr).resolve_left (Ne.symm hxr))
      refine ⟨k + 1, fun f ↦ ?_⟩
      have he : (x :: xs).erase r = x :: xs.erase r := by simp [hxr]
      rw [he, List.map_cons, List.map_cons, listDualAnnihilate_cons, listDualAnnihilate_cons,
        hk f, smul_mul_assoc, mul_assoc, mul_assoc, eq_neg_of_add_eq_zero_left
          (dualAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp (f r).1
            (f x).1 (f r).2 (f x).2),
        mul_neg, smul_neg, pow_succ, mul_neg_one, neg_smul]

/-- Spin-exchange invariance of `spinConfigCoeff` across any pair `R, R' ∈ A` satisfying
`dualSpinExchange t_f t_fp R R' ψ = 0`. -/
theorem spinConfigCoeff_swap_invariant (t_f t_fp : ℝ) (ψ : FockSpace (OrbitalSite L₁ L₂))
    (A : Finset (FCell L₁ L₂)) {R R' : FCell L₁ L₂} (hR : R ∈ A) (hR' : R' ∈ A)
    (hne : R ≠ R') (hex : dualSpinExchange t_f t_fp R R' ψ = 0) (σ : A → Spin) :
    spinConfigCoeff t_f t_fp ψ A (σ ∘ Equiv.swap ⟨R, hR⟩ ⟨R', hR'⟩) =
      spinConfigCoeff t_f t_fp ψ A σ := by
  let u : A := ⟨R, hR⟩; let v : A := ⟨R', hR'⟩
  let σ' : A → Spin := σ ∘ Equiv.swap u v
  have haux : ∀ (τ₁ τ₂ : A → Spin), (∀ w : A, w ≠ u → w ≠ v → τ₁ w = τ₂ w) →
      τ₁ u = .up → τ₁ v = .down → τ₂ u = .down → τ₂ v = .up →
      spinConfigCoeff t_f t_fp ψ A τ₁ = spinConfigCoeff t_f t_fp ψ A τ₂ := by
    intro τ₁ τ₂ hagree h1u h1v h2u h2v
    have hRu : R ∈ A.sort fCellLE := (Finset.mem_sort fCellLE).mpr hR
    have hRv : R' ∈ (A.sort fCellLE).erase R := by
      rw [List.Nodup.mem_erase_iff (A.sort_nodup fCellLE)]
      exact ⟨hne.symm, (Finset.mem_sort fCellLE).mpr hR'⟩
    obtain ⟨k₁, hk₁⟩ := listDualAnnihilate_erase_extract (L₁ := L₁) (L₂ := L₂) t_f t_fp R
      (A.sort fCellLE) hRu
    obtain ⟨k₂, hk₂⟩ := listDualAnnihilate_erase_extract (L₁ := L₁) (L₂ := L₂) t_f t_fp R'
      ((A.sort fCellLE).erase R) hRv
    let f₁ : FCell L₁ L₂ → FCell L₁ L₂ × Spin := fun Q ↦ (Q, extendSpin τ₁ Q)
    let f₂ : FCell L₁ L₂ → FCell L₁ L₂ × Spin := fun Q ↦ (Q, extendSpin τ₂ Q)
    have hrest : (((A.sort fCellLE).erase R).erase R').map f₁ =
        (((A.sort fCellLE).erase R).erase R').map f₂ := by
      refine List.map_inj_left.mpr fun Q hQ ↦ ?_
      have h1 := (List.Nodup.mem_erase_iff ((A.sort_nodup fCellLE).erase R)).mp hQ
      have h2 := (List.Nodup.mem_erase_iff (A.sort_nodup fCellLE)).mp h1.2
      have hQA : Q ∈ A := (Finset.mem_sort fCellLE).mp h2.2
      simp only [f₁, f₂, extendSpin_apply_mem _ hQA, hagree ⟨Q, hQA⟩
        (fun h ↦ h2.1 (congrArg Subtype.val h)) (fun h ↦ h1.1 (congrArg Subtype.val h))]
    have hL1 := hk₁ f₁; rw [hk₂ f₁] at hL1
    have hR1 := hk₁ f₂; rw [hk₂ f₂] at hR1
    simp only [f₁, f₂, extendSpin_apply_mem _ hR, extendSpin_apply_mem _ hR'] at hL1 hR1
    rw [h1u, h1v] at hL1; rw [h2u, h2v] at hR1
    have hex' : (dualAnnihilate t_f t_fp R' .down * dualAnnihilate t_f t_fp R .up -
        dualAnnihilate t_f t_fp R' .up * dualAnnihilate t_f t_fp R .down) ψ = 0 := by
      have ha1 := eq_neg_of_add_eq_zero_left
        (dualAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp R' R .down .up)
      have ha2 := eq_neg_of_add_eq_zero_left
        (dualAnnihilate_mul_dualAnnihilate_add_swap (L₁ := L₁) (L₂ := L₂) t_f t_fp R' R .up .down)
      rw [dualSpinExchange_def, LinearMap.sub_apply] at hex
      rw [LinearMap.sub_apply, ha1, ha2, LinearMap.neg_apply, LinearMap.neg_apply]
      ext s; have hs := congrFun hex s
      simp only [Pi.sub_apply, Pi.zero_apply, Pi.neg_apply] at hs ⊢; linear_combination -hs
    have hdiff : spinDualAnnihilate t_f t_fp A τ₁ ψ - spinDualAnnihilate t_f t_fp A τ₂ ψ = 0 := by
      rw [spinDualAnnihilate, spinDualAnnihilate, spinList, spinList]
      dsimp only [f₁, f₂] at hrest
      rw [hL1, hR1, hrest, smul_mul_assoc, smul_mul_assoc, mul_assoc, mul_assoc,
        LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        ← smul_sub, ← smul_sub, ← LinearMap.sub_apply, ← mul_sub, mul_apply_eq_comp, hex',
        map_zero, smul_zero, smul_zero]
    simpa [spinConfigCoeff_def] using sub_eq_zero.mp (congrFun hdiff ∅)
  have hagree : ∀ w : A, w ≠ u → w ≠ v → σ' w = σ w := fun w hwu hwv ↦ by
    simp [σ', Equiv.swap_apply_of_ne_of_ne hwu hwv]
  cases hu : σ u <;> cases hv : σ v
  · have heq : σ ∘ ⇑(Equiv.swap ⟨R, hR⟩ ⟨R', hR'⟩) = σ := funext fun w ↦ by
      simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all [u, v]
    rw [heq]
  · exact (haux σ σ' (fun w hwu hwv ↦ (hagree w hwu hwv).symm) hu hv
      (by simp [σ', hv]) (by simp [σ', hu])).symm
  · exact haux σ' σ hagree (by simp [σ', hv]) (by simp [σ', hu]) hu hv
  · have heq : σ ∘ ⇑(Equiv.swap ⟨R, hR⟩ ⟨R', hR'⟩) = σ := funext fun w ↦ by
      simp only [Function.comp_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all [u, v]
    rw [heq]

/-- Connected-cluster spin-permutation invariance: every permutation `π : Equiv.Perm A`
preserving connected components of `(overlapGraph L₁ L₂).induce A` preserves
`spinConfigCoeff t_f t_fp ψ A`. -/
theorem spinConfigCoeff_perm_invariant (hL₁ : 2 ≤ L₁) (hL₂ : 2 ≤ L₂)
    {t_f t_fp : ℝ} (ht_f : t_f ≠ 0) (ht_fp : t_fp ≠ 0) (n : ℕ)
    {ψ : FockSpace (OrbitalSite L₁ L₂)} (hψ : ψ ∈ flatBandFockSpan t_f t_fp n)
    (hf : ∀ R, annihilateOp (.fSite R) .up (annihilateOp (.fSite R) .down ψ) = 0)
    (hp : ∀ r o, annihilateOp (.pSite r o) .up (annihilateOp (.pSite r o) .down ψ) = 0)
    (hj : ∀ r, singletAnnihilate (.pSite r .px) (.pSite r .py) ψ = 0)
    (A : Finset (FCell L₁ L₂)) {π : Equiv.Perm A}
    (hcomp : ∀ x : A,
      ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk (π x) =
        ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk x)
    (σ : A → Spin) :
    spinConfigCoeff t_f t_fp ψ A (σ ∘ π) = spinConfigCoeff t_f t_fp ψ A σ := by
  refine invariant_of_edge_swap_invariant ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂)))
    (spinConfigCoeff t_f t_fp ψ A) ?_ hcomp σ
  intro u v hadj τ
  rw [SimpleGraph.induce_adj] at hadj
  exact spinConfigCoeff_swap_invariant t_f t_fp ψ A u.2 v.2 hadj.ne
    (dualSpinExchange_eq_zero_of_overlapGraph_adj hL₁ hL₂ ht_f ht_fp n hψ hf hp hj hadj) τ

end ZeroInteraction

end

end Papers.arxiv_2011_10554
