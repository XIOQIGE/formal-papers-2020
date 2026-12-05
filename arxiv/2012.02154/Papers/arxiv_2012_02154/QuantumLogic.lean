module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kartik Singhal, "Quantum Hoare Type
   Theory", arXiv:2012.02154, https://arxiv.org/abs/2012.02154. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Papers.arxiv_2012_02154.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unruh's Quantum Hoare Logic with Ghost Variables (`arXiv:2012.02154` §2.4)

This module formalizes the register-level predicates and ghost-variable combinators of Unruh's
quantum Hoare logic as presented in §2.4 (`main.tex:453-493`) of Kartik Singhal,
*Quantum Hoare Type Theory* (`arXiv:2012.02154`).

## Main definitions

* `Papers.arxiv_2012_02154.splitRegEquiv`, `splitState`, `embedProd`, `regSlice`: register
  decomposition `(V → Bool) ≃ (X → Bool) × (V \ X → Bool)` (`main.tex:459`).
* `Papers.arxiv_2012_02154.placeOn`: local unitary padding `U on X = U ⊗ I_{V \ X}`
  (`main.tex:492`).
* `Papers.arxiv_2012_02154.memSubspace`, `stateEq`: lifted subspace predicate `X ∈_q P`
  (`P ⊗ ℋ[V \ X]`) and state equality `X =_q ψ` (`main.tex:459, 462`).
* `Papers.arxiv_2012_02154.swapRegPerm`, `swapUnitary`, `quantumEq`, `classicalEq`: quantum
  equality `X ≡_q Y` and classical equality `X ≡_{cl} Y` (`main.tex:460-461`).
* `Papers.arxiv_2012_02154.addGhost`, `IsSeparableOn`, `IsClassicalOn`, `uniformWithGhost`:
  ghost-variable predicates `separable(X)`, `class(X)`, and `uniform(X)` (`main.tex:467-478`).

## Main results

* `Papers.arxiv_2012_02154.memSubspace_eq_span_embedProd`: `X ∈_q P` equals the tensor product
  subspace `P ⊗ ℋ[V \ X]`.
* `Papers.arxiv_2012_02154.unitaryImage_placeOn_memSubspace` and
  `unitaryImage_placeOn_memSubspace_disjoint`: local unitary transport and the quantum frame law.
* `Papers.arxiv_2012_02154.mem_stateEq_iff`: `Ψ ∈ (X =_q ψ) ↔ ∃ φ, Ψ = ψ ⊗ φ`.
* `Papers.arxiv_2012_02154.classicalEq_le_quantumEq`,
  `mem_classicalEq_iff_measureProb_eq_zero`: classical equality implies quantum equality and
  characterizes identical computational-basis measurements.
* `Papers.arxiv_2012_02154.isSeparableOn_iff`, `isClassicalOn_iff`,
  `isClassicalOn_implies_isSeparableOn`, `uniformWithGhost_measure_eq_uniform`: exact semantic
  characterizations of `separable(X)`, `class(X)`, and `uniform(X)`.
* `Papers.arxiv_2012_02154.quantum_logic_witnesses`: joint non-vacuity and sharpness witnesses.
-/

public section

namespace Papers.arxiv_2012_02154

open Matrix Finset Cslib.Quantum
open scoped Kronecker

/-! ### Register Splitting, Local Unitaries (`U on X`), and Subspace Lifting (`X ∈_q P`) -/

section RegisterSplit

variable {ι V : Type*}

/-- Splitting a register assignment `V → Bool` along an embedding `X : ι ↪ V` into its
restriction on `X` and its values on the complement `V \ X` (`main.tex:459`). -/
noncomputable def splitRegEquiv [Fintype ι] [DecidableEq V] (X : ι ↪ V) :
    (V → Bool) ≃ (ι → Bool) × ({v : V // ¬∃ i, X i = v} → Bool) :=
  (Equiv.piEquivPiSubtypeProd (fun v => ∃ i, X i = v) fun _ => Bool).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.ofInjective X X.injective).symm (Equiv.refl _))
      (Equiv.refl _))

@[simp] theorem splitRegEquiv_apply_fst [Fintype ι] [DecidableEq V] (X : ι ↪ V) (x : V → Bool) :
    (splitRegEquiv X x).1 = x ∘ X := by
  rfl

@[simp] theorem splitRegEquiv_apply_snd [Fintype ι] [DecidableEq V] (X : ι ↪ V) (x : V → Bool) :
    (splitRegEquiv X x).2 = fun v => x v.1 := by
  rfl

@[simp] theorem splitRegEquiv_symm_apply_wire [Fintype ι] [DecidableEq V] (X : ι ↪ V)
    (b : ι → Bool) (r : {v : V // ¬∃ i, X i = v} → Bool) (i : ι) :
    (splitRegEquiv X).symm (b, r) (X i) = b i :=
  congrFun (congrArg Prod.fst ((splitRegEquiv X).apply_symm_apply (b, r))) i

theorem splitRegEquiv_symm_apply_of_not [Fintype ι] [DecidableEq V] (X : ι ↪ V)
    (b : ι → Bool) (r : {v : V // ¬∃ i, X i = v} → Bool) (v : V) (hv : ¬∃ i, X i = v) :
    (splitRegEquiv X).symm (b, r) v = r ⟨v, hv⟩ :=
  congrFun (congrArg Prod.snd ((splitRegEquiv X).apply_symm_apply (b, r))) ⟨v, hv⟩

/-- `splitRegEquiv` agrees with `Cslib.Quantum.splitEquiv` on `Fin k ↪ Fin n`. -/
theorem splitRegEquiv_eq_splitEquiv {k n : ℕ} (A : Fin k ↪ Fin n) :
    splitRegEquiv A = splitEquiv A := by
  ext x <;> rfl

/-- Reindexing a full state `QState V` into a bipartite state on `(ι → Bool) × (V \ X → Bool)`. -/
noncomputable def splitState [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V) :
    QState V ≃ₗᵢ[ℂ] EuclideanSpace ℂ ((ι → Bool) × ({v : V // ¬∃ i, X i = v} → Bool)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitRegEquiv X)

theorem splitState_apply [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V)
    (Ψ : QState V) (b : ι → Bool) (r : {v : V // ¬∃ i, X i = v} → Bool) :
    (splitState X Ψ).ofLp (b, r) = Ψ.ofLp ((splitRegEquiv X).symm (b, r)) := by
  rfl

theorem splitState_symm_apply [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V)
    (Φ : EuclideanSpace ℂ ((ι → Bool) × ({v : V // ¬∃ i, X i = v} → Bool))) (x : V → Bool) :
    ((splitState X).symm Φ).ofLp x = Φ.ofLp (splitRegEquiv X x) := by
  rw [splitState, LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- Embedding a product state `ψ ⊗ φ` on `(X, V \ X)` into `QState V`. -/
noncomputable def embedProd [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V)
    (ψ : QState ι) (φ : QState {v : V // ¬∃ i, X i = v}) : QState V :=
  (splitState X).symm (prodState ψ φ)

theorem embedProd_apply [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V)
    (ψ : QState ι) (φ : QState {v : V // ¬∃ i, X i = v}) (x : V → Bool) :
    (embedProd X ψ φ).ofLp x = ψ.ofLp (x ∘ X) * φ.ofLp (fun v => x v.1) := by
  rw [embedProd, splitState_symm_apply, prodState_apply]
  rfl

theorem norm_embedProd [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V)
    (ψ : QState ι) (φ : QState {v : V // ¬∃ i, X i = v}) :
    ‖embedProd X ψ φ‖ = ‖ψ‖ * ‖φ‖ := by
  rw [embedProd, LinearIsometryEquiv.norm_map, norm_prodState]

/-- The linear slice map extracting the `X`-component of `Ψ` at complement basis string `r`. -/
noncomputable def regSlice [Fintype ι] [DecidableEq V] (X : ι ↪ V)
    (r : {v : V // ¬∃ i, X i = v} → Bool) : QState V →ₗ[ℂ] QState ι where
  toFun Ψ := WithLp.toLp 2 fun b => Ψ.ofLp ((splitRegEquiv X).symm (b, r))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem regSlice_apply [Fintype ι] [DecidableEq V] (X : ι ↪ V)
    (r : {v : V // ¬∃ i, X i = v} → Bool) (Ψ : QState V) (b : ι → Bool) :
    (regSlice X r Ψ).ofLp b = Ψ.ofLp ((splitRegEquiv X).symm (b, r)) := by
  rfl

theorem regSlice_embedProd [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V)
    (r : {v : V // ¬∃ i, X i = v} → Bool) (ψ : QState ι)
    (φ : QState {v : V // ¬∃ i, X i = v}) :
    regSlice X r (embedProd X ψ φ) = φ.ofLp r • ψ := by
  ext b
  simp only [regSlice_apply, embedProd_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : (splitRegEquiv X).symm (b, r) ∘ X = b := by
    funext i; exact splitRegEquiv_symm_apply_wire X b r i
  have h2 : (fun v : {v : V // ¬∃ i, X i = v} => (splitRegEquiv X).symm (b, r) v.1) = r := by
    funext v; exact splitRegEquiv_symm_apply_of_not X b r v.1 v.2
  rw [h1, h2, mul_comm]

/-- Decomposition of any state `Ψ : QState V` as `∑ r, embedProd X (regSlice X r Ψ) (ket r)`. -/
theorem sum_embedProd_regSlice [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V)
    (Ψ : QState V) :
    ∑ r : {v : V // ¬∃ i, X i = v} → Bool, embedProd X (regSlice X r Ψ) (ket r) = Ψ := by
  ext x
  simp only [WithLp.ofLp_sum, Finset.sum_apply, embedProd_apply, regSlice_apply, ket_apply]
  rw [Finset.sum_eq_single (fun v : {v : V // ¬∃ i, X i = v} => x v.1)]
  · simp only [↓reduceIte, mul_one]
    have hsplit : (splitRegEquiv X).symm (x ∘ X, fun v => x v.1) = x :=
      (splitRegEquiv X).symm_apply_apply x
    rw [hsplit]
  · intro r _ hr
    simp [Ne.symm hr]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Placing a unitary `U` on register `X` (`U on X`, `main.tex:492`)**: pads `U` with the
identity operator `I_{V \ X}` on all remaining qubits. -/
noncomputable def placeOn [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V) :
    unitaryGroup (ι → Bool) ℂ →* unitaryGroup (V → Bool) ℂ where
  toFun U :=
    ⟨((U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix ({v : V // ¬∃ i, X i = v} → Bool) _ ℂ)).submatrix
        (splitRegEquiv X) (splitRegEquiv X),
      submatrix_equiv_mem_unitary.mpr (kronecker_mem_unitary U.2 (one_mem _))⟩
  map_one' := Subtype.ext <| by simp [submatrix_one_equiv]
  map_mul' U W := Subtype.ext <| by
    simp only [Submonoid.coe_mul, submatrix_mul_equiv, ← mul_kronecker_mul, mul_one]

theorem placeOn_apply [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] (X : ι ↪ V)
    (U : unitaryGroup (ι → Bool) ℂ) (y x : V → Bool) :
    (placeOn X U : Matrix _ _ ℂ) y x =
      if ∀ v, (¬∃ i, X i = v) → y v = x v then (U : Matrix _ _ ℂ) (y ∘ X) (x ∘ X) else 0 := by
  simp only [placeOn, MonoidHom.coe_mk, OneHom.coe_mk, submatrix_apply, kroneckerMap_apply,
    splitRegEquiv_apply_fst, splitRegEquiv_apply_snd, Matrix.one_apply, funext_iff, Subtype.forall]
  split_ifs <;> simp

/-- `placeOn` agrees with `Cslib.Quantum.place` on `Fin k ↪ Fin n`. -/
theorem placeOn_eq_place {k n : ℕ} (A : Fin k ↪ Fin n) :
    placeOn A = place A := by
  ext U y x
  rw [placeOn_apply, place_apply]
  split_ifs <;> rfl

theorem regSlice_unitaryEquiv_placeOn [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) (U : unitaryGroup (ι → Bool) ℂ) (r : {v : V // ¬∃ i, X i = v} → Bool)
    (Ψ : QState V) :
    regSlice X r (unitaryEquiv (placeOn X U) Ψ) = unitaryEquiv U (regSlice X r Ψ) := by
  ext b
  simp only [regSlice_apply, unitaryEquiv_apply, mulVec, dotProduct]
  have hsum :
      (∑ x : V → Bool, (placeOn X U : Matrix (V → Bool) (V → Bool) ℂ)
          ((splitRegEquiv X).symm (b, r)) x * Ψ.ofLp x) =
        ∑ p : (ι → Bool) × ({v : V // ¬∃ i, X i = v} → Bool),
          (placeOn X U : Matrix (V → Bool) (V → Bool) ℂ) ((splitRegEquiv X).symm (b, r))
            ((splitRegEquiv X).symm p) * Ψ.ofLp ((splitRegEquiv X).symm p) :=
    Fintype.sum_equiv (splitRegEquiv X) _ _ (fun x => by simp)
  rw [hsum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b' _ => ?_
  rw [Finset.sum_eq_single r]
  · rw [placeOn_apply]
    have hagree : ∀ v (hv : ¬∃ i, X i = v),
        (splitRegEquiv X).symm (b, r) v = (splitRegEquiv X).symm (b', r) v := fun v hv => by
      rw [splitRegEquiv_symm_apply_of_not X b r v hv, splitRegEquiv_symm_apply_of_not X b' r v hv]
    have hb : (splitRegEquiv X).symm (b, r) ∘ X = b := by
      funext i; exact splitRegEquiv_symm_apply_wire X b r i
    have hb' : (splitRegEquiv X).symm (b', r) ∘ X = b' := by
      funext i; exact splitRegEquiv_symm_apply_wire X b' r i
    rw [ite_eq_left_iff.mpr (fun h => absurd hagree h), hb, hb']
  · intro r' _ hr'
    rw [placeOn_apply]
    have hne : ¬∀ v (hv : ¬∃ i, X i = v),
        (splitRegEquiv X).symm (b, r) v = (splitRegEquiv X).symm (b', r') v := by
      intro h
      apply hr'
      funext ⟨v, hv⟩
      have hv' := h v hv
      rw [splitRegEquiv_symm_apply_of_not X b r v hv,
        splitRegEquiv_symm_apply_of_not X b' r' v hv] at hv'
      exact hv'.symm
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Action of `placeOn X U` on a product state `ψ ⊗ φ`: `(U on X)(ψ ⊗ φ) = (U ψ) ⊗ φ`. -/
theorem unitaryEquiv_placeOn_embedProd [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) (U : unitaryGroup (ι → Bool) ℂ) (ψ : QState ι)
    (φ : QState {v : V // ¬∃ i, X i = v}) :
    unitaryEquiv (placeOn X U) (embedProd X ψ φ) = embedProd X (unitaryEquiv U ψ) φ := by
  have hslice (r : {v : V // ¬∃ i, X i = v} → Bool) :
      regSlice X r (unitaryEquiv (placeOn X U) (embedProd X ψ φ)) =
        regSlice X r (embedProd X (unitaryEquiv U ψ) φ) := by
    rw [regSlice_unitaryEquiv_placeOn, regSlice_embedProd, regSlice_embedProd, map_smul]
  rw [← sum_embedProd_regSlice X (unitaryEquiv (placeOn X U) (embedProd X ψ φ)),
    ← sum_embedProd_regSlice X (embedProd X (unitaryEquiv U ψ) φ)]
  exact Finset.sum_congr rfl fun r _ => by rw [hslice r]

/-- **Subspace lifting `X ∈_q P` (`main.tex:459`)**: the quantum variables `X` lie in subspace
`P ⊆ ℋ[X]`, corresponding to `P ⊗ ℋ[V \ X]` on the full register `V`. -/
noncomputable def memSubspace [Fintype ι] [DecidableEq V]
    (X : ι ↪ V) (P : QProp ι) : QProp V :=
  ⨅ r : {v : V // ¬∃ i, X i = v} → Bool, P.comap (regSlice X r)

theorem mem_memSubspace_iff [Fintype ι] [DecidableEq V]
    (X : ι ↪ V) (P : QProp ι) (Ψ : QState V) :
    Ψ ∈ memSubspace X P ↔ ∀ r, regSlice X r Ψ ∈ P := by
  simp [memSubspace]

/-- `X ∈_q P` equals the tensor subspace `P ⊗ ℋ[V \ X] = span { ψ ⊗ φ | ψ ∈ P }`
(`main.tex:459`). -/
theorem memSubspace_eq_span_embedProd [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) (P : QProp ι) :
    memSubspace X P =
      Submodule.span ℂ {Ψ : QState V | ∃ ψ ∈ P, ∃ φ, Ψ = embedProd X ψ φ} := by
  apply le_antisymm
  · intro Ψ hΨ
    rw [mem_memSubspace_iff] at hΨ
    rw [← sum_embedProd_regSlice X Ψ]
    refine Submodule.sum_mem _ fun r _ => Submodule.subset_span ?_
    exact ⟨regSlice X r Ψ, hΨ r, ket r, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨ψ, hψ, φ, rfl⟩
    rw [SetLike.mem_coe, mem_memSubspace_iff]
    intro r
    rw [regSlice_embedProd]
    exact P.smul_mem _ hψ

@[simp] theorem memSubspace_top [Fintype ι] [DecidableEq V] (X : ι ↪ V) :
    memSubspace X ⊤ = ⊤ := by
  ext Ψ
  simp [mem_memSubspace_iff]

@[simp] theorem memSubspace_bot [Fintype ι] [DecidableEq V] (X : ι ↪ V) :
    memSubspace X ⊥ = ⊥ := by
  ext Ψ
  rw [mem_memSubspace_iff, Submodule.mem_bot]
  constructor
  · intro h
    ext x
    have hr := congrArg (fun v => v.ofLp (x ∘ X)) (h (fun v => x v.1))
    simp only [regSlice_apply, WithLp.ofLp_zero, Pi.zero_apply] at hr
    have hsplit : (splitRegEquiv X).symm (x ∘ X, fun v => x v.1) = x :=
      (splitRegEquiv X).symm_apply_apply x
    rwa [hsplit] at hr
  · rintro rfl r
    simp

theorem memSubspace_inf [Fintype ι] [DecidableEq V] (X : ι ↪ V) (P Q : QProp ι) :
    memSubspace X (P ⊓ Q) = memSubspace X P ⊓ memSubspace X Q := by
  ext Ψ
  simp [mem_memSubspace_iff, forall_and]

@[gcongr] theorem memSubspace_mono [Fintype ι] [DecidableEq V] (X : ι ↪ V)
    {P Q : QProp ι} (h : P ≤ Q) : memSubspace X P ≤ memSubspace X Q := by
  intro Ψ hΨ
  rw [mem_memSubspace_iff] at hΨ ⊢
  exact fun r => h (hΨ r)

/-- Local unitary transport: `(U on X) · (X ∈_q P) = (X ∈_q (U · P))` (`main.tex:458-459, 492`). -/
theorem unitaryImage_placeOn_memSubspace [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) (U : unitaryGroup (ι → Bool) ℂ) (P : QProp ι) :
    unitaryImage (placeOn X U) (memSubspace X P) = memSubspace X (unitaryImage U P) := by
  ext Ψ
  rw [mem_unitaryImage_iff, mem_memSubspace_iff, mem_memSubspace_iff]
  refine forall_congr' fun r => ?_
  rw [unitaryEquiv_symm_eq, ← map_inv, regSlice_unitaryEquiv_placeOn, mem_unitaryImage_iff,
    unitaryEquiv_symm_eq]

/-- **Quantum Frame Law**: a unitary `U` acting on a register `Y` disjoint from `X` leaves any
subspace predicate `X ∈_q P` invariant (`main.tex:459, 492, 773`). -/
theorem unitaryImage_placeOn_memSubspace_disjoint {κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype V] [DecidableEq V] (X : ι ↪ V) (Y : κ ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) (U : unitaryGroup (κ → Bool) ℂ) (P : QProp ι) :
    unitaryImage (placeOn Y U) (memSubspace X P) = memSubspace X P := by
  have hpres (W : unitaryGroup (κ → Bool) ℂ) :
      unitaryImage (placeOn Y W) (memSubspace X P) ≤ memSubspace X P := by
    classical
    intro Ψ hΨ
    rw [mem_unitaryImage_iff] at hΨ
    set Φ : QState V := (unitaryEquiv (placeOn Y W)).symm Ψ
    have hΨeq : Ψ = unitaryEquiv (placeOn Y W) Φ :=
      ((unitaryEquiv (placeOn Y W)).apply_symm_apply Ψ).symm
    rw [hΨeq, mem_memSubspace_iff]
    intro r
    have hY_off : ∀ j : κ, ¬∃ i : ι, X i = Y j := by
      intro j ⟨i, hi⟩
      exact Set.disjoint_left.mp hXY ⟨i, hi⟩ ⟨j, rfl⟩
    have hcomb :
        regSlice X r (unitaryEquiv (placeOn Y W) Φ) =
          ∑ r' : {v : V // ¬∃ i, X i = v} → Bool,
            (if ∀ v : {v : V // ¬∃ i, X i = v}, (¬∃ j, Y j = v.1) → r v = r' v then
              (W : Matrix _ _ ℂ) (fun j => r ⟨Y j, hY_off j⟩) (fun j => r' ⟨Y j, hY_off j⟩)
            else 0) • regSlice X r' Φ := by
      ext b
      simp only [regSlice_apply, unitaryEquiv_apply, mulVec, dotProduct, WithLp.ofLp_sum,
        Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      have hsum :
          (∑ x : V → Bool, (placeOn Y W : Matrix (V → Bool) (V → Bool) ℂ)
              ((splitRegEquiv X).symm (b, r)) x * Φ.ofLp x) =
            ∑ p : (ι → Bool) × ({v : V // ¬∃ i, X i = v} → Bool),
              (placeOn Y W : Matrix (V → Bool) (V → Bool) ℂ) ((splitRegEquiv X).symm (b, r))
                ((splitRegEquiv X).symm p) * Φ.ofLp ((splitRegEquiv X).symm p) :=
        Fintype.sum_equiv (splitRegEquiv X) _ _ (fun x => by simp)
      rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r' _ => ?_
      rw [Finset.sum_eq_single b]
      · congr 1
        rw [placeOn_apply]
        have hY_r : ((splitRegEquiv X).symm (b, r) ∘ Y) = fun j => r ⟨Y j, hY_off j⟩ := by
          funext j
          exact splitRegEquiv_symm_apply_of_not X b r (Y j) (hY_off j)
        have hY_r' : ((splitRegEquiv X).symm (b, r') ∘ Y) = fun j => r' ⟨Y j, hY_off j⟩ := by
          funext j
          exact splitRegEquiv_symm_apply_of_not X b r' (Y j) (hY_off j)
        have hcond : (∀ v, (¬∃ j, Y j = v) →
              (splitRegEquiv X).symm (b, r) v = (splitRegEquiv X).symm (b, r') v) ↔
            (∀ v : {v : V // ¬∃ i, X i = v}, (¬∃ j, Y j = v.1) → r v = r' v) := by
          constructor
          · intro h ⟨v, hv⟩ hnv
            have h1 := h v hnv
            rwa [splitRegEquiv_symm_apply_of_not X b r v hv,
              splitRegEquiv_symm_apply_of_not X b r' v hv] at h1
          · intro h v hnv
            by_cases hx : ∃ i, X i = v
            · rcases hx with ⟨i, rfl⟩
              rw [splitRegEquiv_symm_apply_wire, splitRegEquiv_symm_apply_wire]
            · rw [splitRegEquiv_symm_apply_of_not X b r v hx,
                splitRegEquiv_symm_apply_of_not X b r' v hx]
              exact h ⟨v, hx⟩ hnv
        rw [if_congr hcond (by rw [hY_r, hY_r']) rfl]
      · intro b' _ hb'
        rw [placeOn_apply]
        have hne : ¬∀ v, (¬∃ j, Y j = v) →
            (splitRegEquiv X).symm (b, r) v = (splitRegEquiv X).symm (b', r') v := by
          intro h
          apply hb'
          funext i
          have hXi : ¬∃ j, Y j = X i := by
            rintro ⟨j, hj⟩
            exact Set.disjoint_left.mp hXY ⟨i, rfl⟩ ⟨j, hj⟩
          have h1 := h (X i) hXi
          rw [splitRegEquiv_symm_apply_wire, splitRegEquiv_symm_apply_wire] at h1
          exact h1.symm
        rw [ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    rw [hcomb]
    refine Submodule.sum_mem _ fun r' _ => P.smul_mem _ ?_
    have hΦ : Φ ∈ memSubspace X P := hΨ
    exact (mem_memSubspace_iff X P Φ).mp hΦ r'
  apply le_antisymm (hpres U)
  have h1 : unitaryImage (placeOn Y U)⁻¹ (memSubspace X P) ≤ memSubspace X P := by
    rw [← map_inv]
    exact hpres U⁻¹
  have h2 := (unitaryImage_le_iff (placeOn Y U)⁻¹ (memSubspace X P) (memSubspace X P)).mp h1
  rwa [inv_inv] at h2

/-- **State equality `X =_q ψ` (`main.tex:462`)**: sugar for `X ∈_q span{ψ}`. -/
noncomputable def stateEq [Fintype ι] [DecidableEq V]
    (X : ι ↪ V) (ψ : QState ι) : QProp V :=
  memSubspace X (Submodule.span ℂ ({ψ} : Set (QState ι)))

/-- Semantic characterization relating `stateEq` and `memSubspace`. -/
theorem stateEq_eq_memSubspace [Fintype ι] [DecidableEq V]
    (X : ι ↪ V) (ψ : QState ι) :
    stateEq X ψ = memSubspace X (stateSpan {ψ}) := by
  rfl

/-- `Ψ ∈ (X =_q ψ)` holds iff `Ψ` factors as `ψ ⊗ φ` for some state `φ` on `V \ X`
(`main.tex:462, 465`). -/
theorem mem_stateEq_iff [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) (ψ : QState ι) (Ψ : QState V) :
    Ψ ∈ stateEq X ψ ↔ ∃ φ : QState {v : V // ¬∃ i, X i = v}, Ψ = embedProd X ψ φ := by
  rw [stateEq, mem_memSubspace_iff]
  constructor
  · intro h
    have hc : ∀ r, ∃ c : ℂ, c • ψ = regSlice X r Ψ := fun r =>
      Submodule.mem_span_singleton.mp (h r)
    choose c hc using hc
    refine ⟨WithLp.toLp 2 c, ?_⟩
    ext x
    rw [embedProd_apply]
    have hsplit : (splitRegEquiv X).symm (x ∘ X, fun v => x v.1) = x :=
      (splitRegEquiv X).symm_apply_apply x
    have h1 := congrArg (fun v => v.ofLp (x ∘ X)) (hc (fun v => x v.1))
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, regSlice_apply, hsplit] at h1
    rw [← h1, mul_comm]
  · rintro ⟨φ, rfl⟩ r
    rw [regSlice_embedProd]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem unitaryImage_placeOn_stateEq [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) (U : unitaryGroup (ι → Bool) ℂ) (ψ : QState ι) :
    unitaryImage (placeOn X U) (stateEq X ψ) = stateEq X (unitaryEquiv U ψ) := by
  rw [stateEq, unitaryImage_placeOn_memSubspace, unitaryImage_span_singleton, stateEq]

theorem unitaryImage_placeOn_stateEq_disjoint {κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Fintype V] [DecidableEq V] (X : ι ↪ V) (Y : κ ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) (U : unitaryGroup (κ → Bool) ℂ) (ψ : QState ι) :
    unitaryImage (placeOn Y U) (stateEq X ψ) = stateEq X ψ :=
  unitaryImage_placeOn_memSubspace_disjoint X Y hXY U _

end RegisterSplit

/-! ### Quantum Equality (`X ≡_q Y`) and Classical Equality (`X ≡_{cl} Y`, `main.tex:460-461`) -/

section EqualityPredicates

variable {ι V : Type*}

/-- Disjointness-preserving register swap permutation `SWAP_{X,Y} ∈ Perm V` swapping `X i ↔ Y i`
and fixing all other qubits (`main.tex:460`). -/
noncomputable def swapRegPerm [Fintype ι] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) : Equiv.Perm V :=
  let f : V → V := fun v =>
    if hx : ∃ i, X i = v then Y hx.choose
    else if hy : ∃ i, Y i = v then X hy.choose
    else v
  have hinv : Function.Involutive f := by
    intro v
    dsimp only [f]
    by_cases hx : ∃ i, X i = v
    · have hi : X hx.choose = v := hx.choose_spec
      have hnx : ¬∃ j, X j = Y hx.choose := by
        rintro ⟨j, hj⟩
        exact Set.disjoint_left.mp hXY ⟨j, hj⟩ ⟨hx.choose, rfl⟩
      have hy : ∃ j, Y j = Y hx.choose := ⟨hx.choose, rfl⟩
      simp only [hx, ↓reduceDIte, hnx, hy]
      have hch : hy.choose = hx.choose := Y.injective hy.choose_spec
      rw [hch, hi]
    · by_cases hy : ∃ i, Y i = v
      · have hi : Y hy.choose = v := hy.choose_spec
        have hx' : ∃ j, X j = X hy.choose := ⟨hy.choose, rfl⟩
        simp only [hx, hy, ↓reduceDIte, hx']
        have hch : hx'.choose = hy.choose := X.injective hx'.choose_spec
        rw [hch, hi]
      · simp [hx, hy]
  hinv.toPerm

theorem swapRegPerm_apply_left [Fintype ι] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) (i : ι) :
    swapRegPerm X Y hXY (X i) = Y i := by
  have hx : ∃ j, X j = X i := ⟨i, rfl⟩
  change (if hx : ∃ j, X j = X i then Y hx.choose
    else if hy : ∃ j, Y j = X i then X hy.choose else X i) = Y i
  simp only [hx, ↓reduceDIte]
  rw [X.injective hx.choose_spec]

theorem swapRegPerm_apply_right [Fintype ι] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) (i : ι) :
    swapRegPerm X Y hXY (Y i) = X i := by
  have hnx : ¬∃ j, X j = Y i := by
    rintro ⟨j, hj⟩
    exact Set.disjoint_left.mp hXY ⟨j, hj⟩ ⟨i, rfl⟩
  have hy : ∃ j, Y j = Y i := ⟨i, rfl⟩
  change (if hx : ∃ j, X j = Y i then Y hx.choose
    else if hy : ∃ j, Y j = Y i then X hy.choose else Y i) = X i
  simp only [hnx, ↓reduceDIte, hy]
  rw [Y.injective hy.choose_spec]

theorem swapRegPerm_apply_other [Fintype ι] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) {v : V}
    (hx : ¬∃ i, X i = v) (hy : ¬∃ i, Y i = v) :
    swapRegPerm X Y hXY v = v := by
  change (if hx : ∃ j, X j = v then Y hx.choose
    else if hy : ∃ j, Y j = v then X hy.choose else v) = v
  simp [hx, hy]

theorem swapRegPerm_involutive [Fintype ι] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) (v : V) :
    swapRegPerm X Y hXY (swapRegPerm X Y hXY v) = v := by
  by_cases hx : ∃ i, X i = v
  · rcases hx with ⟨i, rfl⟩
    rw [swapRegPerm_apply_left, swapRegPerm_apply_right]
  · by_cases hy : ∃ i, Y i = v
    · rcases hy with ⟨i, rfl⟩
      rw [swapRegPerm_apply_right, swapRegPerm_apply_left]
    · rw [swapRegPerm_apply_other X Y hXY hx hy, swapRegPerm_apply_other X Y hXY hx hy]

theorem swapRegPerm_symm_eq [Fintype ι] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) :
    swapRegPerm X Y hXY = swapRegPerm Y X hXY.symm := by
  ext v
  by_cases hx : ∃ i, X i = v
  · rcases hx with ⟨i, rfl⟩
    rw [swapRegPerm_apply_left, swapRegPerm_apply_right]
  · by_cases hy : ∃ i, Y i = v
    · rcases hy with ⟨i, rfl⟩
      rw [swapRegPerm_apply_right, swapRegPerm_apply_left]
    · rw [swapRegPerm_apply_other X Y hXY hx hy, swapRegPerm_apply_other Y X hXY.symm hy hx]

/-- The unitary `SWAP_{X,Y}` operator exchanging disjoint registers `X` and `Y` (`main.tex:460`). -/
noncomputable def swapUnitary [Fintype ι] [Fintype V] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) : unitaryGroup (V → Bool) ℂ :=
  let σ : (V → Bool) → (V → Bool) := fun x => x ∘ swapRegPerm X Y hXY
  have hσ : Function.Involutive σ := fun x => by
    funext v
    exact congrArg x (swapRegPerm_involutive X Y hXY v)
  let M : Matrix (V → Bool) (V → Bool) ℂ := Matrix.of fun y x => if y = σ x then 1 else 0
  have hH : M.IsHermitian := by
    ext y x
    have hiff : (x = σ y) ↔ (y = σ x) := ⟨fun h => by rw [h, hσ y], fun h => by rw [h, hσ x]⟩
    rw [conjTranspose_apply]
    simp only [M, Matrix.of_apply, apply_ite star, star_one, star_zero, if_congr hiff rfl rfl]
  have hM2 : M * M = 1 := by
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [M, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single (σ y)]
    · have hiff : (σ y = σ x) ↔ (y = x) :=
        ⟨fun h => by simpa [hσ y, hσ x] using congrArg σ h, fun h => by rw [h]⟩
      simp [hσ y, hiff]
    · intro z _ hz
      have hne : y ≠ σ z := fun h => hz (by rw [h, hσ z])
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  ⟨M, hH.mem_unitaryGroup_of_mul_self hM2⟩

theorem unitaryEquiv_swapUnitary_apply [Fintype ι] [Fintype V] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) (Ψ : QState V) (y : V → Bool) :
    (unitaryEquiv (swapUnitary X Y hXY) Ψ).ofLp y = Ψ.ofLp (y ∘ swapRegPerm X Y hXY) := by
  simp only [unitaryEquiv_apply, mulVec, dotProduct, swapUnitary]
  change ∑ x : V → Bool, (if y = x ∘ swapRegPerm X Y hXY then 1 else 0) * Ψ.ofLp x = _
  rw [Finset.sum_eq_single (y ∘ swapRegPerm X Y hXY)]
  · have hcomp : (y ∘ swapRegPerm X Y hXY) ∘ swapRegPerm X Y hXY = y := by
      funext v; exact congrArg y (swapRegPerm_involutive X Y hXY v)
    simp [hcomp]
  · intro x _ hx
    have hne : y ≠ x ∘ swapRegPerm X Y hXY := fun h => hx <| by
      funext v
      have h1 := congrFun h (swapRegPerm X Y hXY v)
      simpa [swapRegPerm_involutive] using h1.symm
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Quantum equality `X ≡_q Y` (`main.tex:460`)**: the subspace of states invariant under
swapping the disjoint registers `X` and `Y`. -/
noncomputable def quantumEq [Fintype ι] [Fintype V] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) : QProp V :=
  LinearMap.ker ((unitaryEquiv (swapUnitary X Y hXY)).toLinearMap - LinearMap.id)

theorem mem_quantumEq_iff [Fintype ι] [Fintype V] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) (Ψ : QState V) :
    Ψ ∈ quantumEq X Y hXY ↔ ∀ y : V → Bool, Ψ.ofLp (y ∘ swapRegPerm X Y hXY) = Ψ.ofLp y := by
  rw [quantumEq, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  change unitaryEquiv (swapUnitary X Y hXY) Ψ = Ψ ↔ _
  constructor
  · intro h y
    have hy := congrArg (fun v => v.ofLp y) h
    rwa [unitaryEquiv_swapUnitary_apply] at hy
  · intro h
    ext y
    rw [unitaryEquiv_swapUnitary_apply]
    exact h y

theorem quantumEq_symm [Fintype ι] [Fintype V] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) :
    quantumEq X Y hXY = quantumEq Y X hXY.symm := by
  ext Ψ
  rw [mem_quantumEq_iff, mem_quantumEq_iff, swapRegPerm_symm_eq X Y hXY]

/-- **Classical equality `X ≡_{cl} Y` (`main.tex:461`)**: the subspace of states whose
computational-basis measurements on `X` and `Y` always yield the same bitstring. -/
noncomputable def classicalEq (X Y : ι ↪ V) : QProp V where
  carrier := {Ψ | ∀ x : V → Bool, x ∘ X ≠ x ∘ Y → Ψ.ofLp x = 0}
  add_mem' {Ψ Φ} hΨ hΦ x hne := by simp [hΨ x hne, hΦ x hne]
  zero_mem' x _ := by simp
  smul_mem' c {Ψ} hΨ x hne := by simp [hΨ x hne]

theorem mem_classicalEq_iff (X Y : ι ↪ V) (Ψ : QState V) :
    Ψ ∈ classicalEq X Y ↔ ∀ x : V → Bool, x ∘ X ≠ x ∘ Y → Ψ.ofLp x = 0 := by
  rfl

/-- Classical equality `X ≡_{cl} Y` holds iff measuring `X` and `Y` in the computational basis
yields differing outcomes with probability `0` (`main.tex:461`). -/
theorem mem_classicalEq_iff_measureProb_eq_zero [Fintype ι] [Fintype V] [DecidableEq V]
    (X Y : ι ↪ V) (Ψ : QState V) :
    Ψ ∈ classicalEq X Y ↔
      measureProb Ψ (Finset.univ.filter fun x : V → Bool => x ∘ X ≠ x ∘ Y) = 0 := by
  rw [mem_classicalEq_iff, measureProb,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => by positivity)]
  constructor
  · intro h x hx
    rw [h x (Finset.mem_filter.mp hx).2, norm_zero, zero_pow two_ne_zero]
  · intro h x hne
    have h0 := h x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Classical equality is the span of computational-basis states agreeing on `X` and `Y`. -/
theorem classicalEq_eq_span_ket [Fintype V] (X Y : ι ↪ V) :
    classicalEq X Y = Submodule.span ℂ {ket x | (x : V → Bool) (_ : x ∘ X = x ∘ Y)} := by
  classical
  apply le_antisymm
  · intro Ψ hΨ
    rw [← sum_smul_ket Ψ]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hxy : x ∘ X = x ∘ Y
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hxy, rfl⟩)
    · rw [hΨ x hxy, zero_smul]
      exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨x, hxy, rfl⟩
    intro y hy
    simp only [ket_apply]
    split_ifs with h
    · exact absurd (h ▸ hxy) hy
    · rfl

/-- Every classically equal state is also quantumly equal (`X ≡_{cl} Y ≤ X ≡_q Y`). -/
theorem classicalEq_le_quantumEq [Fintype ι] [Fintype V] [DecidableEq V] (X Y : ι ↪ V)
    (hXY : Disjoint (Set.range X) (Set.range Y)) :
    classicalEq X Y ≤ quantumEq X Y hXY := by
  intro Ψ hΨ
  rw [mem_quantumEq_iff]
  intro y
  by_cases hxy : y ∘ X = y ∘ Y
  · have hfix : y ∘ swapRegPerm X Y hXY = y := by
      funext v
      by_cases hx : ∃ i, X i = v
      · rcases hx with ⟨i, rfl⟩
        change y (swapRegPerm X Y hXY (X i)) = y (X i)
        rw [swapRegPerm_apply_left]
        exact (congrFun hxy i).symm
      · by_cases hy : ∃ i, Y i = v
        · rcases hy with ⟨i, rfl⟩
          change y (swapRegPerm X Y hXY (Y i)) = y (Y i)
          rw [swapRegPerm_apply_right]
          exact congrFun hxy i
        · change y (swapRegPerm X Y hXY v) = y v
          rw [swapRegPerm_apply_other X Y hXY hx hy]
    rw [hfix]
  · have hxy' : (y ∘ swapRegPerm X Y hXY) ∘ X ≠ (y ∘ swapRegPerm X Y hXY) ∘ Y := by
      intro h
      apply hxy
      funext i
      have h1 := congrFun h i
      change y (swapRegPerm X Y hXY (X i)) = y (swapRegPerm X Y hXY (Y i)) at h1
      rw [swapRegPerm_apply_left, swapRegPerm_apply_right] at h1
      exact h1.symm
    rw [hΨ _ hxy', hΨ _ hxy]

end EqualityPredicates

/-! ### Ghost-Variable Predicates (`separable`, `class`, `uniform`, `main.tex:467-478`) -/

section GhostPredicates

variable {ι V : Type*}

/-- Disjointness of an embedded register `X : ι ↪ V` (in the left summand) from a fresh ghost
register `inr : ι ↪ V ⊕ ι` (in the right summand). -/
theorem disjoint_range_inl_inr (X : ι ↪ V) :
    Disjoint (Set.range (X.trans Function.Embedding.inl))
      (Set.range (Function.Embedding.inr : ι ↪ V ⊕ ι)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  exact Sum.inr_ne_inl hj

/-- Appending an unentangled fresh ghost register in state `φ : QState ι` to `Ψ : QState V`
(`main.tex:469, 476-477`). -/
noncomputable def addGhost [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (Ψ : QState V) (φ : QState ι) : QState (V ⊕ ι) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sumArrowEquivProdArrow V ι Bool).symm
    (prodState Ψ φ)

theorem addGhost_apply [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (Ψ : QState V) (φ : QState ι) (z : V ⊕ ι → Bool) :
    (addGhost Ψ φ).ofLp z = Ψ.ofLp (z ∘ Sum.inl) * φ.ofLp (z ∘ Sum.inr) := by
  rw [addGhost]
  change (prodState Ψ φ).ofLp (z ∘ Sum.inl, z ∘ Sum.inr) = _
  exact prodState_apply Ψ φ (z ∘ Sum.inl, z ∘ Sum.inr)

theorem norm_addGhost [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (Ψ : QState V) (φ : QState ι) :
    ‖addGhost Ψ φ‖ = ‖Ψ‖ * ‖φ‖ := by
  rw [addGhost, LinearIsometryEquiv.norm_map, norm_prodState]

/-- **Separability predicate `separable(X)` (`main.tex:476`)**: `X ≡_q u` for a fresh unentangled
unit-norm ghost `u`. -/
def IsSeparableOn [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) (Ψ : QState V) : Prop :=
  ∃ φ : QState ι, ‖φ‖ = 1 ∧
    addGhost Ψ φ ∈ quantumEq (X.trans Function.Embedding.inl) Function.Embedding.inr
      (disjoint_range_inl_inr X)

/-- **Classicality predicate `class(X)` (`main.tex:477`)**: `X ≡_{cl} u` for a fresh unentangled
unit-norm ghost `u`. -/
def IsClassicalOn [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) (Ψ : QState V) : Prop :=
  ∃ φ : QState ι, ‖φ‖ = 1 ∧
    addGhost Ψ φ ∈ classicalEq (X.trans Function.Embedding.inl) Function.Embedding.inr

/-- Every classical state on `X` is separable on `X`. -/
theorem isClassicalOn_implies_isSeparableOn [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {X : ι ↪ V} {Ψ : QState V} (h : IsClassicalOn X Ψ) : IsSeparableOn X Ψ := by
  obtain ⟨φ, hφ, hcl⟩ := h
  exact ⟨φ, hφ, classicalEq_le_quantumEq _ _ (disjoint_range_inl_inr X) hcl⟩

/-- **Semantic characterization of `separable(X)` (`main.tex:476`)**: a state `Ψ` satisfies
`IsSeparableOn X Ψ` iff there is a unit vector `φ` on `X` such that `Ψ ∈ (X =_q φ)`, i.e. `Ψ`
factors as a product state `φ ⊗ χ` across `(X, V \ X)`. -/
theorem isSeparableOn_iff [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) (Ψ : QState V) :
    IsSeparableOn X Ψ ↔
      ∃ (φ : QState ι) (χ : QState {v : V // ¬∃ i, X i = v}), ‖φ‖ = 1 ∧ Ψ = embedProd X φ χ := by
  let Xl : ι ↪ V ⊕ ι := X.trans Function.Embedding.inl
  let Yr : ι ↪ V ⊕ ι := Function.Embedding.inr
  let hdisj := disjoint_range_inl_inr X
  have hswapL (i : ι) : swapRegPerm Xl Yr hdisj (Sum.inl (X i)) = Sum.inr i :=
    swapRegPerm_apply_left Xl Yr hdisj i
  have hswapR (i : ι) : swapRegPerm Xl Yr hdisj (Sum.inr i) = Sum.inl (X i) :=
    swapRegPerm_apply_right Xl Yr hdisj i
  constructor
  · rintro ⟨φ, hφ, hq⟩
    rw [mem_quantumEq_iff] at hq
    have hne0 : φ ≠ 0 := fun h0 => by simp [h0] at hφ
    have hex : ∃ b₀ : ι → Bool, φ.ofLp b₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne0 (by ext b; exact hall b)
    obtain ⟨b₀, hb₀⟩ := hex
    refine ⟨φ, WithLp.toLp 2 fun r =>
        (φ.ofLp b₀)⁻¹ * Ψ.ofLp ((splitRegEquiv X).symm (b₀, r)), hφ, ?_⟩
    ext x
    rw [embedProd_apply]
    let z : V ⊕ ι → Bool := Sum.elim x b₀
    have hz := hq z
    rw [addGhost_apply, addGhost_apply] at hz
    have h1 : z ∘ Sum.inl = x := by funext v; rfl
    have h2 : z ∘ Sum.inr = b₀ := by funext i; rfl
    have h3 : (z ∘ swapRegPerm Xl Yr hdisj) ∘ Sum.inr = x ∘ X := by
      funext i
      change z (swapRegPerm Xl Yr hdisj (Sum.inr i)) = x (X i)
      rw [hswapR i]
      rfl
    have h4 : (z ∘ swapRegPerm Xl Yr hdisj) ∘ Sum.inl =
        (splitRegEquiv X).symm (b₀, fun v => x v.1) := by
      funext v
      by_cases hx : ∃ i, X i = v
      · rcases hx with ⟨i, rfl⟩
        change z (swapRegPerm Xl Yr hdisj (Sum.inl (X i))) = _
        rw [hswapL i, splitRegEquiv_symm_apply_wire]
        rfl
      · change z (swapRegPerm Xl Yr hdisj (Sum.inl v)) = _
        have hnx : ¬∃ i, Xl i = Sum.inl v := by
          rintro ⟨i, hi⟩
          exact hx ⟨i, Sum.inl.inj hi⟩
        have hny : ¬∃ i, Yr i = Sum.inl v := by
          rintro ⟨i, hi⟩
          exact Sum.inr_ne_inl hi
        rw [swapRegPerm_apply_other Xl Yr hdisj hnx hny,
          splitRegEquiv_symm_apply_of_not X b₀ _ v hx]
        rfl
    rw [h1, h2, h3, h4] at hz
    calc Ψ.ofLp x = (Ψ.ofLp x * φ.ofLp b₀) * (φ.ofLp b₀)⁻¹ := by
          rw [mul_inv_cancel_right₀ hb₀]
      _ = (Ψ.ofLp ((splitRegEquiv X).symm (b₀, fun v => x v.1)) *
            φ.ofLp (x ∘ X)) * (φ.ofLp b₀)⁻¹ := by rw [← hz]
      _ = φ.ofLp (x ∘ X) * ((φ.ofLp b₀)⁻¹ *
            Ψ.ofLp ((splitRegEquiv X).symm (b₀, fun v => x v.1))) := by ring
  · rintro ⟨φ, χ, hφ, rfl⟩
    refine ⟨φ, hφ, ?_⟩
    rw [mem_quantumEq_iff]
    intro z
    rw [addGhost_apply, addGhost_apply, embedProd_apply, embedProd_apply]
    have h1 : ((z ∘ swapRegPerm Xl Yr hdisj) ∘ Sum.inl) ∘ X = z ∘ Sum.inr := by
      funext i
      change z (swapRegPerm Xl Yr hdisj (Sum.inl (X i))) = z (Sum.inr i)
      rw [hswapL i]
    have h2 : (z ∘ swapRegPerm Xl Yr hdisj) ∘ Sum.inr = (z ∘ Sum.inl) ∘ X := by
      funext i
      change z (swapRegPerm Xl Yr hdisj (Sum.inr i)) = z (Sum.inl (X i))
      rw [hswapR i]
    have h3 : (fun v : {v : V // ¬∃ i, X i = v} =>
        ((z ∘ swapRegPerm Xl Yr hdisj) ∘ Sum.inl) v.1) =
        (fun v : {v : V // ¬∃ i, X i = v} => (z ∘ Sum.inl) v.1) := by
      funext ⟨v, hv⟩
      change z (swapRegPerm Xl Yr hdisj (Sum.inl v)) = z (Sum.inl v)
      have hnx : ¬∃ i, Xl i = Sum.inl v := by
        rintro ⟨i, hi⟩
        exact hv ⟨i, Sum.inl.inj hi⟩
      have hny : ¬∃ i, Yr i = Sum.inl v := by
        rintro ⟨i, hi⟩
        exact Sum.inr_ne_inl hi
      rw [swapRegPerm_apply_other Xl Yr hdisj hnx hny]
    rw [h1, h2, h3]
    ring

/-- **Semantic characterization of `class(X)` (`main.tex:477`)**: a nonzero state `Ψ` satisfies
`IsClassicalOn X Ψ` iff `X` is in some computational basis state `|a⟩`, i.e., `Ψ ∈ (X =_q |a⟩)`. -/
theorem isClassicalOn_iff [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    (X : ι ↪ V) {Ψ : QState V} (hΨ : Ψ ≠ 0) :
    IsClassicalOn X Ψ ↔ ∃ a : ι → Bool, Ψ ∈ stateEq X (ket a) := by
  constructor
  · rintro ⟨φ, hφ, hcl⟩
    have hexΨ : ∃ x₀ : V → Bool, Ψ.ofLp x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hΨ (by ext x; exact hall x)
    obtain ⟨x₀, hx₀⟩ := hexΨ
    refine ⟨x₀ ∘ X, ?_⟩
    have hφ_zero : ∀ b : ι → Bool, b ≠ x₀ ∘ X → φ.ofLp b = 0 := by
      intro b hb
      have hz := hcl (Sum.elim x₀ b) (fun h => hb h.symm)
      rw [addGhost_apply] at hz
      exact (mul_eq_zero.mp hz).resolve_left hx₀
    have hφ_ne : φ.ofLp (x₀ ∘ X) ≠ 0 := by
      intro h0
      have hφ0 : φ = 0 := by
        ext b
        by_cases hb : b = x₀ ∘ X
        · rwa [hb]
        · exact hφ_zero b hb
      simp [hφ0] at hφ
    rw [mem_stateEq_iff]
    refine ⟨WithLp.toLp 2 fun r => Ψ.ofLp ((splitRegEquiv X).symm (x₀ ∘ X, r)), ?_⟩
    ext x
    rw [embedProd_apply, ket_apply]
    by_cases hx : x ∘ X = x₀ ∘ X
    · simp only [hx, ↓reduceIte, one_mul]
      have hsplit : (splitRegEquiv X).symm (x₀ ∘ X, fun v => x v.1) = x := by
        rw [← hx]
        exact (splitRegEquiv X).symm_apply_apply x
      change Ψ.ofLp x = Ψ.ofLp ((splitRegEquiv X).symm (x₀ ∘ X, fun v => x v.1))
      rw [hsplit]
    · simp only [hx, ↓reduceIte, zero_mul]
      have hz := hcl (Sum.elim x (x₀ ∘ X)) hx
      rw [addGhost_apply] at hz
      exact (mul_eq_zero.mp hz).resolve_right hφ_ne
  · rintro ⟨a, ha⟩
    rw [mem_stateEq_iff] at ha
    obtain ⟨χ, rfl⟩ := ha
    refine ⟨ket a, norm_ket a, ?_⟩
    intro z hne
    rw [addGhost_apply, embedProd_apply, ket_apply, ket_apply]
    by_cases h1 : (z ∘ Sum.inl) ∘ X = a
    · have h2 : z ∘ Sum.inr ≠ a := fun h => hne (h1.trans h.symm)
      simp [h1, h2]
    · simp [h1]

/-- For any state `Ψ`, `Ψ ∈ (X =_q |a⟩)` implies `IsClassicalOn X Ψ` (without `Ψ ≠ 0`). -/
theorem isClassicalOn_of_mem_stateEq_ket [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {X : ι ↪ V} {Ψ : QState V} (a : ι → Bool) (h : Ψ ∈ stateEq X (ket a)) :
    IsClassicalOn X Ψ := by
  by_cases h0 : Ψ = 0
  · subst h0
    refine ⟨ket a, norm_ket a, ?_⟩
    intro z _
    simp [addGhost_apply]
  · exact (isClassicalOn_iff X h0).mpr ⟨a, h⟩

/-- Embedding of two disjoint equal-sized registers `X, e : ι ↪ V` as a single register
`ι ⊕ ι ↪ V`. -/
def pairEmb (X e : ι ↪ V) (hXe : Disjoint (Set.range X) (Set.range e)) : ι ⊕ ι ↪ V where
  toFun := Sum.elim X e
  inj' := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (X.injective h)
    · exact absurd ⟨j, h.symm⟩ (Set.disjoint_left.mp hXe ⟨i, rfl⟩)
    · exact absurd ⟨i, h⟩ (Set.disjoint_left.mp hXe ⟨j, rfl⟩)
    · exact congrArg Sum.inr (e.injective h)

/-- `pairEmb X e hXe` sends `Sum.inl i` to `X i`. -/
@[simp] theorem pairEmb_inl (X e : ι ↪ V) (hXe : Disjoint (Set.range X) (Set.range e)) (i : ι) :
    pairEmb X e hXe (Sum.inl i) = X i := by rfl

/-- `pairEmb X e hXe` sends `Sum.inr i` to `e i`. -/
@[simp] theorem pairEmb_inr (X e : ι ↪ V) (hXe : Disjoint (Set.range X) (Set.range e)) (i : ι) :
    pairEmb X e hXe (Sum.inr i) = e i := by rfl

/-- The maximally entangled state `∑_i (1 / √m) (|i⟩ ⊗ |i⟩)` indexed by `(ι ⊕ ι) → Bool`
(`main.tex:474`), obtained by reindexing `Cslib.Quantum.maxEntangled (ι → Bool)`. -/
noncomputable def maxEntangledReg (ι : Type*) [Fintype ι] [DecidableEq ι] :
    QState (ι ⊕ ι) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.sumArrowEquivProdArrow ι ι Bool).symm
    (maxEntangled (ι → Bool))

/-- Amplitude evaluation of `maxEntangledReg ι`. -/
theorem maxEntangledReg_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (x : ι ⊕ ι → Bool) :
    (maxEntangledReg ι).ofLp x =
      (maxEntangled (ι → Bool)).ofLp (x ∘ Sum.inl, x ∘ Sum.inr) := by
  simp [maxEntangledReg, LinearIsometryEquiv.piLpCongrLeft_apply]
  rfl

/-- `maxEntangledReg ι` has unit norm. -/
theorem norm_maxEntangledReg (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ‖maxEntangledReg ι‖ = 1 := by
  rw [maxEntangledReg, LinearIsometryEquiv.norm_map, norm_maxEntangled]

/-- **Uniformity predicate `uniform(X)` with entangled ghost `e` (`main.tex:474`)**:
`(X, e) =_q ∑_i (1 / √m) (|i⟩ ⊗ |i⟩)`. -/
noncomputable def uniformWithGhost [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (X e : ι ↪ V) (hXe : Disjoint (Set.range X) (Set.range e)) : QProp V :=
  stateEq (pairEmb X e hXe) (maxEntangledReg ι)

/-- Membership characterization for `uniformWithGhost`. -/
theorem mem_uniformWithGhost_iff [Fintype ι] [DecidableEq ι] [DecidableEq V]
    (X e : ι ↪ V) (hXe : Disjoint (Set.range X) (Set.range e)) (Ψ : QState V) :
    Ψ ∈ uniformWithGhost X e hXe ↔ Ψ ∈ stateEq (pairEmb X e hXe) (maxEntangledReg ι) := Iff.rfl

/-- Measuring register `X` of any unit state satisfying `uniform(X)` (`(X, e) =_q |Φ_m⟩`) yields
the exact uniform distribution on `ι → Bool` (`main.tex:474`). -/
theorem uniformWithGhost_measure_eq_uniform [Fintype ι] [DecidableEq ι] [Fintype V]
    [DecidableEq V] (X e : ι ↪ V) (hXe : Disjoint (Set.range X) (Set.range e))
    {Ψ : QState V} (hΨ : ‖Ψ‖ = 1) (hu : Ψ ∈ uniformWithGhost X e hXe) :
    (measure (splitState X Ψ) (by rw [LinearIsometryEquiv.norm_map, hΨ])).map Prod.fst =
      Cslib.Probability.PMF.uniformOfFintype (ι → Bool) := by
  classical
  rw [uniformWithGhost, mem_stateEq_iff] at hu
  obtain ⟨χ, hχeq⟩ := hu
  have hχnorm : ‖χ‖ = 1 := by
    have h1 := norm_embedProd (pairEmb X e hXe) (maxEntangledReg ι) χ
    rw [← hχeq, hΨ, norm_maxEntangledReg, one_mul] at h1
    exact h1.symm
  ext b
  rw [measure_map_fst_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
  have hcond : ‖condState b (splitState X Ψ)‖ ^ 2 = (Fintype.card (ι → Bool) : ℝ)⁻¹ := by
    rw [EuclideanSpace.norm_sq_eq]
    let emb : ({v : V // ¬∃ j, pairEmb X e hXe j = v} → Bool) ↪
        ({v : V // ¬∃ i, X i = v} → Bool) :=
      { toFun := fun s ⟨v, hv⟩ =>
          if he : ∃ i, e i = v then b he.choose
          else s ⟨v, fun ⟨j, hj⟩ => match j, hj with
            | Sum.inl i, hi => hv ⟨i, hi⟩
            | Sum.inr i, hi => he ⟨i, hi⟩⟩
        inj' := by
          intro s₁ s₂ hs
          funext ⟨v, hv⟩
          have hvX : ¬∃ i, X i = v := fun ⟨i, hi⟩ => hv ⟨Sum.inl i, hi⟩
          have hve : ¬∃ i, e i = v := fun ⟨i, hi⟩ => hv ⟨Sum.inr i, hi⟩
          have h1 := congrFun hs ⟨v, hvX⟩
          simpa [hve] using h1 }
    have hzero : ∀ r : {v : V // ¬∃ i, X i = v} → Bool,
        r ∉ Set.range emb →
        ‖(condState b (splitState X Ψ)).ofLp r‖ ^ 2 = 0 := by
      intro r hr
      have hne : (fun i => r ⟨e i, fun ⟨j, hj⟩ =>
            Set.disjoint_left.mp hXe ⟨j, hj⟩ ⟨i, rfl⟩⟩) ≠ b := by
        intro heq
        apply hr
        refine ⟨fun ⟨v, hv⟩ => r ⟨v, fun ⟨i, hi⟩ => hv ⟨Sum.inl i, hi⟩⟩, ?_⟩
        funext ⟨v, hv⟩
        change (if he : ∃ i, e i = v then b he.choose
          else r ⟨v, fun ⟨i, hi⟩ => hv ⟨i, hi⟩⟩) = r ⟨v, hv⟩
        by_cases he : ∃ i, e i = v
        · simp only [he, ↓reduceDIte]
          have h1 := congrFun heq he.choose
          rw [← h1]
          congr 1
          exact Subtype.ext he.choose_spec
        · simp only [he, ↓reduceDIte]
      rw [condState_apply, splitState_apply, hχeq, embedProd_apply]
      have hmax : (maxEntangledReg ι).ofLp
          ((splitRegEquiv X).symm (b, r) ∘ pairEmb X e hXe) = 0 := by
        change (maxEntangled (ι → Bool)).ofLp
          ((splitRegEquiv X).symm (b, r) ∘ X, (splitRegEquiv X).symm (b, r) ∘ e) = 0
        rw [maxEntangled_apply_of_ne]
        intro hEq
        apply hne
        funext i
        have h1 := congrFun hEq i
        dsimp only [Function.comp_apply] at h1
        rw [splitRegEquiv_symm_apply_wire] at h1
        rw [splitRegEquiv_symm_apply_of_not X b r (e i)] at h1
        exact h1.symm
      rw [hmax, zero_mul, norm_zero, zero_pow two_ne_zero]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
      (fun r _ hr => hzero r (by simpa using hr)), Finset.sum_map]
    have hterm (s : {v : V // ¬∃ j, pairEmb X e hXe j = v} → Bool) :
        ‖(condState b (splitState X Ψ)).ofLp (emb s)‖ ^ 2 =
          (Fintype.card (ι → Bool) : ℝ)⁻¹ * ‖χ.ofLp s‖ ^ 2 := by
      rw [condState_apply, splitState_apply, hχeq, embedProd_apply]
      have hX_eq : (splitRegEquiv X).symm (b, emb s) ∘ X = b := by
        funext i; exact splitRegEquiv_symm_apply_wire X b (emb s) i
      have he_eq : (splitRegEquiv X).symm (b, emb s) ∘ e = b := by
        funext i
        have hnv : ¬∃ j, X j = e i := fun ⟨j, hj⟩ =>
          Set.disjoint_left.mp hXe ⟨j, hj⟩ ⟨i, rfl⟩
        change (splitRegEquiv X).symm (b, emb s) (e i) = b i
        rw [splitRegEquiv_symm_apply_of_not X b (emb s) (e i) hnv]
        have he' : ∃ j, e j = e i := ⟨i, rfl⟩
        change (if he : ∃ j, e j = e i then b he.choose else _) = b i
        simp only [he', ↓reduceDIte]
        rw [e.injective he'.choose_spec]
      have hs_eq : (fun v : {v : V // ¬∃ j, pairEmb X e hXe j = v} =>
          (splitRegEquiv X).symm (b, emb s) v.1) = s := by
        funext ⟨v, hv⟩
        have hvX : ¬∃ i, X i = v := fun ⟨i, hi⟩ => hv ⟨Sum.inl i, hi⟩
        have hve : ¬∃ i, e i = v := fun ⟨i, hi⟩ => hv ⟨Sum.inr i, hi⟩
        rw [splitRegEquiv_symm_apply_of_not X b (emb s) v hvX]
        change (if he : ∃ i, e i = v then b he.choose else s ⟨v, _⟩) = s ⟨v, hv⟩
        simp [hve]
      have hmax : (maxEntangledReg ι).ofLp
          ((splitRegEquiv X).symm (b, emb s) ∘ pairEmb X e hXe) =
          (((Real.sqrt (Fintype.card (ι → Bool)))⁻¹ : ℝ) : ℂ) := by
        change (maxEntangled (ι → Bool)).ofLp
          ((splitRegEquiv X).symm (b, emb s) ∘ X, (splitRegEquiv X).symm (b, emb s) ∘ e) = _
        rw [hX_eq, he_eq, maxEntangled_apply_self]
      rw [hmax, hs_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (Nat.cast_nonneg _)]
    simp only [hterm, ← Finset.mul_sum, ← EuclideanSpace.norm_sq_eq, hχnorm, one_pow, mul_one]
  rw [hcond, ENNReal.ofReal_inv_of_pos (by positivity)]
  simp

end GhostPredicates

/-! ### Single-Qubit Register Embeddings and Non-Vacuity Witnesses -/

/-- Embedding a single qubit `v : V` as a `Unit`-indexed register `Unit ↪ V`. -/
def singleEmb {V : Type*} (v : V) : Unit ↪ V where
  toFun _ := v
  inj' _ _ _ := rfl

@[simp] theorem singleEmb_apply {V : Type*} (v : V) (u : Unit) :
    singleEmb v u = v := by
  rfl

/-- Distinct qubits `u ≠ v` have disjoint `singleEmb` ranges. -/
theorem disjoint_range_singleEmb {V : Type*} {u v : V} (h : u ≠ v) :
    Disjoint (Set.range (singleEmb u)) (Set.range (singleEmb v)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨_, rfl⟩ ⟨_, hvu⟩
  exact h hvu.symm

/-- Joint non-vacuity and sharpness witness for `QProp`, `classicalEq`, `quantumEq`,
`IsSeparableOn`, and `IsClassicalOn` on 2-qubit systems:
1. `|01⟩` is classical (hence separable) on qubit 0;
2. `|+⟩ ⊗ |0⟩` is separable on qubit 0, yet not classical;
3. `|β₀₀⟩` is neither separable nor classical on qubit 0, yet satisfies `q0 ≡_{cl} q1`;
4. `(|01⟩ + |10⟩)/√2` lies in `quantumEq` (`q0 ≡_q q1`) but not in `classicalEq`
   (`q0 ≡_{cl} q1`). -/
theorem quantum_logic_witnesses :
    let q0 : Unit ↪ Fin 2 := singleEmb 0
    let q1 : Unit ↪ Fin 2 := singleEmb 1
    let hdisj : Disjoint (Set.range q0) (Set.range q1) :=
      disjoint_range_singleEmb (by decide : (0 : Fin 2) ≠ 1)
    let toQ2 : EuclideanSpace ℂ (Bool × Bool) → QState (Fin 2) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (finTwoArrowEquiv Bool).symm
    IsClassicalOn q0 (toQ2 (prodState ket0 ket1)) ∧
      (IsSeparableOn q0 (toQ2 (prodState ketPlus ket0)) ∧
        ¬ IsClassicalOn q0 (toQ2 (prodState ketPlus ket0))) ∧
      (¬ IsSeparableOn q0 (toQ2 bell00) ∧ toQ2 bell00 ∈ classicalEq q0 q1) ∧
      (toQ2 ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))) ∈
          quantumEq q0 q1 hdisj ∧
        toQ2 ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))) ∉
          classicalEq q0 q1) := by
  intro q0 q1 hdisj toQ2
  have h1ne0 : ¬∃ i : Unit, q0 i = 1 := by
    rintro ⟨_, h⟩
    simp only [q0, singleEmb_apply] at h
    exact absurd h (by decide)
  have h1 : IsClassicalOn q0 (toQ2 (prodState ket0 ket1)) := by
    refine isClassicalOn_of_mem_stateEq_ket (fun _ => false) ?_
    rw [mem_stateEq_iff]
    refine ⟨WithLp.toLp 2 fun r => ket1.ofLp (r ⟨1, h1ne0⟩), ?_⟩
    ext x
    rw [embedProd_apply]
    change (prodState ket0 ket1).ofLp (x 0, x 1) = (ket (fun _ : Unit => false)).ofLp (x ∘ q0) * _
    rw [prodState_apply]
    have heq : ((x ∘ q0) = fun _ : Unit => false) ↔ x 0 = false := by
      constructor
      · intro h
        have h' := congrFun h ()
        simpa [q0] using h'
      · intro h
        funext _
        simpa [q0] using h
    simp [ket_apply, heq]
  have h2a : IsSeparableOn q0 (toQ2 (prodState ketPlus ket0)) := by
    rw [isSeparableOn_iff]
    let φ : QState Unit :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.funUnique Unit Bool).symm ketPlus
    refine ⟨φ, WithLp.toLp 2 fun r => ket0.ofLp (r ⟨1, h1ne0⟩),
      by rw [LinearIsometryEquiv.norm_map, norm_ketPlus], ?_⟩
    ext x
    rw [embedProd_apply]
    change (prodState ketPlus ket0).ofLp (x 0, x 1) =
      ketPlus.ofLp ((x ∘ q0) ()) * ket0.ofLp (x 1)
    simp [q0]
  have h2b : ¬ IsClassicalOn q0 (toQ2 (prodState ketPlus ket0)) := by
    intro hcl
    have hne : toQ2 (prodState ketPlus ket0) ≠ 0 := by
      intro h0
      have hv := congrArg (fun v => v.ofLp (fun _ => false)) h0
      change (prodState ketPlus ket0).ofLp (false, false) = 0 at hv
      simp only [prodState_apply, ketPlus_apply, ket0_apply, ↓reduceIte, mul_one] at hv
      exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Complex.ofReal_eq_zero.mp hv)
    obtain ⟨a, ha⟩ := (isClassicalOn_iff q0 hne).mp hcl
    rw [mem_stateEq_iff] at ha
    obtain ⟨χ, hχ⟩ := ha
    have hv0 := congrArg (fun v => v.ofLp (fun _ => false)) hχ
    have hv1 := congrArg (fun v => v.ofLp (fun i => if i = 0 then true else false)) hχ
    change (prodState ketPlus ket0).ofLp (false, false) = _ at hv0
    change (prodState ketPlus ket0).ofLp (true, false) = _ at hv1
    rw [embedProd_apply, ket_apply] at hv0 hv1
    cases ha0 : a ()
    · have hne1 : ((fun i : Fin 2 => if i = 0 then true else false) ∘ q0) ≠ a := by
        intro h
        have h' := congrFun h ()
        simp only [Function.comp_apply, q0, singleEmb_apply, ↓reduceIte, ha0] at h'
        exact Bool.noConfusion h'
      simp only [hne1, ↓reduceIte, zero_mul, prodState_apply, ketPlus_apply, ket0_apply,
        mul_one] at hv1
      exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Complex.ofReal_eq_zero.mp hv1)
    · have hne0 : ((fun _ : Fin 2 => false) ∘ q0) ≠ a := by
        intro h
        have h' := congrFun h ()
        simp only [Function.comp_apply, ha0] at h'
        exact Bool.noConfusion h'
      simp only [hne0, ↓reduceIte, zero_mul, prodState_apply, ketPlus_apply, ket0_apply,
        mul_one] at hv0
      exact inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)) (Complex.ofReal_eq_zero.mp hv0)
  have h3a : ¬ IsSeparableOn q0 (toQ2 bell00) := by
    intro hsep
    rw [isSeparableOn_iff] at hsep
    obtain ⟨φ, χ, _, hEq⟩ := hsep
    let φ1 : EuclideanSpace ℂ Bool :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.funUnique Unit Bool) φ
    let χ1 : EuclideanSpace ℂ Bool := WithLp.toLp 2 fun b => χ.ofLp (fun _ => b)
    apply bell00_not_separable φ1 χ1
    ext ⟨a, b⟩
    have hx := congrArg (fun v => v.ofLp (fun i : Fin 2 => if i = 0 then a else b)) hEq
    change bell00.ofLp (a, b) = (embedProd q0 φ χ).ofLp (fun i : Fin 2 => if i = 0 then a else b)
      at hx
    rw [hx, embedProd_apply, prodState_apply]
    have hφeq : φ1.ofLp a = φ.ofLp ((fun i : Fin 2 => if i = 0 then a else b) ∘ q0) :=
      congrArg φ.ofLp (funext fun _ => by simp [q0])
    have hχeq : χ1.ofLp b = χ.ofLp (fun v => if v.1 = 0 then a else b) := by
      refine congrArg χ.ofLp (funext fun ⟨v, hv⟩ => ?_)
      have hv0 : v ≠ 0 := fun h0 => hv ⟨(), by simp [q0, h0]⟩
      simp [hv0]
    rw [hφeq, hχeq]
  have h3b : toQ2 bell00 ∈ classicalEq q0 q1 := by
    intro x hne
    change bell00.ofLp (x 0, x 1) = 0
    have h01 : x 0 ≠ x 1 := fun h => hne (funext fun _ => by simp [q0, q1, h])
    simp [bell00_apply, h01]
  have h4a : toQ2 ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))) ∈
      quantumEq q0 q1 hdisj := by
    rw [mem_quantumEq_iff]
    intro y
    change ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))).ofLp
        ((y ∘ swapRegPerm q0 q1 hdisj) 0, (y ∘ swapRegPerm q0 q1 hdisj) 1) =
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))).ofLp (y 0, y 1)
    have h0 : swapRegPerm q0 q1 hdisj 0 = 1 := by
      simpa [q0, q1] using swapRegPerm_apply_left q0 q1 hdisj ()
    have h1' : swapRegPerm q0 q1 hdisj 1 = 0 := by
      simpa [q0, q1] using swapRegPerm_apply_right q0 q1 hdisj ()
    simp only [Function.comp_apply, h0, h1']
    cases y 0 <;> cases y 1 <;> simp
  have h4b : toQ2 ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))) ∉
      classicalEq q0 q1 := by
    intro hcl
    have hne : ((fun i : Fin 2 => if i = 0 then false else true) ∘ q0) ≠
        ((fun i : Fin 2 => if i = 0 then false else true) ∘ q1) := by
      intro h
      have h' := congrFun h ()
      simp only [Function.comp_apply, q0, q1, singleEmb_apply, ↓reduceIte] at h'
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte] at h'
      exact Bool.noConfusion h'
    have hz := hcl (fun i : Fin 2 => if i = 0 then false else true) hne
    change ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket (false, true) + ket (true, false))).ofLp
        (false, true) = 0 at hz
    simp at hz
  exact ⟨h1, ⟨h2a, h2b⟩, ⟨h3a, h3b⟩, ⟨h4a, h4b⟩⟩

end Papers.arxiv_2012_02154
