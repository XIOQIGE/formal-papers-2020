module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Skutin, "Maximal Lie subalgebras
   of locally nilpotent derivations", arXiv:2002.02745v1, https://arxiv.org/abs/2002.02745, DOI:
   https://doi.org/10.1070/SM9360. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.AffineSurfaceFibration.LocallyNilpotent
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Locally Nilpotent Operator Sets, Derivation Conjugation, and Maximal LND Lie Subalgebras

Foundational theory of locally nilpotent linear operators and locally nilpotent sets of operators
and derivations, König's linear-span closure for locally nilpotent sets, commutator extension
lemmas, cross-algebra conjugation of derivations as Lie algebra equivalences, and maximal Lie
subalgebras of locally nilpotent derivations for A. Skutin,
*Maximal Lie subalgebras of locally nilpotent derivations* (`arXiv:2002.02745v1`, Sections 1–2).

## Main declarations

- `Module.End.seqProd`, `Module.End.IsLocallyNilpotent`, `Module.End.IsLocallyNilpotentSet`,
  `Module.End.setKer`, `Module.End.mem_setKer_iff`.
- `Module.End.IsLocallyNilpotentSet.exists_notMem_and_mapsTo`,
  `Module.End.IsLocallyNilpotentSet.insert_of_commutator_mem`,
  `Module.End.IsLocallyNilpotentSet.union_singleton_of_commutator_mem`,
  `Module.End.IsLocallyNilpotentSet.union_of_finite_commutator_subset`,
  `Module.End.isLocallyNilpotentSet_span_iff`,
  `Module.End.isLocallyNilpotentSet_of_finite_commute`.
- `Derivation.isLocallyNilpotent_toLinearMap_iff`, `Derivation.IsLocallyNilpotentSet`,
  `Derivation.isLocallyNilpotentSet_iff_seq`, `Derivation.isLocallyNilpotentSet_span_iff`,
  `Derivation.IsLocallyNilpotentSet.exists_notMem_and_mapsTo`,
  `Derivation.IsLocallyNilpotentSet.insert_of_lie_mem`,
  `Derivation.IsLocallyNilpotentSet.union_singleton_of_lie_mem`,
  `Derivation.IsLocallyNilpotentSet.union_of_finite_lie_mem`,
  `Derivation.IsLocallyNilpotentSet.union_range_of_lie_mem`.
- `Derivation.conjAlgEquivOfEquiv`, `Derivation.conjLieEquiv`,
  `Derivation.isLocallyNilpotent_conjAlgEquivOfEquiv_iff`,
  `Derivation.isLocallyNilpotentSet_image_conjAlgEquivOfEquiv_iff`.
- `LieSubalgebra.IsLND`, `LieSubalgebra.exists_le_maximal_isLND`,
  `LieSubalgebra.AreAlgConj`, `LieSubalgebra.AreAlgConj.maximal_isLND_iff`.

## Source correspondence

- Section 1 (`main.tex`, lines 64–80, 94–116):
  Lie subalgebras of $\mathrm{LND}(B)$, maximality under inclusion, and algebraic conjugacy via
  `LieSubalgebra.IsLND`, `LieSubalgebra.exists_le_maximal_isLND`, `Derivation.conjLieEquiv`,
  `LieSubalgebra.AreAlgConj`, and `LieSubalgebra.AreAlgConj.maximal_isLND_iff`.
- Section 2 notation (`main.tex`, line 127): common kernel $\ker S = \bigcap_{A \in S} \ker A$ of
  a set of linear operators via `Module.End.setKer` and `Module.End.mem_setKer_iff`.
- Definition 1 (`main.tex`, lines 135–137): locally nilpotent linear operators via
  `Module.End.IsLocallyNilpotent` and `Module.End.isLocallyNilpotent_iff_exists_nat`.
- Definition 2 (`main.tex`, lines 139–143, 165): locally nilpotent sets of linear operators and of
  derivations via `Module.End.seqProd`, `Module.End.IsLocallyNilpotentSet`,
  `Derivation.isLocallyNilpotent_toLinearMap_iff`, `Derivation.IsLocallyNilpotentSet`, and
  `Module.End.isLocallyNilpotentSet_span_iff` / `Derivation.isLocallyNilpotentSet_span_iff`.
- Lemma 1 (`main.tex`, lines 145–152, 165): invariant-modulo-$U$ vectors outside proper subspaces
  via `Module.End.IsLocallyNilpotentSet.exists_notMem_and_mapsTo` and
  `Derivation.IsLocallyNilpotentSet.exists_notMem_and_mapsTo`.
- Lemma 2 (`main.tex`, lines 154–163, 165): adjoining a single locally nilpotent operator or
  derivation normalizing $T$ in commutator/Lie sense via
  `Module.End.IsLocallyNilpotentSet.insert_of_commutator_mem`,
  `Module.End.IsLocallyNilpotentSet.union_singleton_of_commutator_mem`,
  `Derivation.IsLocallyNilpotentSet.insert_of_lie_mem`, and
  `Derivation.IsLocallyNilpotentSet.union_singleton_of_lie_mem`.
- Lemma 4 (`main.tex`, lines 177–185): adjoining finitely many locally nilpotent operators or
  derivations whose mutual brackets land in $S$ via
  `Module.End.IsLocallyNilpotentSet.union_of_finite_commutator_subset`,
  `Module.End.isLocallyNilpotentSet_of_finite_commute`,
  `Derivation.IsLocallyNilpotentSet.union_of_finite_lie_mem`, and
  `Derivation.IsLocallyNilpotentSet.union_range_of_lie_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2002_02745

/-! ### 1. Locally nilpotent linear operators and operator sets -/

namespace Module.End

section Semiring
variable {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- Prefix operator product $A_{k-1} \cdots A_0$ of the first `k` operators in a sequence
`A : ℕ → Module.End R V`, matching $A_k \cdots A_1$ under 1-based indexing. -/
@[expose] def seqProd (A : ℕ → Module.End R V) : ℕ → Module.End R V
  | 0 => 1
  | k + 1 => A k * seqProd A k

@[simp, grind =] theorem seqProd_zero (A : ℕ → Module.End R V) : seqProd A 0 = 1 := rfl
@[simp, grind =] theorem seqProd_succ (A : ℕ → Module.End R V) (k : ℕ) :
    seqProd A (k + 1) = A k * seqProd A k := rfl

/-- Evaluating `Module.End.seqProd` at `0` acts as the identity on `V`. -/
theorem seqProd_apply_zero (A : ℕ → Module.End R V) (v : V) : seqProd A 0 v = v := rfl

/-- Evaluating `Module.End.seqProd` at `k + 1` applies `A k` after `seqProd A k`. -/
theorem seqProd_apply_succ (A : ℕ → Module.End R V) (k : ℕ) (v : V) :
    seqProd A (k + 1) v = A k (seqProd A k v) := rfl

private theorem seqProd_congr {A B : ℕ → Module.End R V} {k : ℕ}
    (h : ∀ i < k, A i = B i) : seqProd A k = seqProd B k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [seqProd_succ, seqProd_succ, h k (Nat.lt_succ_self k),
      ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)]

/-- Addition law for `Module.End.seqProd`: the `(m + k)`-prefix product factors as the `k`-prefix
product of the `m`-shifted sequence composed with `seqProd A m`. -/
theorem seqProd_add (A : ℕ → Module.End R V) (m k : ℕ) :
    seqProd A (m + k) = seqProd (fun i ↦ A (m + i)) k * seqProd A m := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, seqProd_succ, ih, seqProd_succ, mul_assoc]

/-- Once `seqProd A m v = 0`, all longer prefix products `seqProd A k v` (`m ≤ k`) vanish. -/
theorem seqProd_eq_zero_of_le {A : ℕ → Module.End R V} {m k : ℕ} {v : V}
    (hmk : m ≤ k) (hm : seqProd A m v = 0) : seqProd A k v = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [seqProd_add, mul_apply_eq_comp, hm, map_zero]

/-- On a constant sequence `fun _ ↦ B`, `Module.End.seqProd` equals the operator power `B ^ k`. -/
theorem seqProd_const (B : Module.End R V) (k : ℕ) : seqProd (fun _ ↦ B) k = B ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [seqProd_succ, ih, pow_succ']

/-- A linear endomorphism `A` of an `R`-module `V` is locally nilpotent if every vector `v : V` is
annihilated by some positive power `A ^ k`. -/
@[expose] def IsLocallyNilpotent (A : Module.End R V) : Prop :=
  ∀ v : V, ∃ k > 0, (A ^ k) v = 0

theorem isLocallyNilpotent_def (A : Module.End R V) :
    IsLocallyNilpotent A = (∀ v : V, ∃ k > 0, (A ^ k) v = 0) := rfl
@[grind =] theorem isLocallyNilpotent_iff (A : Module.End R V) :
    IsLocallyNilpotent A ↔ ∀ v : V, ∃ k > 0, (A ^ k) v = 0 := Iff.rfl

/-- Removing the positivity constraint `k > 0` yields an equivalent characterization of
`Module.End.IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_iff_exists_nat (A : Module.End R V) :
    IsLocallyNilpotent A ↔ ∀ v : V, ∃ k : ℕ, (A ^ k) v = 0 := by
  refine ⟨fun h v ↦ let ⟨k, _, hk⟩ := h v; ⟨k, hk⟩, fun h v ↦ ?_⟩
  obtain ⟨k, hk⟩ := h v
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [pow_zero, one_apply_eq_self] at hk
    exact ⟨1, Nat.zero_lt_one, by simp [hk]⟩
  · exact ⟨k, hkpos, hk⟩

/-- The zero endomorphism is locally nilpotent. -/
@[simp]
theorem isLocallyNilpotent_zero : IsLocallyNilpotent (0 : Module.End R V) :=
  fun _ ↦ ⟨1, Nat.zero_lt_one, by simp⟩

/-- A set `T` of linear endomorphisms of `V` is locally nilpotent if for every sequence
`A : ℕ → Module.End R V` in `T` and every `v : V`, some positive prefix product `seqProd A k`
annihilates `v`. -/
@[expose] def IsLocallyNilpotentSet (T : Set (Module.End R V)) : Prop :=
  ∀ A : ℕ → Module.End R V, (∀ i : ℕ, A i ∈ T) → ∀ v : V, ∃ k > 0, seqProd A k v = 0

theorem isLocallyNilpotentSet_def (T : Set (Module.End R V)) :
    IsLocallyNilpotentSet T =
      (∀ A : ℕ → Module.End R V, (∀ i : ℕ, A i ∈ T) → ∀ v : V, ∃ k > 0, seqProd A k v = 0) := rfl

@[grind =] theorem isLocallyNilpotentSet_iff (T : Set (Module.End R V)) :
    IsLocallyNilpotentSet T ↔
      ∀ A : ℕ → Module.End R V, (∀ i : ℕ, A i ∈ T) → ∀ v : V, ∃ k > 0, seqProd A k v = 0 :=
  Iff.rfl

/-- Removing `k > 0` gives an equivalent characterization of `Module.End.IsLocallyNilpotentSet`. -/
theorem isLocallyNilpotentSet_iff_exists_nat (T : Set (Module.End R V)) :
    IsLocallyNilpotentSet T ↔
      ∀ A : ℕ → Module.End R V, (∀ i : ℕ, A i ∈ T) → ∀ v : V, ∃ k : ℕ, seqProd A k v = 0 := by
  refine ⟨fun h A hA v ↦ let ⟨k, _, hk⟩ := h A hA v; ⟨k, hk⟩, fun h A hA v ↦ ?_⟩
  obtain ⟨k, hk⟩ := h A hA v
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · rw [seqProd_apply_zero] at hk
    exact ⟨1, Nat.zero_lt_one, by simp [hk]⟩
  · exact ⟨k, hkpos, hk⟩

/-- The empty set of linear endomorphisms is locally nilpotent. -/
@[simp] theorem isLocallyNilpotentSet_empty : IsLocallyNilpotentSet (∅ : Set (Module.End R V)) :=
  fun _ hA ↦ False.elim (hA 0)

/-- Any subset of a locally nilpotent set of endomorphisms is locally nilpotent. -/
theorem IsLocallyNilpotentSet.mono {S T : Set (Module.End R V)} (hST : S ⊆ T)
    (hT : IsLocallyNilpotentSet T) : IsLocallyNilpotentSet S :=
  fun A hA ↦ hT A fun i ↦ hST (hA i)

/-- A singleton `{A}` is a locally nilpotent set if and only if `A` is locally nilpotent. -/
@[simp] theorem isLocallyNilpotentSet_singleton_iff {A : Module.End R V} :
    IsLocallyNilpotentSet {A} ↔ IsLocallyNilpotent A := by
  refine ⟨fun h v ↦ ?_, fun h B hB v ↦ ?_⟩
  · obtain ⟨k, hk, hkv⟩ := h (fun _ ↦ A) (fun _ ↦ Set.mem_singleton A) v
    rw [seqProd_const] at hkv
    exact ⟨k, hk, hkv⟩
  · obtain ⟨k, hk, hkv⟩ := h v
    refine ⟨k, hk, ?_⟩
    rw [seqProd_congr (B := fun _ ↦ A) (fun i _ ↦ Set.mem_singleton_iff.mp (hB i)), seqProd_const]
    exact hkv

/-- Every element of a locally nilpotent set of endomorphisms is locally nilpotent. -/
theorem IsLocallyNilpotentSet.isLocallyNilpotent {T : Set (Module.End R V)}
    {A : Module.End R V} (hA : A ∈ T) (hT : IsLocallyNilpotentSet T) :
    IsLocallyNilpotent A :=
  isLocallyNilpotentSet_singleton_iff.mp (hT.mono (Set.singleton_subset_iff.mpr hA))

/-- Inserting `0` into an operator set preserves local nilpotency in both directions. -/
theorem IsLocallyNilpotentSet.insert_zero {T : Set (Module.End R V)} :
    IsLocallyNilpotentSet (insert 0 T) ↔ IsLocallyNilpotentSet T := by
  refine ⟨fun h ↦ h.mono (Set.subset_insert 0 T), fun hT A hA v ↦ ?_⟩
  by_cases h0 : ∃ i : ℕ, A i = 0
  · obtain ⟨i, hi⟩ := h0
    exact ⟨i + 1, Nat.succ_pos i, by rw [seqProd_apply_succ, hi, LinearMap.zero_apply]⟩
  · push Not at h0
    exact hT A (fun i ↦ (Set.mem_insert_iff.mp (hA i)).resolve_left (h0 i)) v

/-- The joint kernel $\ker T = \bigcap_{A \in T} \ker A$ of a set `T` of linear endomorphisms. -/
@[expose] def setKer (T : Set (Module.End R V)) : Submodule R V :=
  ⨅ A ∈ T, LinearMap.ker A

theorem setKer_def (T : Set (Module.End R V)) : setKer T = ⨅ A ∈ T, LinearMap.ker A := rfl
@[simp, grind =] theorem mem_setKer_iff {T : Set (Module.End R V)} {v : V} :
    v ∈ setKer T ↔ ∀ A ∈ T, A v = 0 := by simp [setKer]

/-- For any locally nilpotent set `T` of endomorphisms of `V` and any proper submodule `U ≠ ⊤`,
there exists `v ∉ U` mapped into `U` by every operator in `T`. -/
theorem IsLocallyNilpotentSet.exists_notMem_and_mapsTo {T : Set (Module.End R V)}
    (hT : IsLocallyNilpotentSet T) {U : Submodule R V} (hU : U ≠ ⊤) :
    ∃ v ∉ U, ∀ A ∈ T, A v ∈ U := by
  by_contra h_contra
  push Not at h_contra
  have hv₀_ex : ∃ v₀ : V, v₀ ∉ U := by
    by_contra hall
    push Not at hall
    exact hU (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  let step : {w : V // w ∉ U} → {B : Module.End R V // B ∈ T} × {w : V // w ∉ U} := fun w ↦
    let h := h_contra w.1 w.2
    ⟨⟨h.choose, h.choose_spec.1⟩, ⟨h.choose w.1, h.choose_spec.2⟩⟩
  let orbit : ℕ → {w : V // w ∉ U} := fun k ↦ Nat.rec ⟨v₀, hv₀⟩ (fun _ w ↦ (step w).2) k
  let A : ℕ → Module.End R V := fun i ↦ (step (orbit i)).1.1
  have hA : ∀ i : ℕ, A i ∈ T := fun i ↦ (step (orbit i)).1.2
  have horbit : ∀ k : ℕ, (orbit k).1 = seqProd A k v₀ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg (A k) ih
  obtain ⟨k, _, hk⟩ := hT A hA v₀
  rw [← horbit k] at hk
  exact (orbit k).2 (hk ▸ U.zero_mem)

end Semiring

section CommSemiring
variable {R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

private theorem seqProd_mem_span_of_forall_mem_span {F : ℕ → Finset (Module.End R V)}
    (hF_ne : ∀ i : ℕ, (F i).Nonempty) {L : ℕ → Module.End R V}
    (hL : ∀ i : ℕ, L i ∈ Submodule.span R (F i : Set (Module.End R V))) (v : V) (N : ℕ) :
    seqProd L N v ∈ Submodule.span R
      {w : V | ∃ B : ℕ → Module.End R V, (∀ i : ℕ, B i ∈ F i) ∧ seqProd B N v = w} := by
  classical
  induction N with
  | zero =>
    exact Submodule.subset_span ⟨fun i ↦ (hF_ne i).choose,
      fun i ↦ (hF_ne i).choose_spec, rfl⟩
  | succ N ih =>
    let M : Submodule R V := Submodule.span R
      {w : V | ∃ B : ℕ → Module.End R V, (∀ i : ℕ, B i ∈ F i) ∧ seqProd B (N + 1) v = w}
    have hbM : ∀ b ∈ F N, b (seqProd L N v) ∈ M := by
      intro b hb
      have hle : Submodule.span R
          {w : V | ∃ B : ℕ → Module.End R V, (∀ i : ℕ, B i ∈ F i) ∧ seqProd B N v = w} ≤
          M.comap b := by
        rw [Submodule.span_le]
        rintro _ ⟨B, hB, rfl⟩
        refine Submodule.subset_span ⟨Function.update B N b, fun i ↦ ?_, ?_⟩
        · by_cases hi : i = N
          · subst hi; simp [hb]
          · simp [hi, hB i]
        · change seqProd (Function.update B N b) (N + 1) v = b (seqProd B N v)
          rw [seqProd_apply_succ, Function.update_self,
            seqProd_congr fun j hj ↦ Function.update_of_ne (Nat.ne_of_lt hj) b B]
      exact hle ih
    have hL_le : Submodule.span R (F N : Set (Module.End R V)) ≤
        M.comap (LinearMap.applyₗ (seqProd L N v)) := by
      rw [Submodule.span_le]
      intro b hb
      exact hbM b hb
    exact hL_le (hL N)

/-- König's span-closure theorem for locally nilpotent operator sets: the `R`-linear span of `T`
is locally nilpotent if and only if `T` is locally nilpotent. -/
theorem isLocallyNilpotentSet_span_iff {T : Set (Module.End R V)} :
    IsLocallyNilpotentSet (Submodule.span R T : Set (Module.End R V)) ↔
      IsLocallyNilpotentSet T := by
  classical
  refine ⟨fun h ↦ h.mono Submodule.subset_span, fun hT ↦ ?_⟩
  rw [isLocallyNilpotentSet_iff_exists_nat]
  intro L hL v
  by_contra h_contra
  push Not at h_contra
  have hfin : ∀ i : ℕ, ∃ s : Finset (Module.End R V),
      (s : Set (Module.End R V)) ⊆ T ∧ L i ∈ Submodule.span R (s : Set (Module.End R V)) :=
    fun i ↦ Submodule.mem_span_finite_of_mem_span (hL i)
  let F : ℕ → Finset (Module.End R V) := fun i ↦ (hfin i).choose
  have hF_sub : ∀ i : ℕ, (F i : Set (Module.End R V)) ⊆ T := fun i ↦ (hfin i).choose_spec.1
  have hF_mem : ∀ i : ℕ, L i ∈ Submodule.span R (F i : Set (Module.End R V)) :=
    fun i ↦ (hfin i).choose_spec.2
  have hF_ne : ∀ i : ℕ, (F i).Nonempty := by
    intro i
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hLi0 : L i = 0 := by
      have hmem := hF_mem i
      rw [hempty, Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
      exact hmem
    exact h_contra (i + 1) (by rw [seqProd_apply_succ, hLi0, LinearMap.zero_apply])
  let Unbounded : ∀ m : ℕ, (Fin m → Module.End R V) → Prop := fun m w ↦
    (∀ j : Fin m, w j ∈ F j) ∧ ∀ N ≥ m, ∃ B : ℕ → Module.End R V,
      (∀ j : Fin m, B j = w j) ∧ (∀ i : ℕ, B i ∈ F i) ∧ seqProd B N v ≠ 0
  have hunb_zero : Unbounded 0 Fin.elim0 := by
    refine ⟨fun j ↦ j.elim0, fun N _ ↦ ?_⟩
    by_contra h_zero
    push Not at h_zero
    have hspan_bot : Submodule.span R
        {w : V | ∃ B : ℕ → Module.End R V, (∀ i : ℕ, B i ∈ F i) ∧ seqProd B N v = w} ≤ ⊥ := by
      rw [Submodule.span_le]
      rintro _ ⟨B, hB, rfl⟩
      exact (Submodule.mem_bot R).mpr (h_zero B (fun j ↦ j.elim0) hB)
    exact h_contra N ((Submodule.mem_bot R).mp
      (hspan_bot (seqProd_mem_span_of_forall_mem_span hF_ne hF_mem v N)))
  have hunb_step : ∀ (m : ℕ) (w : Fin m → Module.End R V),
      Unbounded m w → ∃ b ∈ F m,
        Unbounded (m + 1) (Fin.snoc (α := fun _ ↦ Module.End R V) w b) := by
    intro m w hw
    by_contra h_all_bdd
    push Not at h_all_bdd
    have h_snoc_mem : ∀ b ∈ F m, ∀ j : Fin (m + 1),
        Fin.snoc (α := fun _ ↦ Module.End R V) w b j ∈ F j := by
      intro b hb j
      refine j.lastCases ?_ fun j₀ ↦ ?_
      · simpa using hb
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hw.1 j₀
    have h_bdd_N : ∀ b ∈ F m, ∃ N ≥ m + 1, ∀ B : ℕ → Module.End R V,
        (∀ j : Fin (m + 1), B j = Fin.snoc (α := fun _ ↦ Module.End R V) w b j) →
        (∀ i : ℕ, B i ∈ F i) → seqProd B N v = 0 := by
      intro b hb
      have hnot := h_all_bdd b hb
      dsimp only [Unbounded] at hnot
      push Not at hnot
      exact hnot (h_snoc_mem b hb)
    let boundOf : Module.End R V → ℕ := fun b ↦
      if hb : b ∈ F m then (h_bdd_N b hb).choose else m + 1
    let Nstar : ℕ := (F m).sup boundOf ⊔ (m + 1)
    obtain ⟨B, hBw, hBS, hBN⟩ := hw.2 Nstar (Nat.le_trans (Nat.le_succ m) le_sup_right)
    have hBm : B m ∈ F m := hBS m
    have hB_ext : ∀ j : Fin (m + 1),
        B j = Fin.snoc (α := fun _ ↦ Module.End R V) w (B m) j := by
      intro j
      refine j.lastCases ?_ fun j₀ ↦ ?_
      · simp
      · rw [Fin.snoc_castSucc, Fin.val_castSucc, hBw j₀]
    have hzero_b : seqProd B (boundOf (B m)) v = 0 := by
      have hdef : boundOf (B m) = (h_bdd_N (B m) hBm).choose := by simp [boundOf, hBm]
      rw [hdef]
      exact (h_bdd_N (B m) hBm).choose_spec.2 B hB_ext hBS
    have hle_star : boundOf (B m) ≤ Nstar :=
      le_trans (Finset.le_sup hBm) le_sup_left
    exact hBN (seqProd_eq_zero_of_le hle_star hzero_b)
  let chain : ∀ m : ℕ, {w : Fin m → Module.End R V // Unbounded m w} := fun m ↦
    Nat.rec ⟨Fin.elim0, hunb_zero⟩
      (fun k wk ↦
        let hex := hunb_step k wk.1 wk.2
        ⟨Fin.snoc (α := fun _ ↦ Module.End R V) wk.1 hex.choose, hex.choose_spec.2⟩) m
  let B_inf : ℕ → Module.End R V := fun i ↦ (chain (i + 1)).1 (Fin.last i)
  have hchain_eq : ∀ (m : ℕ) (j : Fin m), (chain m).1 j = B_inf j := by
    intro m
    induction m with
    | zero => intro j; exact j.elim0
    | succ m ih =>
      intro j
      refine j.lastCases ?_ fun j₀ ↦ ?_
      · rfl
      · change Fin.snoc (α := fun _ ↦ Module.End R V) (chain m).1 _ j₀.castSucc =
          B_inf j₀.castSucc
        rw [Fin.snoc_castSucc, Fin.val_castSucc, ih j₀]
  have hB_inf_T : ∀ i : ℕ, B_inf i ∈ T := fun i ↦
    hF_sub i ((chain (i + 1)).2.1 (Fin.last i))
  obtain ⟨k, _, hk0⟩ := hT B_inf hB_inf_T v
  obtain ⟨B, hB_pre, _, hBk_ne⟩ := (chain k).2.2 k (le_refl k)
  have h_eq_prod : seqProd B k = seqProd B_inf k :=
    seqProd_congr fun i hi ↦ (hB_pre ⟨i, hi⟩).trans (hchain_eq k ⟨i, hi⟩)
  exact hBk_ne (h_eq_prod ▸ hk0)

end CommSemiring

section Ring
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

private theorem seqProd_mapsTo_of_mapsTo {S : Set (Module.End R V)} {U : Submodule R V}
    (hinv : ∀ C ∈ S, ∀ u ∈ U, C u ∈ U) {C : ℕ → Module.End R V} (hC : ∀ i : ℕ, C i ∈ S) :
    ∀ (k : ℕ) {u : V}, u ∈ U → seqProd C k u ∈ U := by
  intro k
  induction k with
  | zero => intro u hu; exact hu
  | succ k ih => intro u hu; exact hinv (C k) (hC k) _ (ih hu)

private theorem apply_pow_mem_of_commutator_mem {T : Set (Module.End R V)} {A : Module.End R V}
    (hcomm : ∀ B ∈ T, A * B - B * A ∈ T) {U : Submodule R V}
    (hU_inv : ∀ C ∈ insert A T, ∀ u ∈ U, C u ∈ U) {v : V} (hv : ∀ B ∈ T, B v ∈ U) :
    ∀ (m : ℕ), ∀ B ∈ T, B ((A ^ m) v) ∈ U := by
  intro m
  induction m with
  | zero =>
    intro B hB
    simpa using hv B hB
  | succ m ih =>
    intro B hB
    have h1 : A (B ((A ^ m) v)) ∈ U :=
      hU_inv A (Set.mem_insert A T) _ (ih B hB)
    have h2 : (A * B - B * A) ((A ^ m) v) ∈ U :=
      ih (A * B - B * A) (hcomm B hB)
    have hid : B ((A ^ (m + 1)) v) = A (B ((A ^ m) v)) - (A * B - B * A) ((A ^ m) v) := by
      rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, mul_apply_eq_comp,
        mul_apply_eq_comp, sub_sub_cancel]
    rw [hid]
    exact U.sub_mem h1 h2

/-- If `T` is a locally nilpotent set of linear endomorphisms of `V`, `A` is a locally nilpotent
endomorphism, and every commutator `A * B - B * A` (`B ∈ T`) lies in `T`, then `insert A T` is
locally nilpotent. -/
theorem IsLocallyNilpotentSet.insert_of_commutator_mem {T : Set (Module.End R V)}
    (hT : IsLocallyNilpotentSet T) {A : Module.End R V} (hA : IsLocallyNilpotent A)
    (hcomm : ∀ B ∈ T, A * B - B * A ∈ T) :
    IsLocallyNilpotentSet (insert A T) := by
  classical
  let P : Set (Submodule R V) :=
    {U | (∀ C ∈ insert A T, ∀ u ∈ U, C u ∈ U) ∧
      ∀ C : ℕ → Module.End R V, (∀ i : ℕ, C i ∈ insert A T) →
        ∀ u ∈ U, ∃ k > 0, seqProd C k u = 0}
  have hbot : (⊥ : Submodule R V) ∈ P := by
    refine ⟨fun C _ u hu ↦ ?_, fun C _ u hu ↦ ?_⟩
    · rw [Submodule.mem_bot] at hu ⊢; simp [hu]
    · rw [Submodule.mem_bot] at hu; exact ⟨1, Nat.zero_lt_one, by simp [hu]⟩
  obtain ⟨U, -, hU_max⟩ := zorn_le_nonempty₀ P (fun c hcs hc y₀ hy₀ ↦ by
    let ub : Submodule R V :=
      { carrier := {u : V | ∃ W ∈ c, u ∈ W}
        zero_mem' := ⟨y₀, hy₀, y₀.zero_mem⟩
        add_mem' := fun ⟨W₁, hW₁, hu₁⟩ ⟨W₂, hW₂, hu₂⟩ ↦
          (hc.total hW₁ hW₂).elim
            (fun h₁₂ ↦ ⟨W₂, hW₂, W₂.add_mem (h₁₂ hu₁) hu₂⟩)
            (fun h₂₁ ↦ ⟨W₁, hW₁, W₁.add_mem hu₁ (h₂₁ hu₂)⟩)
        smul_mem' := fun r _ ⟨W, hW, hu⟩ ↦ ⟨W, hW, W.smul_mem r hu⟩ }
    refine ⟨ub, ⟨fun C hC u ⟨W, hW, hu⟩ ↦ ⟨W, hW, (hcs hW).1 C hC u hu⟩,
      fun C hC u ⟨W, hW, hu⟩ ↦ (hcs hW).2 C hC u hu⟩, fun W hW u hu ↦ ⟨W, hW, hu⟩⟩) ⊥ hbot
  have hU_eq_top : U = ⊤ := by
    by_contra hU_ne
    obtain ⟨v, hv_not, hvT⟩ := hT.exists_notMem_and_mapsTo hU_ne
    let Sv : Submodule R V := Submodule.span R (Set.range fun m : ℕ ↦ (A ^ m) v)
    let U' : Submodule R V := U ⊔ Sv
    have hBA_pow : ∀ (m : ℕ), ∀ B ∈ T, B ((A ^ m) v) ∈ U :=
      apply_pow_mem_of_commutator_mem hcomm hU_max.prop.1 hvT
    have hB_U' : ∀ B ∈ T, ∀ x ∈ U', B x ∈ U := by
      intro B hB
      have hle : U' ≤ U.comap B := by
        refine sup_le (fun u hu ↦ hU_max.prop.1 B (Set.mem_insert_of_mem A hB) u hu) ?_
        rw [Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        exact hBA_pow m B hB
      exact fun x hx ↦ hle hx
    have hA_Sv : Sv ≤ Sv.comap A := by
      rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      change A ((A ^ m) v) ∈ Sv
      rw [← mul_apply_eq_comp, ← pow_succ']
      exact Submodule.subset_span ⟨m + 1, rfl⟩
    have hU'_inv : ∀ C ∈ insert A T, ∀ x ∈ U', C x ∈ U' := by
      intro C hC x hx
      rcases Set.mem_insert_iff.mp hC with rfl | hCT
      · obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
        rw [map_add]
        exact U'.add_mem
          (le_sup_left (a := U) (hU_max.1.1 C (Set.mem_insert C T) u hu))
          (le_sup_right (a := U) (hA_Sv hy))
      · exact le_sup_left (a := U) (hB_U' C hCT x hx)
    obtain ⟨N, hN_pos, hANv⟩ := hA v
    have hseq_N : ∀ C : ℕ → Module.End R V, (∀ i : ℕ, C i ∈ insert A T) →
        ∀ x ∈ U', seqProd C N x ∈ U := by
      intro C hC
      have hle : U' ≤ U.comap (seqProd C N) := by
        refine sup_le (fun u hu ↦ seqProd_mapsTo_of_mapsTo hU_max.1.1 hC N hu) ?_
        rw [Submodule.span_le]
        rintro _ ⟨m, rfl⟩
        change seqProd C N ((A ^ m) v) ∈ U
        by_cases hallA : ∀ j < N, C j = A
        · rw [seqProd_congr (B := fun _ ↦ A) hallA, seqProd_const, ← mul_apply_eq_comp,
            ← pow_add, Nat.add_comm, pow_add, mul_apply_eq_comp, hANv, map_zero]
          exact U.zero_mem
        · push Not at hallA
          let r : ℕ := Nat.find hallA
          have hr_spec : r < N ∧ C r ≠ A := Nat.find_spec hallA
          have hr_min : ∀ j < r, C j = A := fun j hj ↦
            by_contra fun hjne ↦ Nat.find_min hallA hj ⟨Nat.lt_trans hj hr_spec.1, hjne⟩
          have hCr_T : C r ∈ T := (Set.mem_insert_iff.mp (hC r)).resolve_left hr_spec.2
          have hN_split : (r + 1) + (N - (r + 1)) = N := Nat.add_sub_of_le hr_spec.1
          rw [← hN_split, seqProd_add, mul_apply_eq_comp]
          refine seqProd_mapsTo_of_mapsTo hU_max.1.1 (fun i ↦ hC (r + 1 + i)) (N - (r + 1)) ?_
          have hpow : (A ^ r) ((A ^ m) v) = (A ^ (r + m)) v := by
            rw [← mul_apply_eq_comp, ← pow_add]
          rw [seqProd_apply_succ, seqProd_congr (B := fun _ ↦ A) hr_min, seqProd_const, hpow]
          exact hBA_pow (r + m) (C r) hCr_T
      exact fun x hx ↦ hle hx
    have hU'_P : U' ∈ P := by
      refine ⟨hU'_inv, fun C hC x hx ↦ ?_⟩
      obtain ⟨k, hk_pos, hk0⟩ :=
        hU_max.1.2 (fun i ↦ C (N + i)) (fun i ↦ hC (N + i)) (seqProd C N x) (hseq_N C hC x hx)
      refine ⟨N + k, Nat.add_pos_left hN_pos k, ?_⟩
      rw [seqProd_add, mul_apply_eq_comp, hk0]
    have hv_U' : v ∈ U' :=
      le_sup_right (a := U) (Submodule.subset_span ⟨0, by simp⟩)
    exact hv_not (hU_max.2 hU'_P le_sup_left hv_U')
  intro C hC v
  exact hU_max.1.2 C hC v (hU_eq_top.symm ▸ Submodule.mem_top)

/-- Union-singleton form of `Module.End.IsLocallyNilpotentSet.insert_of_commutator_mem`: if `T` is
locally nilpotent, `A` is locally nilpotent, and `[A, T] ⊆ T`, then `T ∪ {A}` is locally
nilpotent. -/
theorem IsLocallyNilpotentSet.union_singleton_of_commutator_mem {T : Set (Module.End R V)}
    (hT : IsLocallyNilpotentSet T) {A : Module.End R V} (hA : IsLocallyNilpotent A)
    (hcomm : ∀ B ∈ T, A * B - B * A ∈ T) :
    IsLocallyNilpotentSet (T ∪ {A}) := by
  rw [Set.union_singleton]
  exact hT.insert_of_commutator_mem hA hcomm

/-- If `T` is a locally nilpotent set of endomorphisms, `F` is a finite set of locally nilpotent
endomorphisms, and every commutator of elements from `T ∪ F` lies in `T`, then `T ∪ F` is locally
nilpotent. -/
theorem IsLocallyNilpotentSet.union_of_finite_commutator_subset {T F : Set (Module.End R V)}
    (hT : IsLocallyNilpotentSet T) (hF : F.Finite) (hln : ∀ A ∈ F, IsLocallyNilpotent A)
    (hcomm : ∀ A ∈ T ∪ F, ∀ B ∈ T ∪ F, A * B - B * A ∈ T) :
    IsLocallyNilpotentSet (T ∪ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using hT
  | insert ha hF' ih =>
    rename_i a G
    have hG_ln : ∀ A ∈ G, IsLocallyNilpotent A :=
      fun A hAG ↦ hln A (Set.mem_insert_of_mem a hAG)
    have hG_comm : ∀ A ∈ T ∪ G, ∀ B ∈ T ∪ G, A * B - B * A ∈ T := by
      have hsub : T ∪ G ⊆ T ∪ insert a G := Set.union_subset_union_right T (Set.subset_insert a G)
      exact fun A hA B hB ↦ hcomm A (hsub hA) B (hsub hB)
    rw [Set.union_insert]
    refine (ih hG_ln hG_comm).insert_of_commutator_mem (hln a (Set.mem_insert a G)) ?_
    intro B hB
    have ha_mem : a ∈ T ∪ insert a G := Or.inr (Set.mem_insert a G)
    have hB_mem : B ∈ T ∪ insert a G :=
      Set.union_subset_union_right T (Set.subset_insert a G) hB
    exact Or.inl (hcomm a ha_mem B hB_mem)

/-- Every finite set of pairwise commuting locally nilpotent linear endomorphisms is locally
nilpotent. -/
theorem isLocallyNilpotentSet_of_finite_commute {F : Set (Module.End R V)} (hF : F.Finite)
    (hln : ∀ A ∈ F, IsLocallyNilpotent A) (hcomm : ∀ A ∈ F, ∀ B ∈ F, Commute A B) :
    IsLocallyNilpotentSet F := by
  have hzero : IsLocallyNilpotentSet ({(0 : Module.End R V)} : Set (Module.End R V)) :=
    isLocallyNilpotentSet_singleton_iff.mpr isLocallyNilpotent_zero
  have hunion : IsLocallyNilpotentSet ({(0 : Module.End R V)} ∪ F) := by
    refine hzero.union_of_finite_commutator_subset hF hln fun A hA B hB ↦ ?_
    rw [Set.mem_singleton_iff]
    rcases hA with hA0 | hAF
    · rw [Set.mem_singleton_iff.mp hA0]; simp
    · rcases hB with hB0 | hBF
      · rw [Set.mem_singleton_iff.mp hB0]; simp
      · exact sub_eq_zero.mpr (hcomm A hAF B hBF).eq
  exact hunion.mono Set.subset_union_right

end Ring

end Module.End

/-! ### 2. Locally nilpotent sets of derivations and cross-algebra conjugation -/

namespace Derivation

open _root_.Derivation

section CommSemiring
variable {R B : Type*} [CommSemiring R] [CommSemiring B] [Algebra R B]

private theorem toLinearMap_pow_apply (D : Derivation R B B) (k : ℕ) (b : B) :
    (D.toLinearMap ^ k) b = (⇑D)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
    rfl

/-- An `R`-derivation `D` is locally nilpotent if and only if its underlying linear endomorphism
`D.toLinearMap` is locally nilpotent. -/
@[simp] theorem isLocallyNilpotent_toLinearMap_iff (D : Derivation R B B) :
    Module.End.IsLocallyNilpotent D.toLinearMap ↔ D.IsLocallyNilpotent := by
  rw [Module.End.isLocallyNilpotent_iff_exists_nat, Derivation.isLocallyNilpotent_iff]
  simp_rw [toLinearMap_pow_apply]

/-- A set `S` of `R`-derivations of `B` is locally nilpotent if the set of underlying linear
endomorphisms `Derivation.toLinearMap '' S` is locally nilpotent on `B`. -/
@[expose] def IsLocallyNilpotentSet (S : Set (Derivation R B B)) : Prop :=
  Module.End.IsLocallyNilpotentSet (Derivation.toLinearMap '' S)

theorem isLocallyNilpotentSet_def (S : Set (Derivation R B B)) :
    IsLocallyNilpotentSet S = Module.End.IsLocallyNilpotentSet (Derivation.toLinearMap '' S) := rfl

/-- Sequence characterization of `Derivation.IsLocallyNilpotentSet`: every sequence of derivations
in `S` annihilates any element `b : B` at some positive prefix length. -/
@[grind =] theorem isLocallyNilpotentSet_iff_seq (S : Set (Derivation R B B)) :
    IsLocallyNilpotentSet S ↔
      ∀ D : ℕ → Derivation R B B, (∀ i : ℕ, D i ∈ S) →
        ∀ b : B, ∃ k > 0, Module.End.seqProd (fun i ↦ (D i).toLinearMap) k b = 0 := by
  rw [isLocallyNilpotentSet_def, Module.End.isLocallyNilpotentSet_iff]
  refine ⟨fun h D hD b ↦ h (fun i ↦ (D i).toLinearMap) (fun i ↦ ⟨D i, hD i, rfl⟩) b,
    fun h A hA b ↦ ?_⟩
  let D : ℕ → Derivation R B B := fun i ↦ (hA i).choose
  obtain ⟨k, hk, hkb⟩ := h D (fun i ↦ (hA i).choose_spec.1) b
  refine ⟨k, hk, ?_⟩
  have hfun : (fun i ↦ (D i).toLinearMap) = A := funext fun i ↦ (hA i).choose_spec.2
  rwa [hfun] at hkb

/-- The empty set of derivations is locally nilpotent. -/
@[simp] theorem isLocallyNilpotentSet_empty :
    IsLocallyNilpotentSet (∅ : Set (Derivation R B B)) := by simp [isLocallyNilpotentSet_def]

/-- Monotonicity of `Derivation.IsLocallyNilpotentSet` under set inclusion. -/
theorem IsLocallyNilpotentSet.mono {S T : Set (Derivation R B B)} (hST : S ⊆ T)
    (hT : IsLocallyNilpotentSet T) : IsLocallyNilpotentSet S :=
  Module.End.IsLocallyNilpotentSet.mono (Set.image_mono hST) hT

/-- A singleton derivation set `{D}` is locally nilpotent if and only if `D` is locally
nilpotent. -/
@[simp] theorem isLocallyNilpotentSet_singleton_iff {D : Derivation R B B} :
    IsLocallyNilpotentSet {D} ↔ D.IsLocallyNilpotent := by
  rw [isLocallyNilpotentSet_def, Set.image_singleton,
    Module.End.isLocallyNilpotentSet_singleton_iff, isLocallyNilpotent_toLinearMap_iff]

/-- Every derivation belonging to a locally nilpotent set of derivations is locally nilpotent. -/
theorem IsLocallyNilpotentSet.isLocallyNilpotent {S : Set (Derivation R B B)}
    {D : Derivation R B B} (hD : D ∈ S) (hS : IsLocallyNilpotentSet S) :
    D.IsLocallyNilpotent :=
  isLocallyNilpotentSet_singleton_iff.mp (hS.mono (Set.singleton_subset_iff.mpr hD))

private def toLinearMapₗ : Derivation R B B →ₗ[R] Module.End R B where
  toFun := Derivation.toLinearMap
  map_add' := coe_add_linearMap
  map_smul' := coe_smul_linearMap

/-- The `R`-linear span of a set `S` of derivations is locally nilpotent if and only if `S` is
locally nilpotent. -/
theorem isLocallyNilpotentSet_span_iff {S : Set (Derivation R B B)} :
    IsLocallyNilpotentSet (Submodule.span R S : Set (Derivation R B B)) ↔
      IsLocallyNilpotentSet S := by
  rw [isLocallyNilpotentSet_def, isLocallyNilpotentSet_def]
  have himg : Derivation.toLinearMap '' (Submodule.span R S : Set (Derivation R B B)) =
      (Submodule.span R (Derivation.toLinearMap '' S) : Set (Module.End R B)) := by
    change (toLinearMapₗ '' (Submodule.span R S : Set (Derivation R B B))) =
      (Submodule.span R (toLinearMapₗ '' S) : Set (Module.End R B))
    rw [← LinearMap.map_span]
    rfl
  rw [himg, Module.End.isLocallyNilpotentSet_span_iff]

/-- For any locally nilpotent set `S` of `R`-derivations of `B` and any proper `R`-submodule
`U ≠ ⊤` of `B`, there exists `b ∉ U` mapped into `U` by every derivation in `S`. -/
theorem IsLocallyNilpotentSet.exists_notMem_and_mapsTo {S : Set (Derivation R B B)}
    (hS : IsLocallyNilpotentSet S) {U : Submodule R B} (hU : U ≠ ⊤) :
    ∃ b ∉ U, ∀ D ∈ S, D b ∈ U := by
  obtain ⟨b, hb, hmap⟩ := Module.End.IsLocallyNilpotentSet.exists_notMem_and_mapsTo hS hU
  exact ⟨b, hb, fun D hD ↦ hmap D.toLinearMap ⟨D, hD, rfl⟩⟩

end CommSemiring

section CommRing
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- If `S` is a locally nilpotent set of derivations of `B`, `D` is a locally nilpotent derivation,
and `⁅D, E⁆ ∈ S` for every `E ∈ S`, then `insert D S` is locally nilpotent. -/
theorem IsLocallyNilpotentSet.insert_of_lie_mem {S : Set (Derivation R B B)}
    (hS : IsLocallyNilpotentSet S) {D : Derivation R B B} (hD : D.IsLocallyNilpotent)
    (hlie : ∀ E ∈ S, ⁅D, E⁆ ∈ S) :
    IsLocallyNilpotentSet (insert D S) := by
  rw [isLocallyNilpotentSet_def, Set.image_insert_eq]
  refine Module.End.IsLocallyNilpotentSet.insert_of_commutator_mem hS
    ((isLocallyNilpotent_toLinearMap_iff D).mpr hD) ?_
  rintro _ ⟨E, hE, rfl⟩
  refine ⟨⁅D, E⁆, hlie E hE, ?_⟩
  rw [commutator_coe_linear_map, Ring.lie_def]

/-- Union-singleton form of `Derivation.IsLocallyNilpotentSet.insert_of_lie_mem`: if `S` is locally
nilpotent, `D` is locally nilpotent, and `⁅D, E⁆ ∈ S` for all `E ∈ S`, then `S ∪ {D}` is locally
nilpotent. -/
theorem IsLocallyNilpotentSet.union_singleton_of_lie_mem {S : Set (Derivation R B B)}
    (hS : IsLocallyNilpotentSet S) {D : Derivation R B B} (hD : D.IsLocallyNilpotent)
    (hlie : ∀ E ∈ S, ⁅D, E⁆ ∈ S) :
    IsLocallyNilpotentSet (S ∪ {D}) := by
  rw [Set.union_singleton]
  exact hS.insert_of_lie_mem hD hlie

/-- If `S` is a locally nilpotent set of derivations of `B`, `F` is a finite set of locally
nilpotent derivations, and `⁅D₁, D₂⁆ ∈ S` for all `D₁, D₂ ∈ S ∪ F`, then `S ∪ F` is locally
nilpotent. -/
theorem IsLocallyNilpotentSet.union_of_finite_lie_mem {S F : Set (Derivation R B B)}
    (hS : IsLocallyNilpotentSet S) (hF : F.Finite) (hln : ∀ D ∈ F, D.IsLocallyNilpotent)
    (hlie : ∀ D₁ ∈ S ∪ F, ∀ D₂ ∈ S ∪ F, ⁅D₁, D₂⁆ ∈ S) :
    IsLocallyNilpotentSet (S ∪ F) := by
  rw [isLocallyNilpotentSet_def, Set.image_union]
  refine Module.End.IsLocallyNilpotentSet.union_of_finite_commutator_subset hS
    (hF.image Derivation.toLinearMap) ?_ ?_
  · rintro _ ⟨D, hD, rfl⟩
    exact (isLocallyNilpotent_toLinearMap_iff D).mpr (hln D hD)
  · rintro _ h₁ _ h₂
    rw [← Set.image_union] at h₁ h₂
    rcases h₁ with ⟨D₁, hD₁, rfl⟩
    rcases h₂ with ⟨D₂, hD₂, rfl⟩
    refine ⟨⁅D₁, D₂⁆, hlie D₁ hD₁ D₂ hD₂, ?_⟩
    rw [commutator_coe_linear_map, Ring.lie_def]

/-- Finite-tuple form of `Derivation.IsLocallyNilpotentSet.union_of_finite_lie_mem`: adjoining
finitely many locally nilpotent derivations `D : Fin k → Derivation R B B` whose pairwise and
cross Lie brackets with `S` lie in `S` preserves local nilpotency. -/
theorem IsLocallyNilpotentSet.union_range_of_lie_mem {k : ℕ} {S : Set (Derivation R B B)}
    (hS : IsLocallyNilpotentSet S) {D : Fin k → Derivation R B B}
    (hln : ∀ i : Fin k, (D i).IsLocallyNilpotent)
    (hlie : ∀ D₁ ∈ S ∪ Set.range D, ∀ D₂ ∈ S ∪ Set.range D, ⁅D₁, D₂⁆ ∈ S) :
    IsLocallyNilpotentSet (S ∪ Set.range D) :=
  hS.union_of_finite_lie_mem (Set.finite_range D) (by rintro _ ⟨i, rfl⟩; exact hln i) hlie

end CommRing

section ConjSemiring
variable {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
  [Algebra R A] [Algebra R B]

/-- Transport of an `R`-derivation `D` on `A` across an `R`-algebra equivalence `e : A ≃ₐ[R] B`
via $b \mapsto e(D(e^{-1}(b)))$. -/
@[expose] def conjAlgEquivOfEquiv (e : A ≃ₐ[R] B) (D : Derivation R A A) : Derivation R B B where
  toLinearMap :=
    e.toLinearEquiv.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' b₁ b₂ := by
    change e (D (e.symm (b₁ * b₂))) = b₁ • e (D (e.symm b₂)) + b₂ • e (D (e.symm b₁))
    rw [map_mul, D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      e.apply_symm_apply, e.apply_symm_apply, smul_eq_mul, smul_eq_mul]

theorem conjAlgEquivOfEquiv_def (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    (conjAlgEquivOfEquiv e D).toLinearMap =
      e.toLinearEquiv.toLinearMap.comp (D.toLinearMap.comp e.symm.toLinearEquiv.toLinearMap) := rfl

@[simp, grind =] theorem conjAlgEquivOfEquiv_apply (e : A ≃ₐ[R] B) (D : Derivation R A A) (b : B) :
    conjAlgEquivOfEquiv e D b = e (D (e.symm b)) := rfl

@[simp, grind =] theorem conjAlgEquivOfEquiv_refl (D : Derivation R A A) :
    conjAlgEquivOfEquiv AlgEquiv.refl D = D := by ext a; simp

/-- Transporting a derivation along `e₁.trans e₂` equals transporting along `e₁` then `e₂`. -/
theorem conjAlgEquivOfEquiv_trans {C : Type*} [CommSemiring C] [Algebra R C]
    (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) (D : Derivation R A A) :
    conjAlgEquivOfEquiv (e₁.trans e₂) D = conjAlgEquivOfEquiv e₂ (conjAlgEquivOfEquiv e₁ D) := by
  ext c; simp

/-- For an `R`-algebra automorphism `e : A ≃ₐ[R] A`, `Derivation.conjAlgEquivOfEquiv e D` agrees
with `D.conjAlgEquiv e`. -/
theorem conjAlgEquivOfEquiv_eq_conjAlgEquiv (e : A ≃ₐ[R] A) (D : Derivation R A A) :
    conjAlgEquivOfEquiv e D = D.conjAlgEquiv e := by ext a; simp

private theorem iterate_conjAlgEquivOfEquiv_apply (e : A ≃ₐ[R] B) (D : Derivation R A A)
    (n : ℕ) (b : B) :
    (⇑(conjAlgEquivOfEquiv e D))^[n] b = e ((⇑D)^[n] (e.symm b)) := by
  induction n with
  | zero => exact (e.apply_symm_apply b).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, conjAlgEquivOfEquiv_apply,
      e.symm_apply_apply]

/-- Transporting a derivation across `e : A ≃ₐ[R] B` preserves `Derivation.IsLocallyNilpotent`. -/
theorem isLocallyNilpotent_conjAlgEquivOfEquiv_iff (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    (conjAlgEquivOfEquiv e D).IsLocallyNilpotent ↔ D.IsLocallyNilpotent := by
  rw [Derivation.isLocallyNilpotent_iff, Derivation.isLocallyNilpotent_iff]
  refine ⟨fun h a ↦ ?_, fun h b ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h (e a)
    rw [iterate_conjAlgEquivOfEquiv_apply, e.symm_apply_apply] at hn
    exact ⟨n, e.injective (hn.trans (map_zero e).symm)⟩
  · obtain ⟨n, hn⟩ := h (e.symm b)
    exact ⟨n, by rw [iterate_conjAlgEquivOfEquiv_apply, hn, map_zero]⟩

private theorem seqProd_conjAlgEquivOfEquiv_apply (e : A ≃ₐ[R] B) (D : ℕ → Derivation R A A)
    (k : ℕ) (b : B) :
    Module.End.seqProd (fun i ↦ (conjAlgEquivOfEquiv e (D i)).toLinearMap) k b =
      e (Module.End.seqProd (fun i ↦ (D i).toLinearMap) k (e.symm b)) := by
  induction k with
  | zero => exact (e.apply_symm_apply b).symm
  | succ k ih =>
    rw [Module.End.seqProd_apply_succ, ih, coeFn_coe, conjAlgEquivOfEquiv_apply,
      e.symm_apply_apply]
    rfl

/-- Transporting a set of derivations across `e : A ≃ₐ[R] B` preserves
`Derivation.IsLocallyNilpotentSet`. -/
theorem isLocallyNilpotentSet_image_conjAlgEquivOfEquiv_iff (e : A ≃ₐ[R] B)
    (S : Set (Derivation R A A)) :
    IsLocallyNilpotentSet (conjAlgEquivOfEquiv e '' S) ↔ IsLocallyNilpotentSet S := by
  rw [isLocallyNilpotentSet_iff_seq, isLocallyNilpotentSet_iff_seq]
  refine ⟨fun h D hD a ↦ ?_, fun h D' hD' b ↦ ?_⟩
  · obtain ⟨k, hk, hke⟩ := h (fun i ↦ conjAlgEquivOfEquiv e (D i))
      (fun i ↦ ⟨D i, hD i, rfl⟩) (e a)
    rw [seqProd_conjAlgEquivOfEquiv_apply, e.symm_apply_apply] at hke
    exact ⟨k, hk, e.injective (hke.trans (map_zero e).symm)⟩
  · let D : ℕ → Derivation R A A := fun i ↦ (hD' i).choose
    have hD_mem : ∀ i : ℕ, D i ∈ S := fun i ↦ (hD' i).choose_spec.1
    have hD_eq : ∀ i : ℕ, conjAlgEquivOfEquiv e (D i) = D' i := fun i ↦ (hD' i).choose_spec.2
    obtain ⟨k, hk, hkb⟩ := h D hD_mem (e.symm b)
    refine ⟨k, hk, ?_⟩
    have hfun : (fun i ↦ (D' i).toLinearMap) =
        fun i ↦ (conjAlgEquivOfEquiv e (D i)).toLinearMap :=
      funext fun i ↦ congrArg Derivation.toLinearMap (hD_eq i).symm
    rw [hfun, seqProd_conjAlgEquivOfEquiv_apply, hkb, map_zero]

end ConjSemiring

section ConjCommRing
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Conjugation $D \mapsto e \circ D \circ e^{-1}$ along an `R`-algebra equivalence
`e : A ≃ₐ[R] B`, bundled as a Lie algebra equivalence `Derivation R A A ≃ₗ⁅R⁆ Derivation R B B`. -/
@[expose] def conjLieEquiv (e : A ≃ₐ[R] B) : Derivation R A A ≃ₗ⁅R⁆ Derivation R B B where
  toFun := conjAlgEquivOfEquiv e
  invFun := conjAlgEquivOfEquiv e.symm
  map_add' D₁ D₂ := by ext b; simp
  map_smul' r D := by ext b; simp
  map_lie' {D₁ D₂} := by ext b; simp [commutator_apply]
  left_inv D := by ext a; simp
  right_inv D := by ext b; simp

@[simp, grind =] theorem conjLieEquiv_apply (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    conjLieEquiv e D = conjAlgEquivOfEquiv e D := rfl

@[simp, grind =] theorem conjLieEquiv_symm_apply (e : A ≃ₐ[R] B) (D : Derivation R B B) :
    (conjLieEquiv e).symm D = conjAlgEquivOfEquiv e.symm D := rfl

@[simp, grind =] theorem conjLieEquiv_refl :
    conjLieEquiv (AlgEquiv.refl : A ≃ₐ[R] A) = LieEquiv.refl := by ext D a; simp

/-- `Derivation.conjLieEquiv` respects composition of `R`-algebra equivalences. -/
theorem conjLieEquiv_trans {C : Type*} [CommRing C] [Algebra R C]
    (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C) :
    conjLieEquiv (e₁.trans e₂) = (conjLieEquiv e₁).trans (conjLieEquiv e₂) := by
  ext D c; simp

end ConjCommRing

end Derivation

/-! ### 3. Lie subalgebras of locally nilpotent derivations and algebraic conjugacy -/

namespace LieSubalgebra

section Basic
variable {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]

/-- A Lie subalgebra `𝒜` of `Derivation R B B` lies in $\mathrm{LND}(B)$ if every derivation
`D ∈ 𝒜` is locally nilpotent. -/
@[expose] def IsLND (𝒜 : LieSubalgebra R (Derivation R B B)) : Prop :=
  ∀ D ∈ 𝒜, D.IsLocallyNilpotent

theorem isLND_def (𝒜 : LieSubalgebra R (Derivation R B B)) :
    IsLND 𝒜 = (∀ D ∈ 𝒜, D.IsLocallyNilpotent) := rfl
@[grind =] theorem isLND_iff (𝒜 : LieSubalgebra R (Derivation R B B)) :
    IsLND 𝒜 ↔ ∀ D ∈ 𝒜, D.IsLocallyNilpotent := Iff.rfl

/-- The trivial Lie subalgebra `⊥` consists of locally nilpotent derivations. -/
@[simp]
theorem isLND_bot : IsLND (⊥ : LieSubalgebra R (Derivation R B B)) := by
  intro D hD
  rw [(LieSubalgebra.mem_bot D).mp hD, ← Derivation.isLocallyNilpotent_toLinearMap_iff,
    Derivation.coe_zero_linearMap]
  exact Module.End.isLocallyNilpotent_zero

/-- Any Lie subalgebra contained in an LND Lie subalgebra is also an LND Lie subalgebra. -/
theorem IsLND.mono {𝒜 ℬ : LieSubalgebra R (Derivation R B B)} (h : 𝒜 ≤ ℬ) (hℬ : IsLND ℬ) :
    IsLND 𝒜 := fun D hD ↦ hℬ D (h hD)

/-- Mapping a Lie subalgebra of derivations along `Derivation.conjLieEquiv e` preserves
`LieSubalgebra.IsLND`. -/
@[simp]
theorem isLND_map_conjLieEquiv_iff {A : Type*} [CommRing A] [Algebra R A] (e : A ≃ₐ[R] B)
    (𝒜 : LieSubalgebra R (Derivation R A A)) :
    IsLND (𝒜.map (Derivation.conjLieEquiv e).toLieHom) ↔ IsLND 𝒜 := by
  refine ⟨fun h D hD ↦ ?_, fun h D' hD' ↦ ?_⟩
  · have hmem : Derivation.conjLieEquiv e D ∈ 𝒜.map (Derivation.conjLieEquiv e).toLieHom := by
      rw [LieSubalgebra.mem_map]; exact ⟨D, hD, rfl⟩
    exact (Derivation.isLocallyNilpotent_conjAlgEquivOfEquiv_iff e D).mp (h _ hmem)
  · rw [LieSubalgebra.mem_map] at hD'
    obtain ⟨D, hD, rfl⟩ := hD'
    exact (Derivation.isLocallyNilpotent_conjAlgEquivOfEquiv_iff e D).mpr (h D hD)

/-- Every Lie subalgebra `𝒜` of locally nilpotent derivations is contained in a maximal Lie
subalgebra `ℳ` of locally nilpotent derivations. -/
theorem exists_le_maximal_isLND {𝒜 : LieSubalgebra R (Derivation R B B)} (h𝒜 : IsLND 𝒜) :
    ∃ ℳ : LieSubalgebra R (Derivation R B B), 𝒜 ≤ ℳ ∧ Maximal IsLND ℳ := by
  refine zorn_le_nonempty₀ {ℬ : LieSubalgebra R (Derivation R B B) | IsLND ℬ}
    (fun c hcs hc y₀ hy₀ ↦ ?_) 𝒜 h𝒜
  let ub : LieSubalgebra R (Derivation R B B) :=
    { carrier := {D | ∃ ℬ ∈ c, D ∈ ℬ}
      zero_mem' := ⟨y₀, hy₀, y₀.zero_mem⟩
      add_mem' := fun ⟨ℬ₁, h₁, hD₁⟩ ⟨ℬ₂, h₂, hD₂⟩ ↦
        (hc.total h₁ h₂).elim
          (fun hle ↦ ⟨ℬ₂, h₂, ℬ₂.add_mem (hle hD₁) hD₂⟩)
          (fun hle ↦ ⟨ℬ₁, h₁, ℬ₁.add_mem hD₁ (hle hD₂)⟩)
      smul_mem' := fun r _ ⟨ℬ, hℬ, hD⟩ ↦ ⟨ℬ, hℬ, ℬ.smul_mem r hD⟩
      lie_mem' := fun ⟨ℬ₁, h₁, hD₁⟩ ⟨ℬ₂, h₂, hD₂⟩ ↦
        (hc.total h₁ h₂).elim
          (fun hle ↦ ⟨ℬ₂, h₂, ℬ₂.lie_mem (hle hD₁) hD₂⟩)
          (fun hle ↦ ⟨ℬ₁, h₁, ℬ₁.lie_mem hD₁ (hle hD₂)⟩) }
  exact ⟨ub, fun D ⟨ℬ, hℬc, hD⟩ ↦ hcs hℬc D hD, fun ℬ hℬc D hD ↦ ⟨ℬ, hℬc, hD⟩⟩

private theorem map_map_conjLieEquiv {A C : Type*} [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] (e₁ : A ≃ₐ[R] B) (e₂ : B ≃ₐ[R] C)
    (𝒜 : LieSubalgebra R (Derivation R A A)) :
    (𝒜.map (Derivation.conjLieEquiv e₁).toLieHom).map (Derivation.conjLieEquiv e₂).toLieHom =
      𝒜.map (Derivation.conjLieEquiv (e₁.trans e₂)).toLieHom := by
  ext D
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, Derivation.conjLieEquiv_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨E, hE, rfl⟩, rfl⟩
    exact ⟨E, hE, (Derivation.conjAlgEquivOfEquiv_trans e₁ e₂ E).symm⟩
  · rintro ⟨E, hE, rfl⟩
    exact ⟨Derivation.conjAlgEquivOfEquiv e₁ E, ⟨E, hE, rfl⟩,
      Derivation.conjAlgEquivOfEquiv_trans e₁ e₂ E⟩

private theorem map_conjLieEquiv_refl (𝒜 : LieSubalgebra R (Derivation R B B)) :
    𝒜.map (Derivation.conjLieEquiv (AlgEquiv.refl : B ≃ₐ[R] B)).toLieHom = 𝒜 := by
  ext D; simp

/-- Two Lie subalgebras `𝒜` and `ℬ` of `Derivation R B B` are algebraically conjugate if some
`R`-algebra automorphism `σ : B ≃ₐ[R] B` maps `ℬ` onto `𝒜` via `Derivation.conjLieEquiv σ`. -/
@[expose] def AreAlgConj (𝒜 ℬ : LieSubalgebra R (Derivation R B B)) : Prop :=
  ∃ σ : B ≃ₐ[R] B, 𝒜 = ℬ.map (Derivation.conjLieEquiv σ).toLieHom

theorem areAlgConj_def (𝒜 ℬ : LieSubalgebra R (Derivation R B B)) :
    AreAlgConj 𝒜 ℬ = (∃ σ : B ≃ₐ[R] B, 𝒜 = ℬ.map (Derivation.conjLieEquiv σ).toLieHom) := rfl
@[simp, grind =] theorem areAlgConj_iff (𝒜 ℬ : LieSubalgebra R (Derivation R B B)) :
    AreAlgConj 𝒜 ℬ ↔ ∃ σ : B ≃ₐ[R] B, 𝒜 = ℬ.map (Derivation.conjLieEquiv σ).toLieHom := Iff.rfl

/-- Algebraic conjugacy of Lie subalgebras of derivations is reflexive. -/
theorem AreAlgConj.refl (𝒜 : LieSubalgebra R (Derivation R B B)) : AreAlgConj 𝒜 𝒜 :=
  ⟨AlgEquiv.refl, (map_conjLieEquiv_refl 𝒜).symm⟩

/-- Algebraic conjugacy of Lie subalgebras of derivations is symmetric. -/
theorem AreAlgConj.symm {𝒜 ℬ : LieSubalgebra R (Derivation R B B)} (h : AreAlgConj 𝒜 ℬ) :
    AreAlgConj ℬ 𝒜 := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ.symm, ?_⟩
  rw [map_map_conjLieEquiv, AlgEquiv.self_trans_symm, map_conjLieEquiv_refl]

/-- Algebraic conjugacy of Lie subalgebras of derivations is transitive. -/
theorem AreAlgConj.trans {𝒜 ℬ 𝒞 : LieSubalgebra R (Derivation R B B)}
    (h₁ : AreAlgConj 𝒜 ℬ) (h₂ : AreAlgConj ℬ 𝒞) : AreAlgConj 𝒜 𝒞 := by
  obtain ⟨σ, rfl⟩ := h₁
  obtain ⟨τ, rfl⟩ := h₂
  exact ⟨τ.trans σ, map_map_conjLieEquiv τ σ 𝒞⟩

private theorem maximal_isLND_of_areAlgConj {𝒜 ℬ : LieSubalgebra R (Derivation R B B)}
    (h : AreAlgConj 𝒜 ℬ) (hℬ : Maximal IsLND ℬ) :
    Maximal IsLND 𝒜 := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨(isLND_map_conjLieEquiv_iff σ ℬ).mpr hℬ.1, fun 𝒞 h𝒞 hle ↦ ?_⟩
  have h𝒞' : IsLND (𝒞.map (Derivation.conjLieEquiv σ.symm).toLieHom) :=
    (isLND_map_conjLieEquiv_iff σ.symm 𝒞).mpr h𝒞
  have hℬ_le : ℬ ≤ 𝒞.map (Derivation.conjLieEquiv σ.symm).toLieHom := by
    intro D hD
    have hmem : Derivation.conjLieEquiv σ D ∈ 𝒞 :=
      hle (by rw [LieSubalgebra.mem_map]; exact ⟨D, hD, rfl⟩)
    rw [LieSubalgebra.mem_map]
    refine ⟨Derivation.conjLieEquiv σ D, hmem, ?_⟩
    ext b; simp
  have hle_ℬ := hℬ.2 h𝒞' hℬ_le
  intro D hD
  have hmem_ℬ : Derivation.conjLieEquiv σ.symm D ∈ ℬ :=
    hle_ℬ (by rw [LieSubalgebra.mem_map]; exact ⟨D, hD, rfl⟩)
  rw [LieSubalgebra.mem_map]
  refine ⟨Derivation.conjLieEquiv σ.symm D, hmem_ℬ, ?_⟩
  ext b; simp

/-- Algebraic conjugacy preserves maximality among Lie subalgebras of locally nilpotent
derivations. -/
theorem AreAlgConj.maximal_isLND_iff {𝒜 ℬ : LieSubalgebra R (Derivation R B B)}
    (h : AreAlgConj 𝒜 ℬ) :
    Maximal IsLND 𝒜 ↔ Maximal IsLND ℬ :=
  ⟨maximal_isLND_of_areAlgConj h.symm, maximal_isLND_of_areAlgConj h⟩

end Basic

end LieSubalgebra

end Papers.arxiv_2002_02745
