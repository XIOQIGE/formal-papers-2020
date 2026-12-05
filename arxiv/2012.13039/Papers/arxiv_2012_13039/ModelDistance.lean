module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean T. Vittadello, Michael P. H. Stumpf,
   "Model comparison via simplicial complexes and persistent homology", arXiv:2012.13039,
   https://arxiv.org/abs/2012.13039, DOI: https://doi.org/10.1098/rsos.211361. Original paper
   copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Shortlex
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Papers.arxiv_2012_13039.PersistentHomology

import Mathlib.Data.Set.SymmDiff

/-!
# Model Comparison by Distance, Shortlex Filtrations, and Submodel Counterexample

Formalization of Section 2.4 (model comparison by distance), Section 3.2 (shortlex order and
shortlex filtration), and an explicit 3-vertex counterexample to the finite-interval clause of the
Submodel Proposition in Section 2.3 of `arXiv:2012.13039`, under standard Lean axioms on canonical
`PreAbstractSimplicialComplex`, `FlatFiltration`, `MetricSpace`, and `IsometryEquiv` carriers.

## Main declarations
- Distances (`subsec:Distance`, `def:DistPI`): `simplicialDist`, `simplicialDist_map_equiv`,
  `mem_symmDiff_iff_zmodTwo_add`, `intervalProj1`, `intervalProj2`, `intervalEndpoints`,
  `intervalEndpoints_persistenceIntervals`, `persistenceDist`,
  `persistenceDist_persistenceIntervals_eq_simplicialDist`.
- Invariance, metric spaces, isometry, and inference (`lemma:Invariance`, `thrm:metrics`,
  `prop:infer`): `FlatFiltration.permBetween`, `FlatFiltration.weightPerm`,
  `persistenceDist_flatFiltration_invariant`, `SimplicialSubcomplexFamily`,
  `PersistenceIntervalFamily`, `persistenceIsometryEquiv`, `simplicialDist_infer`,
  `persistenceDist_infer`, `persistenceDist_persistenceIntervals_infer`.
- Shortlex order & filtration (`def:ShortlexOrder`, `def:ShortlexFilt`): `Shortlex`,
  `ShortlexFinset`, `shortlex_lt_iff`, `shortlex_lt_iff_listShortlex`, `shortlexFinset_lt_iff`,
  `shortlexFlatFiltration`, `shortlexFlatFiltration_weight_lt_iff`,
  `not_shortlex_extension_fin3`.
- Submodel Proposition counterexample (`arXiv:2012.13039` §2.3): `fin3RefComplex`, `fin3Shortlex`,
  `submodelCounterexK`, `submodelCounterexL`, `submodel_finite_intervals_counterexample`,
  `simplicialDist_submodelCounterex`, `persistenceDist_submodelCounterex`.

## Source correspondence
- , , ,
  ,  (`arXiv:2012.13039` §2.4).
- , , and non-shortlex extension remark
  (`arXiv:2012.13039` §3.2); Submodel Proposition counterexample (`arXiv:2012.13039` §2.3).

## Formalization Notes
In the unlabelled Submodel Proposition of `arXiv:2012.13039` §2.3, for `K ≤ L` the claim that the
finite persistence intervals of `P_k(K)` form a submultiset of `P_k(L)` fails in general:
`submodel_finite_intervals_counterexample` exhibits `submodelCounterexK ≤ submodelCounterexL`
inside `fin3RefComplex` under `fin3Shortlex` with `(3, 6) ∈ P_0(K)`, `(3, 5) ∈ P_0(L)`, and
`(3, 6) ∉ P_0(L)`.
-/

public section

universe u v

namespace Papers.arxiv_2012_13039

open PreAbstractSimplicialComplex

/-! ### 1. Simplicial distance, interval projections, and persistence distance -/

section DistanceDefinitions

private lemma symmDiff_subset_symmDiff_union_symmDiff {α : Type*} (X Y Z : Set α) :
    symmDiff X Z ⊆ symmDiff X Y ∪ symmDiff Y Z := fun x hx ↦ by
  rcases Set.mem_symmDiff.mp hx with ⟨hX, hZ⟩ | ⟨hZ, hX⟩
  · by_cases hY : x ∈ Y
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hY, hZ⟩))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨hX, hY⟩))
  · by_cases hY : x ∈ Y
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨hY, hX⟩))
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hZ, hY⟩))

private lemma ncard_symmDiff_triangle {α : Type*} {X Y Z : Set α}
    (hX : X.Finite) (hY : Y.Finite) (hZ : Z.Finite) :
    ((symmDiff X Z).ncard : ℝ) ≤ ((symmDiff X Y).ncard : ℝ) + ((symmDiff Y Z).ncard : ℝ) := by
  have hXY : (symmDiff X Y).Finite := (hX.union hY).subset symmDiff_le_sup
  have hYZ : (symmDiff Y Z).Finite := (hY.union hZ).subset symmDiff_le_sup
  have hle : (symmDiff X Z).ncard ≤ (symmDiff X Y).ncard + (symmDiff Y Z).ncard :=
    (Set.ncard_le_ncard (symmDiff_subset_symmDiff_union_symmDiff X Y Z) (hXY.union hYZ)).trans
      (Set.ncard_union_le _ _)
  exact_mod_cast hle

private lemma image_symmDiff_of_injOn {α β : Type*} {f : α → β} {s t : Set α}
    (hf : Set.InjOn f (s ∪ t)) : f '' symmDiff s t = symmDiff (f '' s) (f '' t) := by
  ext y; simp only [Set.mem_image, Set.mem_symmDiff]
  constructor
  · rintro ⟨x, ⟨hxs, hxt⟩ | ⟨hxt, hxs⟩, rfl⟩
    · exact Or.inl ⟨⟨x, hxs, rfl⟩, fun ⟨_, hx't, hfx⟩ ↦
        hxt (hf (Or.inl hxs) (Or.inr hx't) hfx.symm ▸ hx't)⟩
    · exact Or.inr ⟨⟨x, hxt, rfl⟩, fun ⟨_, hx's, hfx⟩ ↦
        hxs (hf (Or.inr hxt) (Or.inl hx's) hfx.symm ▸ hx's)⟩
  · rintro (⟨⟨x, hxs, rfl⟩, hnot⟩ | ⟨⟨x, hxt, rfl⟩, hnot⟩)
    · exact ⟨x, Or.inl ⟨hxs, fun hxt ↦ hnot ⟨x, hxt, rfl⟩⟩, rfl⟩
    · exact ⟨x, Or.inr ⟨hxt, fun hxs ↦ hnot ⟨x, hxs, rfl⟩⟩, rfl⟩

variable {V : Type u}

/-- Distance `d_C(K, L) = |K ∆ L|` between labelled simplicial precomplexes (`subsec:Distance`). -/
@[expose] noncomputable def simplicialDist (K L : PreAbstractSimplicialComplex V) : ℝ :=
  ((symmDiff K.faces L.faces).ncard : ℝ)
lemma simplicialDist_def (K L : PreAbstractSimplicialComplex V) :
    simplicialDist K L = ((symmDiff K.faces L.faces).ncard : ℝ) := rfl
/-- Nonnegativity of the simplicial distance `simplicialDist`. -/
theorem simplicialDist_nonneg (K L : PreAbstractSimplicialComplex V) : 0 ≤ simplicialDist K L :=
  Nat.cast_nonneg _

/-- Reflexivity of the simplicial distance: `d_C(K, K) = 0`. -/
@[simp] theorem simplicialDist_self (K : PreAbstractSimplicialComplex V) :
    simplicialDist K K = 0 := by
  rw [simplicialDist_def, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty, Nat.cast_zero]

/-- Symmetry of the simplicial distance: `d_C(K, L) = d_C(L, K)`. -/
theorem simplicialDist_comm (K L : PreAbstractSimplicialComplex V) :
    simplicialDist K L = simplicialDist L K := by
  rw [simplicialDist_def, simplicialDist_def, symmDiff_comm]

/-- Definiteness of `simplicialDist` on finite simplicial precomplexes. -/
theorem simplicialDist_eq_zero_iff {K L : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (hL : L.faces.Finite) : simplicialDist K L = 0 ↔ K = L := by
  have hfin : (symmDiff K.faces L.faces).Finite := (hK.union hL).subset symmDiff_le_sup
  rw [simplicialDist_def, Nat.cast_eq_zero, Set.ncard_eq_zero hfin, ← Set.bot_eq_empty,
    symmDiff_eq_bot]
  exact ⟨PreAbstractSimplicialComplex.ext, fun h ↦ h ▸ rfl⟩

/-- Triangle inequality for `simplicialDist` on finite simplicial precomplexes. -/
theorem simplicialDist_triangle {K L M : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) (hL : L.faces.Finite) (hM : M.faces.Finite) :
    simplicialDist K M ≤ simplicialDist K L + simplicialDist L M :=
  ncard_symmDiff_triangle hK hL hM

/-- Invariance of `simplicialDist` under any vertex relabelling `e : V ≃ W`
(`subsec:Distance` remark). -/
theorem simplicialDist_map_equiv {W : Type v} [DecidableEq W] (e : V ≃ W)
    (K L : PreAbstractSimplicialComplex V) :
    simplicialDist (K.map e) (L.map e) = simplicialDist K L := by
  have hinj : Function.Injective (fun σ : Finset V ↦ σ.image e) :=
    Finset.image_injective e.injective
  rw [simplicialDist_def, simplicialDist_def, PreAbstractSimplicialComplex.faces_map,
    PreAbstractSimplicialComplex.faces_map, ← image_symmDiff_of_injOn hinj.injOn,
    Set.ncard_image_of_injective _ hinj]

/-- `ZMod 2` characteristic-function interpretation `K ∆ L = K + L` (`subsec:Distance` remark). -/
theorem mem_symmDiff_iff_zmodTwo_add {K L : PreAbstractSimplicialComplex V} {σ : Finset V} :
    σ ∈ symmDiff K.faces L.faces ↔
      Set.indicator K.faces (fun _ ↦ (1 : ZMod 2)) σ +
        Set.indicator L.faces (fun _ ↦ (1 : ZMod 2)) σ = 1 := by
  have h11 : (1 : ZMod 2) + 1 ≠ 1 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  by_cases hK : σ ∈ K.faces <;> by_cases hL : σ ∈ L.faces
  · simp [Set.mem_symmDiff, Set.indicator_of_mem, hK, hL, h11]
  · simp [Set.mem_symmDiff, Set.indicator_of_mem, Set.indicator_of_notMem, hK, hL]
  · simp [Set.mem_symmDiff, Set.indicator_of_mem, Set.indicator_of_notMem, hK, hL]
  · simp [Set.mem_symmDiff, Set.indicator_of_notMem, hK, hL, h01]

/-- First-coordinate projection `\mathrm{proj}_1(S)` of persistence intervals
(`subsec:Distance`). -/
@[expose] def intervalProj1 (S : Multiset (ℕ × WithTop ℕ)) : Set ℕ :=
  {a | ∃ b : WithTop ℕ, (a, b) ∈ S}
lemma intervalProj1_def (S : Multiset (ℕ × WithTop ℕ)) :
    intervalProj1 S = {a | ∃ b : WithTop ℕ, (a, b) ∈ S} := rfl
@[simp, grind =] lemma mem_intervalProj1_iff {S : Multiset (ℕ × WithTop ℕ)} {a : ℕ} :
    a ∈ intervalProj1 S ↔ ∃ b : WithTop ℕ, (a, b) ∈ S := Iff.rfl

/-- Second-coordinate projection `\mathrm{proj}_2(S)` of persistence intervals
(`subsec:Distance`). -/
@[expose] def intervalProj2 (S : Multiset (ℕ × WithTop ℕ)) : Set (WithTop ℕ) :=
  {b | ∃ a : ℕ, (a, b) ∈ S}
lemma intervalProj2_def (S : Multiset (ℕ × WithTop ℕ)) :
    intervalProj2 S = {b | ∃ a : ℕ, (a, b) ∈ S} := rfl
@[simp, grind =] lemma mem_intervalProj2_iff {S : Multiset (ℕ × WithTop ℕ)} {b : WithTop ℕ} :
    b ∈ intervalProj2 S ↔ ∃ a : ℕ, (a, b) ∈ S := Iff.rfl

/-- Finite endpoint set `\Theta(S) = \mathrm{proj}_1(S) \cup (\mathrm{proj}_2(S) \setminus
\{+\infty\})` (`def:DistPI`). -/
@[expose] def intervalEndpoints (S : Multiset (ℕ × WithTop ℕ)) : Set ℕ :=
  intervalProj1 S ∪ {b : ℕ | (b : WithTop ℕ) ∈ intervalProj2 S}
lemma intervalEndpoints_def (S : Multiset (ℕ × WithTop ℕ)) :
    intervalEndpoints S = intervalProj1 S ∪ {b : ℕ | (b : WithTop ℕ) ∈ intervalProj2 S} := rfl
@[simp, grind =] lemma mem_intervalEndpoints_iff {S : Multiset (ℕ × WithTop ℕ)} {i : ℕ} :
    i ∈ intervalEndpoints S ↔
      (∃ b : WithTop ℕ, (i, b) ∈ S) ∨ (∃ a : ℕ, (a, (i : WithTop ℕ)) ∈ S) := Iff.rfl

/-- Every multiset of persistence intervals has a finite endpoint set `\Theta(S)`. -/
theorem finite_intervalEndpoints (S : Multiset (ℕ × WithTop ℕ)) :
    (intervalEndpoints S).Finite := by
  have h1 : (intervalProj1 S).Finite :=
    (S.map Prod.fst).toFinset.finite_toSet.subset fun a ⟨b, hab⟩ ↦
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨(a, b), hab, rfl⟩))
  have h2 : {b : ℕ | (b : WithTop ℕ) ∈ intervalProj2 S}.Finite :=
    ((S.map Prod.snd).toFinset.finite_toSet.preimage WithTop.coe_injective.injOn).subset
      fun b ⟨a, hab⟩ ↦
        Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨(a, b), hab, rfl⟩))
  exact h1.union h2

/-- Finite endpoints `\Theta(\mathcal{P}(L))` equal the filtration-weight image of `L.faces`. -/
theorem intervalEndpoints_persistenceIntervals {R L : PreAbstractSimplicialComplex V}
    (w : FlatFiltration R) (hLR : L ≤ R) :
    intervalEndpoints (w.persistenceIntervals hLR) = w.weight '' L.faces := by
  ext i; rw [mem_intervalEndpoints_iff, w.mem_endpoints_persistenceIntervals_iff hLR]; rfl

/-- The finite endpoint set `\Theta(\mathcal{P}(L))` of any subcomplex `L ≤ R` is finite. -/
theorem finite_intervalEndpoints_persistenceIntervals {R L : PreAbstractSimplicialComplex V}
    (w : FlatFiltration R) (hLR : L ≤ R) :
    (intervalEndpoints (w.persistenceIntervals hLR)).Finite :=
  finite_intervalEndpoints _

/-- Persistence distance `\hat{d}_C(P, Q) = |\Theta(P) ∆ \Theta(Q)|` (`def:DistPI`). -/
@[expose] noncomputable def persistenceDist (P Q : Multiset (ℕ × WithTop ℕ)) : ℝ :=
  ((symmDiff (intervalEndpoints P) (intervalEndpoints Q)).ncard : ℝ)
lemma persistenceDist_def (P Q : Multiset (ℕ × WithTop ℕ)) :
    persistenceDist P Q = ((symmDiff (intervalEndpoints P) (intervalEndpoints Q)).ncard : ℝ) :=
  rfl

/-- Nonnegativity of the persistence distance `persistenceDist`. -/
theorem persistenceDist_nonneg (P Q : Multiset (ℕ × WithTop ℕ)) : 0 ≤ persistenceDist P Q :=
  Nat.cast_nonneg _

/-- Reflexivity of the persistence distance: `\hat{d}_C(P, P) = 0`. -/
@[simp] theorem persistenceDist_self (P : Multiset (ℕ × WithTop ℕ)) : persistenceDist P P = 0 := by
  rw [persistenceDist_def, symmDiff_self, Set.bot_eq_empty, Set.ncard_empty, Nat.cast_zero]

/-- Symmetry of the persistence distance: `\hat{d}_C(P, Q) = \hat{d}_C(Q, P)`. -/
theorem persistenceDist_comm (P Q : Multiset (ℕ × WithTop ℕ)) :
    persistenceDist P Q = persistenceDist Q P := by
  rw [persistenceDist_def, persistenceDist_def, symmDiff_comm]

/-- Triangle inequality for the persistence distance `persistenceDist`. -/
theorem persistenceDist_triangle (P Q T : Multiset (ℕ × WithTop ℕ)) :
    persistenceDist P T ≤ persistenceDist P Q + persistenceDist Q T :=
  ncard_symmDiff_triangle (finite_intervalEndpoints P) (finite_intervalEndpoints Q)
    (finite_intervalEndpoints T)

/-- Isometric distance identity `\hat{d}_C(\mathcal{P}(K), \mathcal{P}(L)) = d_C(K, L)`
(`thrm:metrics`). -/
theorem persistenceDist_persistenceIntervals_eq_simplicialDist
    {R K L : PreAbstractSimplicialComplex V} (w : FlatFiltration R) (hKR : K ≤ R) (hLR : L ≤ R) :
    persistenceDist (w.persistenceIntervals hKR) (w.persistenceIntervals hLR) =
      simplicialDist K L := by
  have hinj_union : Set.InjOn w.weight (K.faces ∪ L.faces) :=
    w.weight_injOn.mono (Set.union_subset hKR hLR)
  have hinj_sd : Set.InjOn w.weight (symmDiff K.faces L.faces) := hinj_union.mono symmDiff_le_sup
  rw [persistenceDist_def, intervalEndpoints_persistenceIntervals,
    intervalEndpoints_persistenceIntervals, ← image_symmDiff_of_injOn hinj_union,
    hinj_sd.ncard_image, simplicialDist_def]

/-- Identity of indiscernibles for `persistenceDist` on induced persistence interval multisets
(`thrm:metrics`, via `corollary:Bijection`). -/
theorem persistenceDist_persistenceIntervals_eq_zero_iff
    {R K L : PreAbstractSimplicialComplex V} (w : FlatFiltration R) (hKR : K ≤ R) (hLR : L ≤ R) :
    persistenceDist (w.persistenceIntervals hKR) (w.persistenceIntervals hLR) = 0 ↔
      w.persistenceIntervals hKR = w.persistenceIntervals hLR := by
  rw [persistenceDist_persistenceIntervals_eq_simplicialDist w hKR hLR,
    simplicialDist_eq_zero_iff (w.finite_faces.subset hKR) (w.finite_faces.subset hLR),
    w.eq_iff_persistenceIntervals_eq hKR hLR]

end DistanceDefinitions

/-! ### 2. Filtration invariance, metric spaces, isometry, and inference -/

section MetricsAndInvariance

variable {V : Type u}

namespace FlatFiltration

/-- Any two flat filtrations on the same reference complex `R` have the same simplex count. -/
theorem numSimplices_eq {R : PreAbstractSimplicialComplex V} (w w' : FlatFiltration R) :
    w.numSimplices = w'.numSimplices :=
  w.numSimplices_eq_ncard.trans w'.numSimplices_eq_ncard.symm

/-- Index permutation on `Fin w.numSimplices` translating `w` into `w'` (`lemma:Invariance`). -/
def permBetween {R : PreAbstractSimplicialComplex V} (w w' : FlatFiltration R) :
    Equiv.Perm (Fin w.numSimplices) :=
  (w.equiv.symm.trans w'.equiv).trans (finCongr (w.numSimplices_eq w').symm)

private noncomputable def weightPermFun {R : PreAbstractSimplicialComplex V}
    (w w' : FlatFiltration R) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ w.numSimplices then w'.weight (w.simplexAt h.1 h.2) else i

private lemma weightPermFun_comp {R : PreAbstractSimplicialComplex V}
    (w w' : FlatFiltration R) (i : ℕ) : weightPermFun w' w (weightPermFun w w' i) = i := by
  by_cases h : 1 ≤ i ∧ i ≤ w.numSimplices
  · have hmem : w.simplexAt h.1 h.2 ∈ R := w.simplexAt_mem h.1 h.2
    have h1 : weightPermFun w w' i = w'.weight (w.simplexAt h.1 h.2) := by
      rw [weightPermFun, dite_eq_left h]
    have h' : 1 ≤ w'.weight (w.simplexAt h.1 h.2) ∧
        w'.weight (w.simplexAt h.1 h.2) ≤ w'.numSimplices :=
      ⟨w'.weight_pos_of_mem hmem, w'.weight_le_of_mem hmem⟩
    rw [h1, weightPermFun, dite_eq_left h', w'.simplexAt_weight hmem, w.weight_simplexAt h.1 h.2]
  · have h1 : weightPermFun w w' i = i := by rw [weightPermFun, dite_eq_right h]
    have h' : ¬ (1 ≤ i ∧ i ≤ w'.numSimplices) := (w.numSimplices_eq w') ▸ h
    rw [h1, weightPermFun, dite_eq_right h']

/-- Permutation `\pi` of `ℕ` supported on `[1, |R|]` with `\pi \circ w = w'` on `R`
(`lemma:Invariance`). -/
noncomputable def weightPerm {R : PreAbstractSimplicialComplex V} (w w' : FlatFiltration R) :
    Equiv.Perm ℕ where
  toFun := weightPermFun w w'
  invFun := weightPermFun w' w
  left_inv := weightPermFun_comp w w'
  right_inv := weightPermFun_comp w' w

/-- The weight permutation satisfies `\pi \circ w = w'` on all faces of `R`
(`lemma:Invariance`). -/
theorem weightPerm_weight {R : PreAbstractSimplicialComplex V} (w w' : FlatFiltration R)
    {σ : Finset V} (hσ : σ ∈ R) : w.weightPerm w' (w.weight σ) = w'.weight σ := by
  have h : 1 ≤ w.weight σ ∧ w.weight σ ≤ w.numSimplices :=
    ⟨w.weight_pos_of_mem hσ, w.weight_le_of_mem hσ⟩
  change weightPermFun w w' (w.weight σ) = w'.weight σ
  rw [weightPermFun, dite_eq_left h, w.simplexAt_weight hσ]

/-- The weight permutation transports `\Theta(\mathcal{P}_w(K))` onto
`\Theta(\mathcal{P}_{w'}(K))` (`lemma:Invariance`). -/
theorem image_weightPerm_intervalEndpoints {R K : PreAbstractSimplicialComplex V}
    (w w' : FlatFiltration R) (hKR : K ≤ R) :
    w.weightPerm w' '' intervalEndpoints (w.persistenceIntervals hKR) =
      intervalEndpoints (w'.persistenceIntervals hKR) := by
  rw [intervalEndpoints_persistenceIntervals, intervalEndpoints_persistenceIntervals,
    Set.image_image]
  exact Set.image_congr fun σ hσ ↦ w.weightPerm_weight w' (hKR hσ)

end FlatFiltration

/-- Lemma `lemma:Invariance` (`arXiv:2012.13039` §2.4): the persistence distance `\hat{d}_C` is
invariant under changing the flat filtration on the reference complex `R`. -/
theorem persistenceDist_flatFiltration_invariant {R K L : PreAbstractSimplicialComplex V}
    (w w' : FlatFiltration R) (hKR : K ≤ R) (hLR : L ≤ R) :
    persistenceDist (w.persistenceIntervals hKR) (w.persistenceIntervals hLR) =
      persistenceDist (w'.persistenceIntervals hKR) (w'.persistenceIntervals hLR) := by
  have hbij := (w.weightPerm w').injective
  rw [persistenceDist_def, persistenceDist_def, ← w.image_weightPerm_intervalEndpoints w' hKR,
    ← w.image_weightPerm_intervalEndpoints w' hLR, ← image_symmDiff_of_injOn hbij.injOn,
    Set.ncard_image_of_injective _ hbij]

/-- Family `\mathcal{S}` of labelled simplicial subcomplexes of a finite reference complex `R`,
endowed with the simplicial distance metric `d_C` (`thrm:metrics`). -/
@[ext]
structure SimplicialSubcomplexFamily (R : PreAbstractSimplicialComplex V) (hR : R.faces.Finite)
    (S : Set (PreAbstractSimplicialComplex V)) (hSR : ∀ K ∈ S, K ≤ R) where
  /-- Underlying simplicial complex in `S`. -/
  val : PreAbstractSimplicialComplex V
  /-- Membership proof `val ∈ S`. -/
  property : val ∈ S

/-- Metric space structure `(\mathcal{S}, d_C)` on subcomplexes of a finite reference complex
(`thrm:metrics`). -/
noncomputable instance instMetricSpaceSimplicialSubcomplexFamily
    {R : PreAbstractSimplicialComplex V} {hR : R.faces.Finite}
    {S : Set (PreAbstractSimplicialComplex V)} {hSR : ∀ K ∈ S, K ≤ R} :
    MetricSpace (SimplicialSubcomplexFamily R hR S hSR) where
  dist x y := simplicialDist x.val y.val
  dist_self x := simplicialDist_self x.val
  dist_comm x y := simplicialDist_comm x.val y.val
  dist_triangle x y z :=
    simplicialDist_triangle (hR.subset (hSR x.val x.property))
      (hR.subset (hSR y.val y.property)) (hR.subset (hSR z.val z.property))
  eq_of_dist_eq_zero {x y} h := SimplicialSubcomplexFamily.ext <|
    (simplicialDist_eq_zero_iff (hR.subset (hSR x.val x.property))
      (hR.subset (hSR y.val y.property))).mp h

@[simp] lemma SimplicialSubcomplexFamily.dist_eq {R : PreAbstractSimplicialComplex V}
    {hR : R.faces.Finite} {S : Set (PreAbstractSimplicialComplex V)} {hSR : ∀ K ∈ S, K ≤ R}
    (x y : SimplicialSubcomplexFamily R hR S hSR) : dist x y = simplicialDist x.val y.val := rfl

/-- Family `\mathcal{M}` of persistence interval multisets `\mathcal{P}(K)` for `K ∈ S` under a
flat filtration `w` on `R`, endowed with `\hat{d}_C` (`thrm:metrics`). -/
@[ext]
structure PersistenceIntervalFamily {R : PreAbstractSimplicialComplex V} (w : FlatFiltration R)
    (S : Set (PreAbstractSimplicialComplex V)) (hSR : ∀ K ∈ S, K ≤ R) where
  /-- Underlying multiset of persistence intervals. -/
  val : Multiset (ℕ × WithTop ℕ)
  /-- Witness that `val = w.persistenceIntervals (hSR K hK)` for some `K ∈ S`. -/
  property : ∃ K, ∃ hK : K ∈ S, val = w.persistenceIntervals (hSR K hK)

/-- Metric space structure `(\mathcal{M}, \hat{d}_C)` on induced persistence interval multisets
(`thrm:metrics`). -/
noncomputable instance instMetricSpacePersistenceIntervalFamily
    {R : PreAbstractSimplicialComplex V} {w : FlatFiltration R}
    {S : Set (PreAbstractSimplicialComplex V)} {hSR : ∀ K ∈ S, K ≤ R} :
    MetricSpace (PersistenceIntervalFamily w S hSR) where
  dist x y := persistenceDist x.val y.val
  dist_self x := persistenceDist_self x.val
  dist_comm x y := persistenceDist_comm x.val y.val
  dist_triangle x y z := persistenceDist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨K, hK, hx⟩ := x.property; obtain ⟨L, hL, hy⟩ := y.property
    change persistenceDist x.val y.val = 0 at h; rw [hx, hy] at h
    exact PersistenceIntervalFamily.ext (hx.trans
      (((persistenceDist_persistenceIntervals_eq_zero_iff w (hSR K hK) (hSR L hL)).mp h).trans
        hy.symm))

@[simp] lemma PersistenceIntervalFamily.dist_eq {R : PreAbstractSimplicialComplex V}
    {w : FlatFiltration R} {S : Set (PreAbstractSimplicialComplex V)} {hSR : ∀ K ∈ S, K ≤ R}
    (x y : PersistenceIntervalFamily w S hSR) : dist x y = persistenceDist x.val y.val := rfl

/-- Theorem `thrm:metrics` (`arXiv:2012.13039` §2.4): `K ↦ \mathcal{P}(K)` is a surjective
isometry between `(\mathcal{S}, d_C)` and `(\mathcal{M}, \hat{d}_C)`. -/
noncomputable def persistenceIsometryEquiv {R : PreAbstractSimplicialComplex V}
    (w : FlatFiltration R) (S : Set (PreAbstractSimplicialComplex V)) (hSR : ∀ K ∈ S, K ≤ R) :
    SimplicialSubcomplexFamily R w.finite_faces S hSR ≃ᵢ PersistenceIntervalFamily w S hSR :=
  IsometryEquiv.mk'
    (fun x ↦ ⟨w.persistenceIntervals (hSR x.val x.property), ⟨x.val, x.property, rfl⟩⟩)
    (fun y ↦ ⟨y.property.choose, y.property.choose_spec.choose⟩)
    (fun y ↦ PersistenceIntervalFamily.ext y.property.choose_spec.choose_spec.symm)
    (Isometry.of_dist_eq fun x y ↦
      persistenceDist_persistenceIntervals_eq_simplicialDist w
        (hSR x.val x.property) (hSR y.val y.property))

@[simp] lemma persistenceIsometryEquiv_apply {R : PreAbstractSimplicialComplex V}
    (w : FlatFiltration R) (S : Set (PreAbstractSimplicialComplex V)) (hSR : ∀ K ∈ S, K ≤ R)
    (x : SimplicialSubcomplexFamily R w.finite_faces S hSR) :
    (persistenceIsometryEquiv w S hSR x).val = w.persistenceIntervals (hSR x.val x.property) := by
  rfl

/-- Proposition `prop:infer` (`arXiv:2012.13039` §2.4): inferring `d_C(J, L)` from pairwise
symmetric differences through an intermediate model `K`. -/
theorem simplicialDist_infer (J K L : PreAbstractSimplicialComplex V) :
    simplicialDist J L =
      ((symmDiff (symmDiff J.faces K.faces) (symmDiff K.faces L.faces)).ncard : ℝ) := by
  rw [simplicialDist_def, symmDiff_assoc, symmDiff_symmDiff_cancel_left]

/-- Proposition `prop:infer` (`arXiv:2012.13039` §2.4): inferring `\hat{d}_C(P, T)` from pairwise
endpoint symmetric differences through an intermediate multiset `Q`. -/
theorem persistenceDist_infer (P Q T : Multiset (ℕ × WithTop ℕ)) :
    persistenceDist P T =
      ((symmDiff (symmDiff (intervalEndpoints P) (intervalEndpoints Q))
        (symmDiff (intervalEndpoints Q) (intervalEndpoints T))).ncard : ℝ) := by
  rw [persistenceDist_def, symmDiff_assoc, symmDiff_symmDiff_cancel_left]

/-- Proposition `prop:infer` (`arXiv:2012.13039` §2.4) specialized to induced persistence interval
multisets of subcomplexes `J, K, L ≤ R`. -/
theorem persistenceDist_persistenceIntervals_infer {R J K L : PreAbstractSimplicialComplex V}
    (w : FlatFiltration R) (hJR : J ≤ R) (hKR : K ≤ R) (hLR : L ≤ R) :
    persistenceDist (w.persistenceIntervals hJR) (w.persistenceIntervals hLR) =
      ((symmDiff
          (symmDiff (intervalEndpoints (w.persistenceIntervals hJR))
            (intervalEndpoints (w.persistenceIntervals hKR)))
          (symmDiff (intervalEndpoints (w.persistenceIntervals hKR))
            (intervalEndpoints (w.persistenceIntervals hLR)))).ncard : ℝ) :=
  persistenceDist_infer _ _ _

end MetricsAndInvariance

/-! ### 3. Shortlex order and shortlex filtration (`def:ShortlexOrder`, `def:ShortlexFilt`) -/

section ShortlexOrder

/-- Words (finite sequences) over an alphabet `α`, ordered by the shortlex order
(`def:ShortlexOrder`). -/
@[ext]
structure Shortlex (α : Type u) where
  /-- Underlying finite sequence of alphabet symbols. -/
  val : List α

/-- Total shortlex order on words over a linearly ordered alphabet (`def:ShortlexOrder`). -/
noncomputable instance instLinearOrderShortlex {α : Type u} [LinearOrder α] :
    LinearOrder (Shortlex α) :=
  LinearOrder.lift' (fun a : Shortlex α ↦ (toLex (a.val.length, a.val) : ℕ ×ₗ List α))
    fun _ _ h ↦ Shortlex.ext (congrArg (fun p : ℕ ×ₗ List α ↦ (ofLex p).2) h)

/-- Characterization of strict shortlex order (`def:ShortlexOrder`): shorter words precede longer
words, and equal-length words are compared lexicographically. -/
theorem shortlex_lt_iff {α : Type u} [LinearOrder α] {a b : Shortlex α} :
    a < b ↔ a.val.length < b.val.length ∨
      (a.val.length = b.val.length ∧ List.Lex (· < ·) a.val b.val) := by
  change (toLex (a.val.length, a.val) : ℕ ×ₗ List α) < toLex (b.val.length, b.val) ↔ _
  exact Prod.Lex.toLex_lt_toLex

/-- Bridge identifying strict order on `Shortlex α` with Mathlib's `List.Shortlex (· < ·)`. -/
theorem shortlex_lt_iff_listShortlex {α : Type u} [LinearOrder α] {a b : Shortlex α} :
    a < b ↔ List.Shortlex (· < ·) a.val b.val :=
  shortlex_lt_iff.trans List.shortlex_def.symm

/-- Characterization of non-strict shortlex order (`def:ShortlexOrder`). -/
theorem shortlex_le_iff {α : Type u} [LinearOrder α] {a b : Shortlex α} :
    a ≤ b ↔ a.val.length < b.val.length ∨
      (a.val.length = b.val.length ∧ (List.Lex (· < ·) a.val b.val ∨ a.val = b.val)) := by
  rw [le_iff_lt_or_eq, shortlex_lt_iff]
  exact ⟨fun h ↦ h.elim (fun h ↦ h.elim Or.inl fun ⟨hl, hx⟩ ↦ Or.inr ⟨hl, Or.inl hx⟩)
      fun h ↦ h ▸ Or.inr ⟨rfl, Or.inr rfl⟩,
    fun h ↦ h.elim (fun hl ↦ Or.inl (Or.inl hl)) fun ⟨hl, hx⟩ ↦
      hx.elim (fun hlex ↦ Or.inl (Or.inr ⟨hl, hlex⟩)) fun heq ↦ Or.inr (Shortlex.ext heq)⟩

/-- Finite sets over a linearly ordered vertex type `α`, ordered by shortlex order on their
increasingly sorted vertex lists (`def:ShortlexOrder`, `def:ShortlexFilt`). -/
@[ext]
structure ShortlexFinset (α : Type u) where
  /-- Underlying finite set of vertices. -/
  val : Finset α

/-- Total shortlex order on finite vertex sets (simplices) (`def:ShortlexFilt`). -/
noncomputable instance instLinearOrderShortlexFinset {α : Type u} [LinearOrder α] :
    LinearOrder (ShortlexFinset α) :=
  LinearOrder.lift' (fun s : ShortlexFinset α ↦ Shortlex.mk (s.val.sort (· ≤ ·))) fun _ _ h ↦
    ShortlexFinset.ext <| by
      have hfs := congrArg List.toFinset (congrArg Shortlex.val h)
      simpa only [Finset.sort_toFinset] using hfs

/-- Strict shortlex comparison on finite sets (`def:ShortlexFilt`). -/
theorem shortlexFinset_lt_iff {α : Type u} [LinearOrder α] {s t : ShortlexFinset α} :
    s < t ↔ s.val.card < t.val.card ∨
      (s.val.card = t.val.card ∧ List.Lex (· < ·) (s.val.sort (· ≤ ·)) (t.val.sort (· ≤ ·))) := by
  change Shortlex.mk (s.val.sort (· ≤ ·)) < Shortlex.mk (t.val.sort (· ≤ ·)) ↔ _
  rw [shortlex_lt_iff]; simp only [Finset.length_sort]

/-- Proper subsets precede strictly larger finite sets in the shortlex order (`def:ShortlexFilt`).
-/
theorem shortlexFinset_lt_of_ssubset {α : Type u} [LinearOrder α] {τ σ : Finset α}
    (h : τ ⊂ σ) : ShortlexFinset.mk τ < ShortlexFinset.mk σ :=
  shortlexFinset_lt_iff.mpr (Or.inl (Finset.card_lt_card h))

private noncomputable def shortlexFinsetEquiv {α : Type u} [LinearOrder α]
    {R : PreAbstractSimplicialComplex α} (hR : R.faces.Finite) :
    R.faces ≃ (hR.toFinset.image ShortlexFinset.mk) where
  toFun σ := ⟨ShortlexFinset.mk σ.1, Finset.mem_image.mpr ⟨σ.1, hR.mem_toFinset.mpr σ.2, rfl⟩⟩
  invFun s := ⟨s.1.val, by
    rcases Finset.mem_image.mp s.2 with ⟨τ, hτ, hEq⟩; exact hEq ▸ hR.mem_toFinset.mp hτ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The shortlex flat filtration on a finite simplicial precomplex `R` (`def:ShortlexFilt`). -/
noncomputable def shortlexFlatFiltration {α : Type u} [LinearOrder α]
    {R : PreAbstractSimplicialComplex α} (hR : R.faces.Finite) : FlatFiltration R where
  numSimplices := (hR.toFinset.image ShortlexFinset.mk).card
  equiv := (shortlexFinsetEquiv hR).trans
    ((hR.toFinset.image ShortlexFinset.mk).orderIsoOfFin rfl).symm.toEquiv
  strict_face_mono' := fun {σ τ} hτσ ↦ by
    change ((hR.toFinset.image ShortlexFinset.mk).orderIsoOfFin rfl).symm
        (shortlexFinsetEquiv hR τ) <
      ((hR.toFinset.image ShortlexFinset.mk).orderIsoOfFin rfl).symm
        (shortlexFinsetEquiv hR σ)
    rw [OrderIso.lt_iff_lt]; exact shortlexFinset_lt_of_ssubset hτσ

/-- Weight comparison under `shortlexFlatFiltration` coincides with `ShortlexFinset` order on
all faces of `R` (`def:ShortlexFilt`). -/
theorem shortlexFlatFiltration_weight_lt_iff {α : Type u} [LinearOrder α]
    {R : PreAbstractSimplicialComplex α} (hR : R.faces.Finite) {τ σ : Finset α}
    (hτ : τ ∈ R) (hσ : σ ∈ R) :
    (shortlexFlatFiltration hR).weight τ < (shortlexFlatFiltration hR).weight σ ↔
      ShortlexFinset.mk τ < ShortlexFinset.mk σ := by
  rw [(shortlexFlatFiltration hR).weight_of_mem hτ, (shortlexFlatFiltration hR).weight_of_mem hσ,
    Nat.add_lt_add_iff_right]
  change ((hR.toFinset.image ShortlexFinset.mk).orderIsoOfFin rfl).symm
      (shortlexFinsetEquiv hR ⟨τ, hτ⟩) <
    ((hR.toFinset.image ShortlexFinset.mk).orderIsoOfFin rfl).symm
      (shortlexFinsetEquiv hR ⟨σ, hσ⟩) ↔ _
  rw [OrderIso.lt_iff_lt]; rfl

private lemma strictMono_fin_eq_id {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    ∀ i : Fin n, g i = i := by
  have hle : ∀ k (hk : k < n), k ≤ (g ⟨k, hk⟩ : ℕ) := fun k ↦ by
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have := ih (by omega)
      have : (g ⟨k, by omega⟩ : ℕ) < (g ⟨k + 1, hk⟩ : ℕ) := hg (Fin.mk_lt_mk.mpr (by omega))
      omega
  have hge : ∀ d (hd : d < n), (g ⟨n - 1 - d, by omega⟩ : ℕ) ≤ n - 1 - d := fun d ↦ by
    induction d with
    | zero => intro hd; have := (g ⟨n - 1 - 0, by omega⟩).isLt; omega
    | succ d ih =>
      intro hd; have := ih (by omega)
      have : (g ⟨n - 1 - (d + 1), by omega⟩ : ℕ) < (g ⟨n - 1 - d, by omega⟩ : ℕ) :=
        hg (Fin.mk_lt_mk.mpr (by omega))
      omega
  intro i; have hi := i.isLt
  have h1 : i.1 ≤ (g i : ℕ) := hle i.1 hi
  have h2 := hge (n - 1 - i.1) (by omega)
  have hsub : n - 1 - (n - 1 - i.1) = i.1 := by omega
  have heq : (⟨n - 1 - (n - 1 - i.1), by omega⟩ : Fin n) = i := Fin.ext hsub
  rw [heq, hsub] at h2; exact Fin.ext (le_antisymm h2 h1)

private lemma flatFiltration_weight_eq_of_enum {V : Type u}
    {R : PreAbstractSimplicialComplex V} (w : FlatFiltration R) {n : ℕ} (f : Fin n → Finset V)
    (hf_mem : ∀ i, f i ∈ R) (hf_surj : ∀ σ ∈ R, ∃ i, f i = σ)
    (hf_mono : ∀ i j : Fin n, i < j → w.weight (f i) < w.weight (f j)) :
    w.numSimplices = n ∧ ∀ i : Fin n, w.weight (f i) = (i : ℕ) + 1 := by
  have hf_inj : Function.Injective f := fun i j h ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ((hf_mono i j hlt).ne (congrArg w.weight h)).elim
    · rfl
    · exact ((hf_mono j i hgt).ne (congrArg w.weight h.symm)).elim
  let ef : Fin n ≃ R.faces := Equiv.ofBijective (fun i ↦ ⟨f i, hf_mem i⟩)
    ⟨fun _ _ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨σ, hσ⟩ ↦
      let ⟨i, hi⟩ := hf_surj σ hσ; ⟨i, Subtype.ext hi⟩⟩
  have hN : w.numSimplices = n := by
    have hc := Fintype.card_congr (ef.trans w.equiv)
    simp only [Fintype.card_fin] at hc; exact hc.symm
  refine ⟨hN, fun i ↦ ?_⟩
  let g : Fin n → Fin n := fun j ↦ (w.equiv ⟨f j, hf_mem j⟩).cast hN
  have hg : StrictMono g := fun j k hjk ↦ by
    have hw := hf_mono j k hjk
    rw [w.weight_of_mem (hf_mem j), w.weight_of_mem (hf_mem k)] at hw
    change (g j : ℕ) < (g k : ℕ); simp only [g, Fin.val_cast]; omega
  rw [w.weight_of_mem (hf_mem i)]
  simpa [g] using congrArg Fin.val (strictMono_fin_eq_id hg i)

/-- Full 1-skeleton reference complex `R^(1)({0, 1, 2})` on `Fin 3`. -/
@[expose] def fin3RefComplex : PreAbstractSimplicialComplex (Fin 3) :=
  referenceComplex (Set.univ : Set (Fin 3)) 1

/-- `fin3RefComplex` has finitely many faces. -/
theorem finite_faces_fin3RefComplex : fin3RefComplex.faces.Finite :=
  finite_faces_referenceComplex Set.finite_univ 1
/-- The shortlex flat filtration on `fin3RefComplex`. -/
noncomputable def fin3Shortlex : FlatFiltration fin3RefComplex :=
  shortlexFlatFiltration finite_faces_fin3RefComplex
lemma fin3Shortlex_def : fin3Shortlex = shortlexFlatFiltration finite_faces_fin3RefComplex := by
  rfl

private def fin3Faces : Fin 6 → Finset (Fin 3)
  | 0 => {0} | 1 => {1} | 2 => {2} | 3 => {0, 1} | 4 => {0, 2} | 5 => {1, 2}

private lemma finset_fin3_card_le_two {σ : Finset (Fin 3)} (hne : σ.Nonempty) (hc : σ.card ≤ 2) :
    σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {0, 1} ∨ σ = {0, 2} ∨ σ = {1, 2} := by
  revert hne hc; revert σ; decide

private lemma finset_sort_pair_fin3 {a b : Fin 3} (hab : a < b) :
    ({a, b} : Finset (Fin 3)).sort (· ≤ ·) = [a, b] := by
  rw [Finset.sort_insert (· ≤ ·) (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hab.le)
    (by simp [hab.ne]), Finset.sort_singleton]

private lemma fin3Shortlex_enum :
    fin3Shortlex.numSimplices = 6 ∧
      ∀ i : Fin 6, fin3Shortlex.weight (fin3Faces i) = (i : ℕ) + 1 := by
  have hmem : ∀ i : Fin 6, fin3Faces i ∈ fin3RefComplex := fun i ↦ by
    fin_cases i <;> exact mem_referenceComplex_iff.mpr ⟨by decide, Set.subset_univ _, by decide⟩
  have hsurj : ∀ σ ∈ fin3RefComplex, ∃ i : Fin 6, fin3Faces i = σ := fun σ hσ ↦ by
    rcases mem_referenceComplex_iff.mp hσ with ⟨hne, _, hc⟩
    rcases finset_fin3_card_le_two hne hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩
  have hmono : ∀ i j : Fin 6, i < j →
      ShortlexFinset.mk (fin3Faces i) < ShortlexFinset.mk (fin3Faces j) :=
    Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
      fin_cases k
      · change ShortlexFinset.mk {0} < ShortlexFinset.mk {1}
        exact shortlexFinset_lt_iff.mpr (Or.inr ⟨by decide, by
          rw [Finset.sort_singleton, Finset.sort_singleton, List.lex_singleton_iff]; decide⟩)
      · change ShortlexFinset.mk {1} < ShortlexFinset.mk {2}
        exact shortlexFinset_lt_iff.mpr (Or.inr ⟨by decide, by
          rw [Finset.sort_singleton, Finset.sort_singleton, List.lex_singleton_iff]; decide⟩)
      · change ShortlexFinset.mk {2} < ShortlexFinset.mk {0, 1}
        exact shortlexFinset_lt_iff.mpr (Or.inl (by decide))
      · change ShortlexFinset.mk {0, 1} < ShortlexFinset.mk {0, 2}
        exact shortlexFinset_lt_iff.mpr (Or.inr ⟨by decide, by
          rw [finset_sort_pair_fin3 (by decide), finset_sort_pair_fin3 (by decide)]
          exact List.Lex.cons (List.Lex.rel (by decide))⟩)
      · change ShortlexFinset.mk {0, 2} < ShortlexFinset.mk {1, 2}
        exact shortlexFinset_lt_iff.mpr (Or.inr ⟨by decide, by
          rw [finset_sort_pair_fin3 (by decide), finset_sort_pair_fin3 (by decide)]
          exact List.Lex.rel (by decide)⟩)
  exact flatFiltration_weight_eq_of_enum fin3Shortlex fin3Faces hmem hsurj fun i j hij ↦
    (shortlexFlatFiltration_weight_lt_iff finite_faces_fin3RefComplex (hmem i) (hmem j)).mpr
      (hmono i j hij)

/-- Remark (`arXiv:2012.13039` §3.2): extending `{0, 1}` to `{0, 1, 2}` shows that the shortlex
filtration on the extended reference complex need not extend the shortlex filtration on the
smaller reference complex (`{0, 1}` moves from weight `≤ 3` to `4`). -/
theorem not_shortlex_extension_fin3 :
    let R₀ := referenceComplex ({0, 1} : Set (Fin 3)) 1
    let hR₀ : R₀.faces.Finite := finite_faces_referenceComplex (Set.toFinite _) 1
    ¬ (shortlexFlatFiltration hR₀).IsExtension
        (shortlexFlatFiltration finite_faces_fin3RefComplex)
        (referenceComplex_mono_components (Set.subset_univ _) 1) := by
  intro R₀ hR₀ hExt
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ R₀ :=
    mem_referenceComplex_iff.mpr ⟨by decide, by simp, by decide⟩
  let S₀ : Finset (Finset (Fin 3)) := {{0}, {1}, {0, 1}}
  have hsub : R₀.faces ⊆ (S₀ : Set (Finset (Fin 3))) := fun σ hσ ↦ by
    rcases mem_referenceComplex_iff.mp hσ with ⟨hne, hs, hc⟩
    rcases finset_fin3_card_le_two hne hc with rfl | rfl | rfl | rfl | rfl | rfl
    · simp [S₀]
    · simp [S₀]
    · have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hs (by simp); simp at this
    · simp [S₀]
    · have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hs (by simp); simp at this
    · have : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hs (by simp); simp at this
  have hle3 : (shortlexFlatFiltration hR₀).weight ({0, 1} : Finset (Fin 3)) ≤ 3 := by
    have h1 := (shortlexFlatFiltration hR₀).weight_le_of_mem h01
    have h2 : (shortlexFlatFiltration hR₀).numSimplices ≤ 3 := by
      rw [(shortlexFlatFiltration hR₀).numSimplices_eq_ncard]
      exact (Set.ncard_le_ncard hsub S₀.finite_toSet).trans (by
        rw [Set.ncard_coe_finset]; decide)
    omega
  have heq := (FlatFiltration.isExtension_iff.mp hExt) {0, 1} h01
  have hw4 : fin3Shortlex.weight ({0, 1} : Finset (Fin 3)) = 4 := fin3Shortlex_enum.2 3
  change fin3Shortlex.weight {0, 1} = (shortlexFlatFiltration hR₀).weight {0, 1} at heq; omega

end ShortlexOrder

/-! ### 4. Compiling counterexample to the Submodel Proposition finite-interval claim -/

section SubmodelCounterexample

private def kFacesFin3 : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {1, 2}}
private def lFacesFin3 : Finset (Finset (Fin 3)) := {{0}, {1}, {2}, {0, 2}, {1, 2}}

/-- Subcomplex `K` on `Fin 3` with vertices `{0}, {1}, {2}` and single edge `{1, 2}`. -/
def submodelCounterexK : PreAbstractSimplicialComplex (Fin 3) where
  faces := (kFacesFin3 : Set (Finset (Fin 3)))
  isRelLowerSet_faces := fun σ hσ ↦ by
    change σ ∈ kFacesFin3 at hσ
    change σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ kFacesFin3
    revert hσ; revert σ; decide

/-- Subcomplex `L` on `Fin 3` with vertices `{0}, {1}, {2}` and edges `{0, 2}, {1, 2}`. -/
def submodelCounterexL : PreAbstractSimplicialComplex (Fin 3) where
  faces := (lFacesFin3 : Set (Finset (Fin 3)))
  isRelLowerSet_faces := fun σ hσ ↦ by
    change σ ∈ lFacesFin3 at hσ
    change σ.Nonempty ∧ ∀ τ, τ ⊆ σ → τ.Nonempty → τ ∈ lFacesFin3
    revert hσ; revert σ; decide

@[simp] lemma mem_submodelCounterexK_iff {σ : Finset (Fin 3)} :
    σ ∈ submodelCounterexK ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {1, 2} := by
  change σ ∈ kFacesFin3 ↔ _; revert σ; decide
@[simp] lemma mem_submodelCounterexL_iff {σ : Finset (Fin 3)} :
    σ ∈ submodelCounterexL ↔ σ = {0} ∨ σ = {1} ∨ σ = {2} ∨ σ = {0, 2} ∨ σ = {1, 2} := by
  change σ ∈ lFacesFin3 ↔ _; revert σ; decide

/-- Subcomplex inclusion `submodelCounterexK ≤ submodelCounterexL`. -/
theorem submodelCounterexK_le_L : submodelCounterexK ≤ submodelCounterexL := fun σ hσ ↦ by
  change σ ∈ kFacesFin3 at hσ; change σ ∈ lFacesFin3; revert hσ; revert σ; decide

/-- Subcomplex inclusion `submodelCounterexL ≤ fin3RefComplex`. -/
theorem submodelCounterexL_le_R : submodelCounterexL ≤ fin3RefComplex := fun σ hσ ↦ by
  change σ ∈ lFacesFin3 at hσ
  refine mem_referenceComplex_iff.mpr ⟨?_, Set.subset_univ _, ?_⟩ <;> (revert hσ; revert σ; decide)

/-- Subcomplex inclusion `submodelCounterexK ≤ fin3RefComplex`. -/
theorem submodelCounterexK_le_R : submodelCounterexK ≤ fin3RefComplex :=
  submodelCounterexK_le_L.trans submodelCounterexL_le_R

/-- Explicit shortlex weights on `fin3RefComplex`: `{0}↦1, {1}↦2, {2}↦3, {0,1}↦4, {0,2}↦5,
{1,2}↦6`. -/
theorem fin3Shortlex_weights :
    fin3Shortlex.numSimplices = 6 ∧ fin3Shortlex.weight ({0} : Finset (Fin 3)) = 1 ∧
      fin3Shortlex.weight ({1} : Finset (Fin 3)) = 2 ∧
      fin3Shortlex.weight ({2} : Finset (Fin 3)) = 3 ∧
      fin3Shortlex.weight ({0, 1} : Finset (Fin 3)) = 4 ∧
      fin3Shortlex.weight ({0, 2} : Finset (Fin 3)) = 5 ∧
      fin3Shortlex.weight ({1, 2} : Finset (Fin 3)) = 6 :=
  ⟨fin3Shortlex_enum.1, fin3Shortlex_enum.2 0, fin3Shortlex_enum.2 1, fin3Shortlex_enum.2 2,
    fin3Shortlex_enum.2 3, fin3Shortlex_enum.2 4, fin3Shortlex_enum.2 5⟩

private lemma zmodTwoBoundary_edge {V : Type u} [DecidableEq V]
    {R : PreAbstractSimplicialComplex V} {u v : V} (huv : u ≠ v) (he : ({u, v} : Finset V) ∈ R) :
    let su : R.Simplex 0 := ⟨{u}, R.singleton_mem_of_mem he (by simp), Finset.card_singleton u⟩
    let sv : R.Simplex 0 := ⟨{v}, R.singleton_mem_of_mem he (by simp), Finset.card_singleton v⟩
    let euv : R.Simplex 1 := ⟨{u, v}, he, Finset.card_pair huv⟩
    R.zmodTwoBoundary 0 (Finsupp.single euv 1) = Finsupp.single su 1 + Finsupp.single sv 1 := by
  intro su sv euv
  have hsu_ne_sv : su ≠ sv := fun h ↦ huv (Finset.singleton_injective (congrArg Subtype.val h))
  ext τ; rw [PreAbstractSimplicialComplex.zmodTwoBoundary_single, one_smul, Finsupp.add_apply]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp τ.2.2
  by_cases hxu : x = u
  · have hτu : τ = su := Subtype.ext (hx.trans (hxu ▸ rfl))
    rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_subset
        (by rw [hτu]; change ({u} : Finset V) ⊆ {u, v}; simp),
      hτu, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hsu_ne_sv, add_zero]
  · by_cases hxv : x = v
    · have hτv : τ = sv := Subtype.ext (hx.trans (hxv ▸ rfl))
      rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_subset
          (by rw [hτv]; change ({v} : Finset V) ⊆ {u, v}; simp),
        hτv, Finsupp.single_eq_of_ne hsu_ne_sv.symm, Finsupp.single_eq_same, zero_add]
    · have hτu : τ ≠ su := fun h ↦ hxu (Finset.singleton_injective
        (hx.symm.trans (congrArg Subtype.val h)))
      have hτv : τ ≠ sv := fun h ↦ hxv (Finset.singleton_injective
        (hx.symm.trans (congrArg Subtype.val h)))
      have hnot : ¬ (τ.1 ⊆ euv.1) := fun hsub ↦ by
        rcases Finset.mem_insert.mp (hsub (hx ▸ Finset.mem_singleton_self x)) with rfl | hmem
        · exact hxu rfl
        · exact hxv (Finset.mem_singleton.mp hmem)
      rw [PreAbstractSimplicialComplex.zmodTwoBoundaryCell_apply_of_not_subset hnot,
        Finsupp.single_eq_of_ne hτu, Finsupp.single_eq_of_ne hτv, add_zero]

private def s2Fin3 : fin3RefComplex.Simplex 0 :=
  ⟨{2}, mem_referenceComplex_iff.mpr ⟨by decide, Set.subset_univ _, by decide⟩, by decide⟩

private lemma ambientCycles_step3_fin3 {M : PreAbstractSimplicialComplex (Fin 3)}
    (hMR : M ≤ fin3RefComplex) (h2M : ({2} : Finset (Fin 3)) ∈ M) :
    ambientCycles (fin3Shortlex.inducedSublevel_le hMR 3) 0 =
      ambientCycles (fin3Shortlex.inducedSublevel_le hMR 2) 0 ⊔
        Submodule.span (ZMod 2) {Finsupp.single s2Fin3 (1 : ZMod 2)} := by
  obtain ⟨hN, _, _, hw2, _, _, _⟩ := fin3Shortlex_weights
  have h3le : 3 ≤ fin3Shortlex.numSimplices := by omega
  have hsat : fin3Shortlex.simplexAt (i := 3) (by omega) h3le = {2} :=
    fin3Shortlex.weight_injOn (fin3Shortlex.simplexAt_mem (by omega) h3le) s2Fin3.2.1
      ((fin3Shortlex.weight_simplexAt (by omega) h3le).trans hw2.symm)
  have hExt : IsSingleSimplexExtension (fin3Shortlex.inducedSublevel hMR 2)
      (fin3Shortlex.inducedSublevel hMR 3) {2} :=
    hsat ▸ fin3Shortlex.inducedSublevel_step_mem hMR (i := 3) (by omega) h3le (hsat.symm ▸ h2M)
  have hcard : ({2} : Finset (Fin 3)).card = 0 + 1 := by decide
  have hgen := (ambientCycles_eq_sup_span_of_mem_cycles hExt
    (fin3Shortlex.inducedSublevel_le hMR 2) (fin3Shortlex.inducedSublevel_le hMR 3) hcard
    (Submodule.zero_mem _) trivial).2.2
  have hpt : (⟨{2}, (fin3Shortlex.inducedSublevel_le hMR 3) hExt.2.1, hcard⟩ :
      fin3RefComplex.Simplex 0) = s2Fin3 := Subtype.ext rfl
  simpa only [add_zero, hpt] using hgen

private lemma survivalDiff_fin3_eq_one_of_no_edges {M : PreAbstractSimplicialComplex (Fin 3)}
    (hMR : M ≤ fin3RefComplex) (h2M : ({2} : Finset (Fin 3)) ∈ M) {j : ℕ} (h3j : 3 ≤ j)
    (hnoEdge : ∀ σ ∈ M, σ.card = 2 → j < fin3Shortlex.weight σ) :
    fin3Shortlex.survivalDiff hMR 0 3 j (by omega) h3j = 1 := by
  classical
  obtain ⟨_, _, _, hw2, _, _, _⟩ := fin3Shortlex_weights
  have hBbot : ambientBoundaries (fin3Shortlex.inducedSublevel_le hMR j) 0 = ⊥ := by
    have hCbot : ambientChains (fin3Shortlex.inducedSublevel_le hMR j) 1 = ⊥ :=
      le_bot_iff.mp fun c hc ↦ (Submodule.mem_bot (ZMod 2)).mpr <| Finsupp.ext fun σ ↦ by
        by_contra hne
        have hmem := (mem_ambientChains_iff (fin3Shortlex.inducedSublevel_le hMR j)).mp hc σ hne
        have := hnoEdge σ.1 hmem.1 σ.2.2; have := hmem.2; omega
    rw [ambientBoundaries_eq_map_boundary, hCbot, Submodule.map_bot]
  rw [fin3Shortlex.survivalDiff_eq_ite_of_cycle_generator hMR 0 3 j (by omega) h3j
      (ambientCycles_step3_fin3 hMR h2M), hBbot, sup_bot_eq, ite_eq_right]
  intro hmem
  have hch := ambientCycles_le_ambientChains (fin3Shortlex.inducedSublevel_le hMR 2) 0 hmem
  have h2in := (mem_ambientChains_iff (fin3Shortlex.inducedSublevel_le hMR 2)).mp hch s2Fin3
    (by rw [Finsupp.single_eq_same]; decide)
  have hle : fin3Shortlex.weight {2} ≤ 2 := h2in.2; omega

private lemma survivalDiff_fin3_eq_zero_of_edge {M : PreAbstractSimplicialComplex (Fin 3)}
    (hMR : M ≤ fin3RefComplex) (h2M : ({2} : Finset (Fin 3)) ∈ M) {u : Fin 3} (hu2 : u ≠ 2)
    (huM : ({u} : Finset (Fin 3)) ∈ M) (heM : ({u, 2} : Finset (Fin 3)) ∈ M)
    (hwu : fin3Shortlex.weight {u} ≤ 2) {j : ℕ} (h3j : 3 ≤ j)
    (hwe : fin3Shortlex.weight {u, 2} ≤ j) :
    fin3Shortlex.survivalDiff hMR 0 3 j (by omega) h3j = 0 := by
  classical
  let su : fin3RefComplex.Simplex 0 := ⟨{u}, hMR huM, Finset.card_singleton u⟩
  let eu2 : fin3RefComplex.Simplex 1 := ⟨{u, 2}, hMR heM, Finset.card_pair hu2⟩
  rw [fin3Shortlex.survivalDiff_eq_ite_of_cycle_generator hMR 0 3 j (by omega) h3j
      (ambientCycles_step3_fin3 hMR h2M), ite_eq_left]
  have hsu_mem : Finsupp.single su (1 : ZMod 2) ∈
      ambientCycles (fin3Shortlex.inducedSublevel_le hMR 2) 0 := by
    rw [ambientCycles_eq_inf_ambientChains, cyclesSubmodule_zero, inf_top_eq, mem_ambientChains_iff]
    intro τ hne
    exact (by by_contra h; exact hne (Finsupp.single_eq_of_ne h) : τ = su) ▸ ⟨huM, hwu⟩
  have hbd_mem : Finsupp.single su (1 : ZMod 2) + Finsupp.single s2Fin3 (1 : ZMod 2) ∈
      ambientBoundaries (fin3Shortlex.inducedSublevel_le hMR j) 0 := by
    rw [ambientBoundaries_eq_map_boundary]
    refine ⟨Finsupp.single eu2 (1 : ZMod 2), ?_, zmodTwoBoundary_edge hu2 (hMR heM)⟩
    rw [SetLike.mem_coe, mem_ambientChains_iff]; intro τ hne
    exact (by by_contra h; exact hne (Finsupp.single_eq_of_ne h) : τ = eu2) ▸ ⟨heM, hwe⟩
  have hz_eq : Finsupp.single s2Fin3 (1 : ZMod 2) =
      Finsupp.single su (1 : ZMod 2) +
        (Finsupp.single su (1 : ZMod 2) + Finsupp.single s2Fin3 (1 : ZMod 2)) := by
    have h2 : ∀ x y : ZMod 2, x + (x + y) = y := by decide
    ext τ; simp only [Finsupp.add_apply]; exact (h2 _ _).symm
  rw [hz_eq]; exact Submodule.add_mem_sup hsu_mem hbd_mem

/-- Explicit compiling counterexample to the finite-interval clause of the Submodel Proposition
(`arXiv:2012.13039` §2.3): for `submodelCounterexK ≤ submodelCounterexL ≤ fin3RefComplex` under
`fin3Shortlex`, `(3, 6) ∈ P_0(K)` dies earlier as `(3, 5) ∈ P_0(L)`, so `(3, 6) ∉ P_0(L)` and the
finite submultiset of `P_0(K)` is not a submultiset of `P_0(L)`. -/
theorem submodel_finite_intervals_counterexample :
    submodelCounterexK ≤ submodelCounterexL ∧
      (3, (6 : WithTop ℕ)) ∈ fin3Shortlex.persistenceIntervalsDim submodelCounterexK_le_R 0 ∧
      (3, (6 : WithTop ℕ)) ∉ fin3Shortlex.persistenceIntervalsDim submodelCounterexL_le_R 0 ∧
      (3, (5 : WithTop ℕ)) ∈ fin3Shortlex.persistenceIntervalsDim submodelCounterexL_le_R 0 ∧
      ¬ ((fin3Shortlex.persistenceIntervalsDim submodelCounterexK_le_R 0).filter
            fun p ↦ p.2 ≠ ⊤) ≤
          fin3Shortlex.persistenceIntervalsDim submodelCounterexL_le_R 0 := by
  obtain ⟨hN, hw0, hw1, _, _, hw02, hw12⟩ := fin3Shortlex_weights
  have h2K : ({2} : Finset (Fin 3)) ∈ submodelCounterexK := by
    change ({2} : Finset (Fin 3)) ∈ kFacesFin3; decide
  have h2L : ({2} : Finset (Fin 3)) ∈ submodelCounterexL := submodelCounterexK_le_L h2K
  have hK35 : fin3Shortlex.survivalDiff submodelCounterexK_le_R 0 3 5 (by omega) (by omega) = 1 :=
    survivalDiff_fin3_eq_one_of_no_edges submodelCounterexK_le_R h2K (by omega) fun σ hσ hc ↦ by
      change σ ∈ kFacesFin3 at hσ
      have h12 : σ = {1, 2} := by revert hσ hc; revert σ; decide
      rw [h12]; omega
  have hK36 : fin3Shortlex.survivalDiff submodelCounterexK_le_R 0 3 6 (by omega) (by omega) = 0 :=
    survivalDiff_fin3_eq_zero_of_edge submodelCounterexK_le_R h2K (by decide : (1 : Fin 3) ≠ 2)
      (by change ({1} : Finset (Fin 3)) ∈ kFacesFin3; decide)
      (by change ({1, 2} : Finset (Fin 3)) ∈ kFacesFin3; decide) (by omega) (by omega) (by omega)
  have hL34 : fin3Shortlex.survivalDiff submodelCounterexL_le_R 0 3 4 (by omega) (by omega) = 1 :=
    survivalDiff_fin3_eq_one_of_no_edges submodelCounterexL_le_R h2L (by omega) fun σ hσ hc ↦ by
      change σ ∈ lFacesFin3 at hσ
      have he : σ = {0, 2} ∨ σ = {1, 2} := by revert hσ hc; revert σ; decide
      rcases he with rfl | rfl <;> omega
  have hL35 : fin3Shortlex.survivalDiff submodelCounterexL_le_R 0 3 5 (by omega) (by omega) = 0 :=
    survivalDiff_fin3_eq_zero_of_edge submodelCounterexL_le_R h2L (by decide : (0 : Fin 3) ≠ 2)
      (by change ({0} : Finset (Fin 3)) ∈ lFacesFin3; decide)
      (by change ({0, 2} : Finset (Fin 3)) ∈ lFacesFin3; decide) (by omega) (by omega) (by omega)
  have hL36 : fin3Shortlex.survivalDiff submodelCounterexL_le_R 0 3 6 (by omega) (by omega) = 0 :=
    Nat.eq_zero_of_le_zero <| (fin3Shortlex.survivalDiff_antitone submodelCounterexL_le_R 0 3
      (by omega) (by omega : 3 ≤ 5) (by omega : 5 ≤ 6)).trans (by omega)
  have hmemK36 :
      (3, (6 : WithTop ℕ)) ∈ fin3Shortlex.persistenceIntervalsDim submodelCounterexK_le_R 0 := by
    refine (fin3Shortlex.mem_persistenceIntervalsDim_coe_iff submodelCounterexK_le_R (b := 6)).mpr
      ⟨by omega, by omega, by omega, ?_⟩
    rw [fin3Shortlex.finiteIntervalMult_def, hK35, hK36]
  have hnotL36 :
      (3, (6 : WithTop ℕ)) ∉ fin3Shortlex.persistenceIntervalsDim submodelCounterexL_le_R 0 := by
    intro h
    obtain ⟨_, _, _, hfm⟩ :=
      (fin3Shortlex.mem_persistenceIntervalsDim_coe_iff submodelCounterexL_le_R (b := 6)).mp h
    rw [fin3Shortlex.finiteIntervalMult_def, hL35, hL36] at hfm; omega
  have hmemL35 :
      (3, (5 : WithTop ℕ)) ∈ fin3Shortlex.persistenceIntervalsDim submodelCounterexL_le_R 0 := by
    refine (fin3Shortlex.mem_persistenceIntervalsDim_coe_iff submodelCounterexL_le_R (b := 5)).mpr
      ⟨by omega, by omega, by omega, ?_⟩
    rw [fin3Shortlex.finiteIntervalMult_def, hL34, hL35]
  refine ⟨submodelCounterexK_le_L, hmemK36, hnotL36, hmemL35, fun hle ↦ ?_⟩
  exact hnotL36 (Multiset.mem_of_le hle (Multiset.mem_filter.mpr ⟨hmemK36, WithTop.coe_ne_top⟩))

/-- Exact simplicial distance `d_C(K, L) = 1` on the 3-vertex counterexample pair. -/
theorem simplicialDist_submodelCounterex :
    simplicialDist submodelCounterexK submodelCounterexL = 1 := by
  have hsd : symmDiff submodelCounterexK.faces submodelCounterexL.faces =
      {({0, 2} : Finset (Fin 3))} := by
    ext σ; simp only [Set.mem_symmDiff, Set.mem_singleton_iff]
    change (σ ∈ kFacesFin3 ∧ σ ∉ lFacesFin3) ∨ (σ ∈ lFacesFin3 ∧ σ ∉ kFacesFin3) ↔ σ = {0, 2}
    revert σ; decide
  rw [simplicialDist_def, hsd, Set.ncard_singleton, Nat.cast_one]

/-- Exact persistence distance `\hat{d}_C(P(K), P(L)) = 1` on the 3-vertex counterexample pair,
witnessing `persistenceIsometryEquiv` on non-degenerate complexes. -/
theorem persistenceDist_submodelCounterex :
    persistenceDist (fin3Shortlex.persistenceIntervals submodelCounterexK_le_R)
      (fin3Shortlex.persistenceIntervals submodelCounterexL_le_R) = 1 := by
  rw [persistenceDist_persistenceIntervals_eq_simplicialDist, simplicialDist_submodelCounterex]

end SubmodelCounterexample

end Papers.arxiv_2012_13039
