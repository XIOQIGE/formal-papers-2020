module

public import PaperLib.Dynamics.Topological.ChainRecurrence
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Papers.arxiv_2011_14191.Basic

import PaperLib.LinearAlgebra.AffineSpace.InverseLimit
import Mathlib.Algebra.Module.ULift
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-!
# Space-Time Inverse Systems, Closed Image Property, and Descending Chain Condition

Topological transitivity rigidity for finite-dimensional linear subshifts, the space-time inverse
system of a linear cellular automaton on a linear subshift, surjectivity of the backward-orbit
projection onto the limit set, the closed image property for linear cellular automata, and the
descending chain condition characterization of linear SFTs and `K`-linear Markov type groups.

## Main declarations

* `Papers.arxiv_2011_14191.LinearSubshift.mem_of_forall_finset_patternSubmodule`,
  `LinearSubshift.mem_of_forall_exhausting_patternSubmodule`,
  `LinearSubshift.mem_of_forall_pStar_patternSubmodule`: prodiscrete closure criteria.
* `Papers.arxiv_2011_14191.eq_bot_of_isTopologicallyTransitive_of_finiteDimensional`:
  topologically transitive finite-dimensional linear subshifts over discrete alphabets are trivial.
* `Papers.arxiv_2011_14191.PStar`, `finsetPow`, `spaceTimeWindow`: the directed poset
  `𝒫*(G)`, `n`-fold Finset powers `M^n`, and space-time windows `Ω M^n`.
* `Papers.arxiv_2011_14191.spaceTimeSpace`, `spaceTimeHoriz`, `spaceTimeVert`,
  `spaceTimeVert_spaceTimeHoriz`, `spaceTimeTrans`: space-time inverse system `(L_{Ω, n})`.
* `Papers.arxiv_2011_14191.BackwardOrbit`, `backwardOrbitHead`,
  `exists_backwardOrbit_of_mem_limitSet`, `surjective_backwardOrbitHead`,
  `image_limitSet_eq_of_isLinearCAOn`: surjectivity of `Φ` and strict limit-set invariance.
* `Papers.arxiv_2011_14191.isClosed_image_of_isLinearCA`, `imageLinearSubshift`,
  `isClosed_range_iterate_of_isLinearCAOn`, `iterateRangeLinearSubshift`,
  `isClosed_limitSet_of_isLinearCAOn`: closed image property and closed iterated ranges.
* `Papers.arxiv_2011_14191.isSFT_iff_dcc_of_countable`, `forall_isSFT_iff_dcc_of_countable`:
  descending chain condition characterization of linear SFTs over countable groups.
* `Papers.arxiv_2011_14191.LinearSubshift.mapLinearEquiv`, `isSFT_map_linearEquiv_iff`,
  `IsLinearMarkovType`, `IsLinearMarkovType.isSFT`, `IsLinearMarkovType.dcc_of_countable`,
  `isLinearMarkovType_iff_forall_finiteDimensional`, `isLinearMarkovType_iff_dcc_of_countable`:
  groups of `K`-linear Markov type and alphabet-transfer invariance.

## Source correspondence

* Ceccherini-Silberstein, Coornaert, Phung, *On linear shifts of finite type and their
  endomorphisms*, `arXiv:2011.14191`:
  - Section 2.2 (Proposition 2.1):
    `eq_bot_of_isTopologicallyTransitive_of_finiteDimensional`.
  - Section 3.2 (Equations (3.1)–(3.3), Definition 3.2): `PStar`, `finsetPow`, `spaceTimeWindow`,
    `spaceTimeSpace`, `spaceTimeHoriz`, `spaceTimeVert`, `spaceTimeVert_spaceTimeHoriz`,
    `spaceTimeTrans`.
  - Section 3.3 (Equations (3.4)–(3.5), Proposition 3.4):
    `BackwardOrbit`, `backwardOrbitHead`, `exists_backwardOrbit_of_mem_limitSet`,
    `surjective_backwardOrbitHead`, `image_limitSet_eq_of_isLinearCAOn`.
  - Section 4 (Theorem 4.1): `isClosed_image_of_isLinearCA`, `imageLinearSubshift`,
    `isClosed_range_iterate_of_isLinearCAOn`, `iterateRangeLinearSubshift`.
  - Section 1 & Section 5 (Theorem 1.1, Corollary 1.2, and `K`-linear Markov type):
    `isSFT_iff_dcc_of_countable`, `forall_isSFT_iff_dcc_of_countable`, `IsLinearMarkovType`,
    `isLinearMarkovType_iff_forall_finiteDimensional`, `isLinearMarkovType_iff_dcc_of_countable`.
-/

open scoped Pointwise
namespace Papers.arxiv_2011_14191
@[expose] public section

/-! ### Prodiscrete closure criterion and topologically transitive linear subshifts -/

section ProdiscreteAndTransitivity
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]
/-- If `x|_D ∈ L.patternSubmodule D` for every finite `D`, then `x ∈ L`. -/
theorem LinearSubshift.mem_of_forall_finset_patternSubmodule
    (L : LinearSubshift K G A) {x : G → A}
    (h : ∀ D : Finset G, (D : Set G).domRestrict x ∈ L.patternSubmodule (D : Set G)) : x ∈ L := by
  classical
  rw [← SetLike.mem_coe, ← L.isClosed.closure_eq, mem_closure_iff_nhds]
  intro U hU; rw [nhds_pi, Filter.mem_pi'] at hU; rcases hU with ⟨I, t, ht, hItU⟩
  rcases (L.mem_patternSubmodule (I : Set G)).mp (h I) with ⟨y, hyL, hyEq⟩
  refine ⟨y, hItU fun g hg ↦ ?_, hyL⟩
  have hgx : y g = x g := by simpa [Set.domRestrict_apply] using congr_fun hyEq ⟨g, hg⟩
  rw [hgx]; exact mem_of_mem_nhds (ht g)
/-- If `M : ℕ → Finset G` is monotone and exhausts `G`, then `∀ n, x|_{M n} ∈ L_{M n}` gives
`x ∈ L`. -/
theorem LinearSubshift.mem_of_forall_exhausting_patternSubmodule
    (L : LinearSubshift K G A) {M : ℕ → Finset G} (hM : Monotone M)
    (hexh : ∀ g : G, ∃ n : ℕ, g ∈ M n) {x : G → A}
    (h : ∀ n : ℕ, (M n : Set G).domRestrict x ∈ L.patternSubmodule (M n : Set G)) : x ∈ L := by
  refine L.mem_of_forall_finset_patternSubmodule fun D ↦ ?_
  let N : ℕ := D.sup fun g ↦ (hexh g).choose
  rcases (L.mem_patternSubmodule (M N : Set G)).mp (h N) with ⟨y, hyL, hyEq⟩
  refine (L.mem_patternSubmodule (D : Set G)).mpr ⟨y, hyL, ?_⟩; ext ⟨g, hg⟩
  have hgN : g ∈ M N := hM (Finset.le_sup (f := fun g ↦ (hexh g).choose) hg) (hexh g).choose_spec
  simpa [Set.domRestrict_apply] using congr_fun hyEq ⟨g, hgN⟩
/-- Every topologically transitive, finite-dimensional linear subshift over a discrete alphabet
is trivial (`L = ⊥`). -/
theorem eq_bot_of_isTopologicallyTransitive_of_finiteDimensional [DiscreteTopology A]
    (L : LinearSubshift K G A) (htrans : MulAction.IsTopologicallyTransitive G L)
    [FiniteDimensional K L] : L = ⊥ := by
  classical
  by_contra hne
  have hex : ∃ x₀ : L, x₀.1 ≠ 0 := by
    by_contra h; push Not at h
    exact hne (le_antisymm (fun x hx ↦ LinearSubshift.mem_bot.mpr (h ⟨x, hx⟩)) bot_le)
  rcases hex with ⟨x₀, hx₀⟩
  have hex_g : ∃ g₀ : G, x₀.1 g₀ ≠ 0 := by by_contra h; push Not at h; exact hx₀ (funext h)
  rcases hex_g with ⟨g₀, hg₀⟩; set a : A := x₀.1 g₀
  have hstep : ∀ (n : ℕ) (prev : ∀ k < n, G × L),
      ∃ p : G × L, (∀ k (hk : k < n), p.2.1 (prev k hk).1 = 0) ∧ p.2.1 p.1 = a := by
    intro n prev
    let U : Set L := ⋂ k : Fin n, {x : L | x.1 (prev k.1 k.2).1 = 0}
    let V : Set L := {x : L | x.1 g₀ = a}
    have hUo : IsOpen U := isOpen_iInter_of_finite fun k : Fin n ↦
      (isOpen_discrete ({0} : Set A)).preimage
        ((continuous_apply (prev k.1 k.2).1).comp continuous_subtype_val : Continuous fun x : L ↦ _)
    have hVo : IsOpen V := (isOpen_discrete ({a} : Set A)).preimage
      ((continuous_apply g₀).comp continuous_subtype_val : Continuous fun x : L ↦ x.1 g₀)
    rcases (MulAction.isTopologicallyTransitive_iff_inter_smul G L).mp htrans
      U V hUo ⟨0, Set.mem_iInter.mpr fun _ ↦ rfl⟩ hVo ⟨x₀, rfl⟩ with ⟨h, _, hwU, v, hvV, rfl⟩
    exact ⟨(h * g₀, h • v), fun k hk ↦ Set.mem_iInter.mp hwU ⟨k, hk⟩, by
      have hv : v.1 g₀ = a := hvV; simpa [LinearSubshift.coe_smul_group, shiftAct_apply] using hv⟩
  let pair : ℕ → G × L := WellFounded.fix Nat.lt_wfRel.wf fun n ih ↦ (hstep n ih).choose
  have hpair : ∀ n : ℕ,
      (∀ k < n, (pair n).2.1 (pair k).1 = 0) ∧ (pair n).2.1 (pair n).1 = a := fun n ↦ by
    have heq : pair n = (hstep n (fun k _ ↦ pair k)).choose :=
      WellFounded.fix_eq Nat.lt_wfRel.wf (fun m ih ↦ (hstep m ih).choose) n
    simpa only [← heq] using (hstep n (fun k _ ↦ pair k)).choose_spec
  let z : ℕ → L := fun n ↦ (pair n).2
  have hlin : LinearIndependent K z := by
    rw [linearIndependent_iff']; intro s c hc; by_contra hne_c; push Not at hne_c
    let t : Finset ℕ := s.filter fun i ↦ c i ≠ 0
    have ht : t.Nonempty := by
      rcases hne_c with ⟨i, hi, hci⟩; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
    let m : ℕ := t.min' ht; have hm_t : m ∈ t := Finset.min'_mem t ht
    have hm_s : m ∈ s := (Finset.mem_filter.mp hm_t).1
    have hcm : c m ≠ 0 := (Finset.mem_filter.mp hm_t).2
    have heval : (∑ i ∈ s, c i • z i : L).1 (pair m).1 = 0 := by rw [hc]; rfl
    have hsum_val : (∑ i ∈ s, c i • z i : L).1 (pair m).1 =
        ∑ i ∈ s, c i • (z i).1 (pair m).1 := by
      have hsub : ((∑ i ∈ s, c i • z i : L) : G → A) =
          ∑ i ∈ s, (c i • (z i : G → A)) := by
        simp
      rw [hsub, Finset.sum_apply]; rfl
    rw [hsum_val, Finset.sum_eq_single m] at heval
    · rw [(hpair m).2] at heval; exact (smul_eq_zero.mp heval).elim hcm hg₀
    · intro i his him
      rcases lt_or_gt_of_ne him with hlt | hgt
      · have hci0 : c i = 0 := by
          by_contra hci
          exact absurd (Finset.min'_le t i (Finset.mem_filter.mpr ⟨his, hci⟩)) (not_le.mpr hlt)
        rw [hci0, zero_smul]
      · rw [(hpair i).1 m hgt, smul_zero]
    · intro hnot; exact absurd hm_s hnot
  let d := Module.finrank K L
  have hle := (hlin.comp Fin.val Fin.val_injective :
    LinearIndependent K (z ∘ (Fin.val : Fin (d + 1) → ℕ))).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega
end ProdiscreteAndTransitivity

/-! ### The directed poset `𝒫*(G)`, Finset powers, and space-time windows -/

section PStarAndFinsetPow
/-- The directed poset `𝒫*(G)` of finite subsets of a group `G` containing `1`. -/
def PStar (G : Type*) [Group G] : Type _ := {Ω : Finset G // (1 : G) ∈ Ω}
section PStarAPI
variable {G : Type*} [Group G]
/-- Inclusion partial order on `PStar G`. -/
instance instPartialOrderPStar : PartialOrder (PStar G) := Subtype.partialOrder _
/-- Upward directedness of `PStar G` under finite union. -/
instance instIsDirectedOrderPStar : IsDirectedOrder (PStar G) where
  directed Ω₁ Ω₂ := by
    classical
    exact ⟨⟨Ω₁.1 ∪ Ω₂.1, Finset.mem_union_left _ Ω₁.2⟩,
      Finset.subset_union_left, Finset.subset_union_right⟩
/-- `PStar G` is nonempty, containing `{1}`. -/
instance instNonemptyPStar : Nonempty (PStar G) := ⟨⟨{1}, Finset.mem_singleton_self 1⟩⟩
@[ext] theorem PStar.ext {Ω₁ Ω₂ : PStar G} (h : Ω₁.1 = Ω₂.1) : Ω₁ = Ω₂ := Subtype.ext h
@[simp, grind =] theorem PStar.le_iff {Ω₁ Ω₂ : PStar G} : Ω₁ ≤ Ω₂ ↔ Ω₁.1 ⊆ Ω₂.1 := Iff.rfl
/-- Every element of `PStar G` contains the identity `1 : G`. -/
theorem PStar.one_mem (Ω : PStar G) : (1 : G) ∈ Ω.1 := Ω.2
/-- The element `{1, g} ∈ PStar G` associated with `g : G`. -/
noncomputable def PStar.pairOne (g : G) : PStar G :=
  let _ := Classical.decEq G; ⟨{1, g}, Finset.mem_insert_self 1 {g}⟩
theorem PStar.pairOne_def (g : G) :
    PStar.pairOne g = let _ := Classical.decEq G; ⟨{1, g}, Finset.mem_insert_self 1 {g}⟩ := rfl
@[simp, grind =] theorem PStar.mem_pairOne {g x : G} :
    x ∈ (PStar.pairOne g).1 ↔ x = 1 ∨ x = g := by classical simp [PStar.pairOne]
theorem PStar.self_mem_pairOne (g : G) : g ∈ (PStar.pairOne g).1 :=
  PStar.mem_pairOne.mpr (Or.inr rfl)
/-- Finite union in `PStar G`. -/
noncomputable def PStar.union (Ω₁ Ω₂ : PStar G) : PStar G :=
  let _ := Classical.decEq G; ⟨Ω₁.1 ∪ Ω₂.1, Finset.mem_union_left _ Ω₁.2⟩
theorem PStar.le_union_left (Ω₁ Ω₂ : PStar G) : Ω₁ ≤ PStar.union Ω₁ Ω₂ := by
  classical exact Finset.subset_union_left
theorem PStar.le_union_right (Ω₁ Ω₂ : PStar G) : Ω₂ ≤ PStar.union Ω₁ Ω₂ := by
  classical exact Finset.subset_union_right
end PStarAPI
/-- If `x|_Ω ∈ L.patternSubmodule Ω` for every `Ω ∈ PStar G`, then `x ∈ L`. -/
theorem LinearSubshift.mem_of_forall_pStar_patternSubmodule
    {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]
    (L : LinearSubshift K G A) {x : G → A}
    (h : ∀ Ω : PStar G, (Ω.1 : Set G).domRestrict x ∈ L.patternSubmodule (Ω.1 : Set G)) :
    x ∈ L := by
  classical
  refine L.mem_of_forall_finset_patternSubmodule fun D ↦ ?_
  let Ω : PStar G := ⟨insert 1 D, Finset.mem_insert_self 1 D⟩
  rcases (L.mem_patternSubmodule (Ω.1 : Set G)).mp (h Ω) with ⟨y, hyL, hyEq⟩
  refine (L.mem_patternSubmodule (D : Set G)).mpr ⟨y, hyL, ?_⟩; ext ⟨g, hg⟩
  have hgΩ : g ∈ (Ω.1 : Set G) := Finset.mem_insert_of_mem hg
  simpa [Set.domRestrict_apply] using congr_fun hyEq ⟨g, hgΩ⟩
section FinsetPow
variable {G : Type*} [Monoid G]
/-- The `n`-fold pointwise Finset power `M^n` in a monoid `G` (`M^0 = {1}`, `M^(n+1) = M^n * M`). -/
noncomputable def finsetPow (M : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => let _ := Classical.decEq G; finsetPow M n * M
@[simp, grind =] theorem finsetPow_zero (M : Finset G) : finsetPow M 0 = {1} := rfl
theorem finsetPow_succ [DecidableEq G] (M : Finset G) (n : ℕ) :
    finsetPow M (n + 1) = finsetPow M n * M := by ext g; simp only [finsetPow, Finset.mem_mul]
@[simp, grind =] theorem mem_finsetPow_succ {M : Finset G} {n : ℕ} {g : G} :
    g ∈ finsetPow M (n + 1) ↔ ∃ a ∈ finsetPow M n, ∃ b ∈ M, a * b = g := by
  classical rw [finsetPow_succ, Finset.mem_mul]
@[simp, grind =] theorem finsetPow_one (M : Finset G) : finsetPow M 1 = M := by
  ext g; simp only [mem_finsetPow_succ, finsetPow_zero, Finset.mem_singleton]
  exact ⟨fun ⟨a, ha, b, hb, hab⟩ ↦ by subst ha; rw [one_mul] at hab; exact hab ▸ hb,
    fun hg ↦ ⟨1, rfl, g, hg, one_mul g⟩⟩
/-- If `1 ∈ M`, then `1 ∈ finsetPow M n` for every `n : ℕ`. -/
theorem one_mem_finsetPow {M : Finset G} (h1 : (1 : G) ∈ M) : ∀ n : ℕ, (1 : G) ∈ finsetPow M n
  | 0 => Finset.mem_singleton_self 1
  | n + 1 => mem_finsetPow_succ.mpr ⟨1, one_mem_finsetPow h1 n, 1, h1, one_mul 1⟩
/-- If `1 ∈ M`, then `n ↦ finsetPow M n` is monotone with respect to inclusion. -/
theorem finsetPow_mono {M : Finset G} (h1 : (1 : G) ∈ M) {m n : ℕ} (hmn : m ≤ n) :
    finsetPow M m ⊆ finsetPow M n := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih => intro g hg; exact mem_finsetPow_succ.mpr ⟨g, ih hg, 1, h1, mul_one g⟩
/-- Product closure for `finsetPow`: `a ∈ M^m` and `b ∈ M^n` imply `a * b ∈ M^(m + n)`. -/
theorem mul_mem_finsetPow {M : Finset G} {m n : ℕ} {a b : G}
    (ha : a ∈ finsetPow M m) (hb : b ∈ finsetPow M n) : a * b ∈ finsetPow M (m + n) := by
  induction n generalizing b with
  | zero => rw [finsetPow_zero, Finset.mem_singleton] at hb; subst hb; simpa using ha
  | succ n ih =>
    rcases mem_finsetPow_succ.mp hb with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    rw [← Nat.add_assoc, ← mul_assoc]; exact mem_finsetPow_succ.mpr ⟨a * b₁, ih hb₁, b₂, hb₂, rfl⟩
/-- Membership characterization of `finsetPow M (m + n)` as products from `M^m` and `M^n`. -/
theorem mem_finsetPow_add {M : Finset G} {m n : ℕ} {g : G} :
    g ∈ finsetPow M (m + n) ↔ ∃ a ∈ finsetPow M m, ∃ b ∈ finsetPow M n, a * b = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨a, ha, b, hb, hab⟩ ↦ hab ▸ mul_mem_finsetPow ha hb⟩
  induction n generalizing g with
  | zero => exact ⟨g, hg, 1, Finset.mem_singleton_self 1, mul_one g⟩
  | succ n ih =>
    rw [← Nat.add_assoc] at hg
    rcases mem_finsetPow_succ.mp hg with ⟨x, hx, c, hc, rfl⟩
    rcases ih hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b * c, mem_finsetPow_succ.mpr ⟨b, hb, c, hc, rfl⟩, (mul_assoc a b c).symm⟩
/-- Additive law `M^(m + n) = M^m * M^n` for Finset powers. -/
theorem finsetPow_add [DecidableEq G] (M : Finset G) (m n : ℕ) :
    finsetPow M (m + n) = finsetPow M m * finsetPow M n := by
  ext g; rw [mem_finsetPow_add, Finset.mem_mul]
end FinsetPow
section SpaceTimeWindow
variable {G : Type*} [Group G]
/-- The finite space-time window `Ω * M^n` for `Ω ∈ PStar G`, `M : Finset G`, and `n : ℕ`. -/
noncomputable def spaceTimeWindow (M : Finset G) (Ω : PStar G) (n : ℕ) : Finset G :=
  let _ := Classical.decEq G; Ω.1 * finsetPow M n
theorem spaceTimeWindow_def [DecidableEq G] (M : Finset G) (Ω : PStar G) (n : ℕ) :
    spaceTimeWindow M Ω n = Ω.1 * finsetPow M n := by
  ext g; simp only [spaceTimeWindow, Finset.mem_mul]
@[simp, grind =] theorem mem_spaceTimeWindow {M : Finset G} {Ω : PStar G} {n : ℕ} {g : G} :
    g ∈ spaceTimeWindow M Ω n ↔ ∃ ω ∈ Ω.1, ∃ m ∈ finsetPow M n, ω * m = g := by
  classical rw [spaceTimeWindow_def, Finset.mem_mul]
@[simp, grind =] theorem spaceTimeWindow_zero (M : Finset G) (Ω : PStar G) :
    spaceTimeWindow M Ω 0 = Ω.1 := by
  ext g; simp only [mem_spaceTimeWindow, finsetPow_zero, Finset.mem_singleton]
  exact ⟨fun ⟨ω, hω, m, hm, hEq⟩ ↦ by subst hm; rw [mul_one] at hEq; exact hEq ▸ hω,
    fun hg ↦ ⟨g, hg, 1, rfl, mul_one g⟩⟩
theorem spaceTimeWindow_mono_left (M : Finset G) {Ω Ω' : PStar G} (hΩ : Ω ≤ Ω') (n : ℕ) :
    spaceTimeWindow M Ω n ⊆ spaceTimeWindow M Ω' n := fun _ hg ↦ by
  rcases mem_spaceTimeWindow.mp hg with ⟨ω, hω, m, hm, rfl⟩
  exact mem_spaceTimeWindow.mpr ⟨ω, hΩ hω, m, hm, rfl⟩
theorem spaceTimeWindow_mono_right {M : Finset G} (h1 : (1 : G) ∈ M) (Ω : PStar G)
    {n n' : ℕ} (hnn' : n ≤ n') : spaceTimeWindow M Ω n ⊆ spaceTimeWindow M Ω n' := fun _ hg ↦ by
  rcases mem_spaceTimeWindow.mp hg with ⟨ω, hω, m, hm, rfl⟩
  exact mem_spaceTimeWindow.mpr ⟨ω, hω, m, finsetPow_mono h1 hnn' hm, rfl⟩
theorem mul_mem_spaceTimeWindow {M : Finset G} {Ω : PStar G} {n k : ℕ} {g m : G}
    (hg : g ∈ spaceTimeWindow M Ω n) (hm : m ∈ finsetPow M k) :
    g * m ∈ spaceTimeWindow M Ω (n + k) := by
  rcases mem_spaceTimeWindow.mp hg with ⟨ω, hω, a, ha, rfl⟩
  rw [mul_assoc]; exact mem_spaceTimeWindow.mpr ⟨ω, hω, a * m, mul_mem_finsetPow ha hm, rfl⟩
theorem mem_spaceTimeWindow_of_mem {M : Finset G} (h1 : (1 : G) ∈ M) {Ω : PStar G}
    {ω : G} (hω : ω ∈ Ω.1) (n : ℕ) : ω ∈ spaceTimeWindow M Ω n :=
  mem_spaceTimeWindow.mpr ⟨ω, hω, 1, one_mem_finsetPow h1 n, mul_one ω⟩
end SpaceTimeWindow
end PStarAndFinsetPow

/-! ### Locality of iterated linear cellular automata -/

/-- Extension by zero of a pattern `D → A` to a global configuration `G → A`, as a `K`-linear
map. -/
noncomputable def extZeroLinearMap (K A : Type*) {G : Type*} [Semiring K]
    [AddCommMonoid A] [Module K A] (D : Set G) : (D → A) →ₗ[K] (G → A) where
  toFun p g := let _ := Classical.dec (g ∈ D); if hg : g ∈ D then p ⟨g, hg⟩ else 0
  map_add' _ _ := by ext g; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' _ _ := by ext g; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
@[simp, grind =] theorem extZeroLinearMap_apply_mem (K A : Type*) {G : Type*} [Semiring K]
    [AddCommMonoid A] [Module K A] {D : Set G} (p : D → A) {g : G} (hg : g ∈ D) :
    extZeroLinearMap K A D p g = p ⟨g, hg⟩ := by simp [extZeroLinearMap, hg]

section LinearCALocality
variable {K G B A : Type*} [Field K] [Group G]
  [AddCommGroup B] [Module K B] [AddCommGroup A] [Module K A]
/-- Every linear cellular automaton admits a finite symmetric memory set containing `1 : G`. -/
theorem exists_symmetric_one_mem_linearMemorySet {τ : (G → B) → (G → A)} (hτ : IsLinearCA K τ) :
    ∃ M : Finset G, (1 : G) ∈ M ∧ (∀ m ∈ M, m⁻¹ ∈ M) ∧ HasLinearMemorySet K τ M := by
  classical
  rcases hτ with ⟨M₀, hM₀⟩; let M : Finset G := M₀ ∪ M₀.image (·⁻¹) ∪ {1}
  refine ⟨M, by simp [M], fun m hm ↦ ?_,
    hM₀.mono (Finset.subset_union_left.trans Finset.subset_union_left)⟩
  simp only [M, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hm ⊢
  rcases hm with (hm | ⟨t, ht, rfl⟩) | rfl
  · exact Or.inl (Or.inr ⟨m, hm, rfl⟩)
  · exact Or.inl (Or.inl (by simpa using ht))
  · exact Or.inr inv_one
/-- Single-step locality of a map with linear memory set `M`. -/
theorem HasLinearMemorySet.eq_of_eqOn {τ : (G → B) → (G → A)} {M : Finset G}
    (hM : HasLinearMemorySet K τ M) {x y : G → B} {g : G}
    (heq : ∀ m ∈ M, x (g * m) = y (g * m)) : τ x g = τ y g := by
  rcases hM with ⟨μ, hμ⟩; rw [hμ x g, hμ y g]; congr 1; ext ⟨m, hm⟩; exact heq m hm
/-- Iterated locality: `τ^[k] x g` depends only on the values of `x` on `g * M^k`. -/
theorem HasLinearMemorySet.iterate_eq_of_eqOn {τ : (G → A) → (G → A)} {M : Finset G}
    (hM : HasLinearMemorySet K τ M) :
    ∀ (k : ℕ) {x y : G → A} {g : G},
      (∀ m ∈ finsetPow M k, x (g * m) = y (g * m)) → τ^[k] x g = τ^[k] y g
  | 0, _, _, _, heq => by simpa [mul_one] using heq 1 (Finset.mem_singleton_self 1)
  | k + 1, _, _, _, heq => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    refine hM.iterate_eq_of_eqOn k fun a ha ↦ hM.eq_of_eqOn fun m hm ↦ ?_
    rw [mul_assoc]; exact heq (a * m) (mem_finsetPow_succ.mpr ⟨a, ha, m, hm, rfl⟩)
/-- The `K`-linear endomorphism of `G → A` underlying a map with linear memory set `M`. -/
def linearEndOfHasLinearMemorySet {τExt : (G → A) → (G → A)} {M : Finset G}
    (hM : HasLinearMemorySet K τExt M) : (G → A) →ₗ[K] (G → A) where
  toFun := τExt
  map_add' := ((hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hM).2.1
  map_smul' := ((hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hM).2.2
@[simp, grind =] theorem linearEndOfHasLinearMemorySet_pow_apply {τExt : (G → A) → (G → A)}
    {M : Finset G} (hM : HasLinearMemorySet K τExt M) (k : ℕ) (x : G → A) :
    ((linearEndOfHasLinearMemorySet hM) ^ k) x = τExt^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']; rfl
/-- Ambient vertical transition linear map `A^{Ω M^{n'}} →ₗ[K] A^{Ω M^n}` induced by `τExt`. -/
noncomputable def ambientSpaceTimeVert {τExt : (G → A) → (G → A)} {M : Finset G}
    (hM : HasLinearMemorySet K τExt M) (Ω : PStar G) (n n' : ℕ) :
    (↥((spaceTimeWindow M Ω n' : Finset G) : Set G) → A) →ₗ[K]
      (↥((spaceTimeWindow M Ω n : Finset G) : Set G) → A) :=
  (restrictLinearMap K A ((spaceTimeWindow M Ω n : Finset G) : Set G)).comp
    (((linearEndOfHasLinearMemorySet hM) ^ (n' - n)).comp
      (extZeroLinearMap K A ((spaceTimeWindow M Ω n' : Finset G) : Set G)))
theorem ambientSpaceTimeVert_domRestrict {τExt : (G → A) → (G → A)} {M : Finset G}
    (hM : HasLinearMemorySet K τExt M) (Ω : PStar G) {n n' : ℕ} (hnn' : n ≤ n') (x : G → A) :
    ambientSpaceTimeVert hM Ω n n'
        (((spaceTimeWindow M Ω n' : Finset G) : Set G).domRestrict x) =
      ((spaceTimeWindow M Ω n : Finset G) : Set G).domRestrict (τExt^[n' - n] x) := by
  ext ⟨g, hg⟩
  simp only [ambientSpaceTimeVert, LinearMap.comp_apply, restrictLinearMap_apply,
    Set.domRestrict_apply, linearEndOfHasLinearMemorySet_pow_apply]
  refine hM.iterate_eq_of_eqOn (n' - n) fun m hm ↦ ?_
  have hgm : g * m ∈ spaceTimeWindow M Ω n' := by
    have h := mul_mem_spaceTimeWindow hg hm; rwa [Nat.add_sub_of_le hnn'] at h
  rw [extZeroLinearMap_apply_mem K A _ hgm, Set.domRestrict_apply]
end LinearCALocality

/-! ### Section 3.2–3.3: Space-time inverse system and surjectivity of `Φ` -/

section SpaceTimeSystem
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]
/-- The space-time pattern space `L_{Ω, n} = L_{Ω M^n} ≤ A^{Ω M^n}`. -/
noncomputable def spaceTimeSpace (L : LinearSubshift K G A) (M : Finset G) (Ω : PStar G) (n : ℕ) :
    Submodule K (↥((spaceTimeWindow M Ω n : Finset G) : Set G) → A) :=
  L.patternSubmodule ((spaceTimeWindow M Ω n : Finset G) : Set G)
theorem spaceTimeSpace_def (L : LinearSubshift K G A) (M : Finset G) (Ω : PStar G) (n : ℕ) :
    spaceTimeSpace L M Ω n = L.patternSubmodule ((spaceTimeWindow M Ω n : Finset G) : Set G) := rfl
@[simp, grind =] theorem mem_spaceTimeSpace {L : LinearSubshift K G A} {M : Finset G}
    {Ω : PStar G} {n : ℕ} {p : ↥((spaceTimeWindow M Ω n : Finset G) : Set G) → A} :
    p ∈ spaceTimeSpace L M Ω n ↔
      ∃ x ∈ L, ((spaceTimeWindow M Ω n : Finset G) : Set G).domRestrict x = p := Iff.rfl
/-- Horizontal transition linear map `p_{Ω, Ω'; n} : L_{Ω', n} →ₗ[K] L_{Ω, n}` for `Ω ≤ Ω'`. -/
noncomputable def spaceTimeHoriz (L : LinearSubshift K G A) (M : Finset G)
    {Ω Ω' : PStar G} (hΩ : Ω ≤ Ω') (n : ℕ) :
    spaceTimeSpace L M Ω' n →ₗ[K] spaceTimeSpace L M Ω n where
  toFun σ :=
    ⟨fun g ↦ σ.1 ⟨g.1, spaceTimeWindow_mono_left M hΩ n g.2⟩, by
      rcases (mem_spaceTimeSpace (L := L)).mp σ.2 with ⟨x, hxL, hxEq⟩
      refine (mem_spaceTimeSpace (L := L)).mpr ⟨x, hxL, ?_⟩; ext ⟨g, hg⟩
      simpa [Set.domRestrict_apply] using
        congr_fun hxEq ⟨g, spaceTimeWindow_mono_left M hΩ n hg⟩⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[grind =] theorem spaceTimeHoriz_apply (L : LinearSubshift K G A) (M : Finset G)
    {Ω Ω' : PStar G} (hΩ : Ω ≤ Ω') (n : ℕ) (σ : spaceTimeSpace L M Ω' n)
    (g : ↥((spaceTimeWindow M Ω n : Finset G) : Set G)) :
    (spaceTimeHoriz L M hΩ n σ).1 g = σ.1 ⟨g.1, spaceTimeWindow_mono_left M hΩ n g.2⟩ := rfl
@[grind =] theorem spaceTimeHoriz_id (L : LinearSubshift K G A) (M : Finset G)
    (Ω : PStar G) (n : ℕ) (σ : spaceTimeSpace L M Ω n) :
    spaceTimeHoriz L M le_rfl n σ = σ := rfl
theorem spaceTimeHoriz_comp (L : LinearSubshift K G A) (M : Finset G)
    {Ω₁ Ω₂ Ω₃ : PStar G} (h₁₂ : Ω₁ ≤ Ω₂) (h₂₃ : Ω₂ ≤ Ω₃) (n : ℕ)
    (σ : spaceTimeSpace L M Ω₃ n) :
    spaceTimeHoriz L M h₁₂ n (spaceTimeHoriz L M h₂₃ n σ) =
      spaceTimeHoriz L M (h₁₂.trans h₂₃) n σ := rfl

private lemma iterate_coe_eq_of_ext {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} (hext : ∀ x : L, (τ x : G → A) = τExt x.1) :
    ∀ (k : ℕ) (x : L), (τ^[k] x : G → A) = τExt^[k] x.1
  | 0, _ => rfl
  | k + 1, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hext,
      iterate_coe_eq_of_ext hext k x]
/-- Vertical transition linear map `q_{Ω; n, n'} : L_{Ω, n'} →ₗ[K] L_{Ω, n}` for `n ≤ n'`. -/
noncomputable def spaceTimeVert {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {M : Finset G} (hM : HasLinearMemorySet K τExt M)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) (Ω : PStar G) {n n' : ℕ} (hnn' : n ≤ n') :
    spaceTimeSpace L M Ω n' →ₗ[K] spaceTimeSpace L M Ω n where
  toFun σ :=
    ⟨ambientSpaceTimeVert hM Ω n n' σ.1, by
      rcases (mem_spaceTimeSpace (L := L)).mp σ.2 with ⟨x, hxL, hxEq⟩
      refine (mem_spaceTimeSpace (L := L)).mpr
        ⟨(τ^[n' - n] ⟨x, hxL⟩).1, (τ^[n' - n] ⟨x, hxL⟩).2, ?_⟩
      rw [← hxEq, ambientSpaceTimeVert_domRestrict hM Ω hnn' x,
        iterate_coe_eq_of_ext hext (n' - n) ⟨x, hxL⟩]⟩
  map_add' σ₁ σ₂ := Subtype.ext (map_add (ambientSpaceTimeVert hM Ω n n') σ₁.1 σ₂.1)
  map_smul' c σ := Subtype.ext (map_smul (ambientSpaceTimeVert hM Ω n n') c σ.1)
/-- Action of `spaceTimeVert` on the pattern obtained by restricting a configuration `x : L`. -/
theorem spaceTimeVert_of_domRestrict {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {M : Finset G} (hM : HasLinearMemorySet K τExt M)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) (Ω : PStar G) {n n' : ℕ} (hnn' : n ≤ n')
    (x : L) (σ : spaceTimeSpace L M Ω n')
    (hσ : σ.1 = ((spaceTimeWindow M Ω n' : Finset G) : Set G).domRestrict x.1) :
    (spaceTimeVert hM hext Ω hnn' σ).1 =
      ((spaceTimeWindow M Ω n : Finset G) : Set G).domRestrict (τ^[n' - n] x).1 := by
  change ambientSpaceTimeVert hM Ω n n' σ.1 = _
  rw [hσ, ambientSpaceTimeVert_domRestrict hM Ω hnn' x.1, iterate_coe_eq_of_ext hext (n' - n) x]
@[grind =] theorem spaceTimeVert_id {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {M : Finset G} (hM : HasLinearMemorySet K τExt M)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) (Ω : PStar G) (n : ℕ)
    (σ : spaceTimeSpace L M Ω n) : spaceTimeVert hM hext Ω le_rfl σ = σ := by
  rcases (mem_spaceTimeSpace (L := L)).mp σ.2 with ⟨x, hxL, hxEq⟩; apply Subtype.ext
  rw [spaceTimeVert_of_domRestrict hM hext Ω le_rfl ⟨x, hxL⟩ σ hxEq.symm, Nat.sub_self,
    Function.iterate_zero_apply, hxEq]
theorem spaceTimeVert_comp {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {M : Finset G} (hM : HasLinearMemorySet K τExt M)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) (Ω : PStar G) {n₁ n₂ n₃ : ℕ}
    (h₁₂ : n₁ ≤ n₂) (h₂₃ : n₂ ≤ n₃) (σ : spaceTimeSpace L M Ω n₃) :
    spaceTimeVert hM hext Ω h₁₂ (spaceTimeVert hM hext Ω h₂₃ σ) =
      spaceTimeVert hM hext Ω (h₁₂.trans h₂₃) σ := by
  rcases (mem_spaceTimeSpace (L := L)).mp σ.2 with ⟨x, hxL, hxEq⟩; apply Subtype.ext
  have h1 := spaceTimeVert_of_domRestrict hM hext Ω h₂₃ ⟨x, hxL⟩ σ hxEq.symm
  have h2 := spaceTimeVert_of_domRestrict hM hext Ω h₁₂ (τ^[n₃ - n₂] ⟨x, hxL⟩)
    (spaceTimeVert hM hext Ω h₂₃ σ) h1
  have h3 := spaceTimeVert_of_domRestrict hM hext Ω (h₁₂.trans h₂₃) ⟨x, hxL⟩ σ hxEq.symm
  rw [h2, h3, ← Function.iterate_add_apply, show (n₂ - n₁) + (n₃ - n₂) = n₃ - n₁ by omega]
/-- Horizontal and vertical transition maps commute:
`q_{Ω; n, n'} ∘ p_{Ω, Ω'; n'} = p_{Ω, Ω'; n} ∘ q_{Ω'; n, n'}`. -/
theorem spaceTimeVert_spaceTimeHoriz {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {M : Finset G} (hM : HasLinearMemorySet K τExt M)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) {Ω Ω' : PStar G} (hΩ : Ω ≤ Ω')
    {n n' : ℕ} (hnn' : n ≤ n') (σ : spaceTimeSpace L M Ω' n') :
    spaceTimeVert hM hext Ω hnn' (spaceTimeHoriz L M hΩ n' σ) =
      spaceTimeHoriz L M hΩ n (spaceTimeVert hM hext Ω' hnn' σ) := by
  rcases (mem_spaceTimeSpace (L := L)).mp σ.2 with ⟨x, hxL, hxEq⟩
  have hhoriz : (spaceTimeHoriz L M hΩ n' σ).1 =
      ((spaceTimeWindow M Ω n' : Finset G) : Set G).domRestrict x := by
    ext ⟨g, hg⟩; rw [spaceTimeHoriz_apply, Set.domRestrict_apply]
    simpa [Set.domRestrict_apply] using
      (congr_fun hxEq ⟨g, spaceTimeWindow_mono_left M hΩ n' hg⟩).symm
  have h1 := spaceTimeVert_of_domRestrict hM hext Ω hnn' ⟨x, hxL⟩
    (spaceTimeHoriz L M hΩ n' σ) hhoriz
  have h2 := spaceTimeVert_of_domRestrict hM hext Ω' hnn' ⟨x, hxL⟩ σ hxEq.symm
  apply Subtype.ext; ext ⟨g, hg⟩; rw [h1, spaceTimeHoriz_apply, h2]; rfl
/-- Combined transition map `L_{Ω', n'} →ₗ[K] L_{Ω, n}` for `(Ω, n) ≤ (Ω', n')`. -/
noncomputable def spaceTimeTrans {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {M : Finset G} (hM : HasLinearMemorySet K τExt M)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) {i j : PStar G × ℕ} (hij : i ≤ j) :
    spaceTimeSpace L M j.1 j.2 →ₗ[K] spaceTimeSpace L M i.1 i.2 :=
  (spaceTimeVert hM hext i.1 hij.2).comp (spaceTimeHoriz L M hij.1 j.2)
theorem spaceTimeTrans_id {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {M : Finset G} (hM : HasLinearMemorySet K τExt M)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) (i : PStar G × ℕ)
    (σ : spaceTimeSpace L M i.1 i.2) : spaceTimeTrans hM hext (le_rfl : i ≤ i) σ = σ := by
  simp only [spaceTimeTrans, LinearMap.comp_apply]
  rw [show spaceTimeHoriz L M (le_rfl : i.1 ≤ i.1) i.2 σ = σ from spaceTimeHoriz_id L M i.1 i.2 σ]
  exact spaceTimeVert_id hM hext i.1 i.2 σ
theorem spaceTimeTrans_comp {L : LinearSubshift K G A} {τ : L → L}
    {τExt : (G → A) → (G → A)} {M : Finset G} (hM : HasLinearMemorySet K τExt M)
    (hext : ∀ x : L, (τ x : G → A) = τExt x.1) {i j k : PStar G × ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (σ : spaceTimeSpace L M k.1 k.2) :
    spaceTimeTrans hM hext hij (spaceTimeTrans hM hext hjk σ) =
      spaceTimeTrans hM hext (hij.trans hjk) σ := by
  simp only [spaceTimeTrans, LinearMap.comp_apply]
  rw [← spaceTimeVert_spaceTimeHoriz hM hext hij.1 hjk.2,
    spaceTimeVert_comp hM hext i.1 hij.2 hjk.2, spaceTimeHoriz_comp L M hij.1 hjk.1 k.2]

/-- The set of backward orbits `{s : ℕ → L | ∀ n, τ (s (n + 1)) = s n}` of `τ : L → L`. -/
def BackwardOrbit {L : LinearSubshift K G A} (τ : L → L) : Set (ℕ → L) :=
  {s | ∀ n : ℕ, τ (s (n + 1)) = s n}
theorem backwardOrbit_def {L : LinearSubshift K G A} (τ : L → L) :
    BackwardOrbit τ = {s | ∀ n : ℕ, τ (s (n + 1)) = s n} := rfl
@[simp, grind =] theorem mem_backwardOrbit {L : LinearSubshift K G A} {τ : L → L} {s : ℕ → L} :
    s ∈ BackwardOrbit τ ↔ ∀ n : ℕ, τ (s (n + 1)) = s n := Iff.rfl
/-- Along a backward orbit `s ∈ BackwardOrbit τ`, we have `τ^[n] (s n) = s 0` for every `n`. -/
theorem BackwardOrbit.iterate_apply {L : LinearSubshift K G A} {τ : L → L} {s : ℕ → L}
    (hs : s ∈ BackwardOrbit τ) : ∀ n : ℕ, τ^[n] (s n) = s 0
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply, hs n, BackwardOrbit.iterate_apply hs n]
/-- The head `s 0` of any backward orbit `s ∈ BackwardOrbit τ` belongs to `Dynamics.limitSet τ`. -/
theorem BackwardOrbit.head_mem_limitSet {L : LinearSubshift K G A} {τ : L → L} {s : ℕ → L}
    (hs : s ∈ BackwardOrbit τ) : s 0 ∈ Dynamics.limitSet τ :=
  Dynamics.mem_limitSet_iff.mpr fun n ↦ ⟨s n, BackwardOrbit.iterate_apply hs n⟩
/-- The canonical projection `Φ : BackwardOrbit τ → Dynamics.limitSet τ` sending `s ↦ s 0`. -/
def backwardOrbitHead {L : LinearSubshift K G A} (τ : L → L)
    (s : BackwardOrbit τ) : Dynamics.limitSet τ :=
  ⟨s.1 0, BackwardOrbit.head_mem_limitSet s.2⟩
theorem backwardOrbitHead_def {L : LinearSubshift K G A} (τ : L → L) (s : BackwardOrbit τ) :
    backwardOrbitHead τ s = ⟨s.1 0, BackwardOrbit.head_mem_limitSet s.2⟩ := rfl
@[simp, grind =] theorem coe_backwardOrbitHead {L : LinearSubshift K G A} (τ : L → L)
    (s : BackwardOrbit τ) : (backwardOrbitHead τ s : L) = s.1 0 := rfl

private lemma glue_pStar_patterns {L : LinearSubshift K G A} {M : Finset G} (h1M : (1 : G) ∈ M)
    (n : ℕ) (c : ∀ Ω : PStar G, spaceTimeSpace L M Ω n)
    (hcCompat : ∀ {Ω Ω' : PStar G} (hΩ : Ω ≤ Ω'), spaceTimeHoriz L M hΩ n (c Ω') = c Ω) :
    ∃ x ∈ L, ∀ Ω : PStar G,
      ((spaceTimeWindow M Ω n : Finset G) : Set G).domRestrict x = (c Ω).1 := by
  let x : G → A := fun g ↦
    (c (PStar.pairOne g)).1 ⟨g, mem_spaceTimeWindow_of_mem h1M (PStar.self_mem_pairOne g) n⟩
  have hxAgree : ∀ Ω : PStar G,
      ((spaceTimeWindow M Ω n : Finset G) : Set G).domRestrict x = (c Ω).1 := fun Ω ↦ by
    ext ⟨g, hg⟩; let Ω₁ := PStar.pairOne g
    have hv1 := congr_fun (congr_arg Subtype.val (hcCompat (PStar.le_union_left Ω Ω₁))) ⟨g, hg⟩
    have hv2 := congr_fun (congr_arg Subtype.val (hcCompat (PStar.le_union_right Ω Ω₁)))
      ⟨g, mem_spaceTimeWindow_of_mem h1M (PStar.self_mem_pairOne g) n⟩
    change (c Ω₁).1 ⟨g, _⟩ = (c Ω).1 ⟨g, hg⟩
    rw [← hv1, ← hv2, spaceTimeHoriz_apply, spaceTimeHoriz_apply]
  refine ⟨x, L.mem_of_forall_pStar_patternSubmodule fun Ω ↦ ?_, hxAgree⟩
  rcases (mem_spaceTimeSpace (L := L)).mp (c Ω).2 with ⟨z, hzL, hzEq⟩
  refine (L.mem_patternSubmodule (Ω.1 : Set G)).mpr ⟨z, hzL, ?_⟩; ext ⟨ω, hω⟩
  have hωW : ω ∈ spaceTimeWindow M Ω n := mem_spaceTimeWindow_of_mem h1M hω n
  simpa [Set.domRestrict_apply] using
    (congr_fun hzEq ⟨ω, hωW⟩).trans (congr_fun (hxAgree Ω) ⟨ω, hωW⟩).symm

/-- Surjectivity of `Φ` onto the limit set: for any linear cellular automaton `τ : L → L` over a
finite-dimensional alphabet `A`, every `y₀ ∈ Dynamics.limitSet τ` admits a complete backward
orbit `s : ℕ → L` with `s 0 = y₀` and `∀ n, τ (s (n + 1)) = s n`. -/
theorem exists_backwardOrbit_of_mem_limitSet [FiniteDimensional K A]
    {L : LinearSubshift K G A} {τ : L → L} (hτ : IsLinearCAOn L L τ)
    {y₀ : L} (hy₀ : y₀ ∈ Dynamics.limitSet τ) :
    ∃ s : ℕ → L, s 0 = y₀ ∧ ∀ n : ℕ, τ (s (n + 1)) = s n := by
  rcases hτ with ⟨τExt, hτExt, hext⟩
  rcases exists_symmetric_one_mem_linearMemorySet hτExt with ⟨M, h1M, _, hM⟩
  have _ : IsDirectedOrder (PStar G × ℕ) :=
    ⟨fun a b ↦ ⟨(PStar.union a.1 b.1, max a.2 b.2),
      ⟨PStar.le_union_left a.1 b.1, le_max_left a.2 b.2⟩,
      ⟨PStar.le_union_right a.1 b.1, le_max_right a.2 b.2⟩⟩⟩
  let y₀Pat : ∀ Ω : PStar G, spaceTimeSpace L M Ω 0 := fun Ω ↦
    ⟨((spaceTimeWindow M Ω 0 : Finset G) : Set G).domRestrict y₀.1,
      (mem_spaceTimeSpace (L := L)).mpr ⟨y₀.1, y₀.2, rfl⟩⟩
  let B : ∀ i : PStar G × ℕ, AffineSubspace K (spaceTimeSpace L M i.1 i.2) := fun i ↦
    { carrier := {v | spaceTimeVert hM hext i.1 (Nat.zero_le i.2) v = y₀Pat i.1}
      smul_vsub_vadd_mem' := fun c v₁ v₂ v₃ hv₁ hv₂ hv₃ ↦ by
        change spaceTimeVert hM hext i.1 (Nat.zero_le i.2) (c • (v₁ - v₂) + v₃) = y₀Pat i.1
        have h1 : spaceTimeVert hM hext i.1 (Nat.zero_le i.2) v₁ = y₀Pat i.1 := hv₁
        have h2 : spaceTimeVert hM hext i.1 (Nat.zero_le i.2) v₂ = y₀Pat i.1 := hv₂
        have h3 : spaceTimeVert hM hext i.1 (Nat.zero_le i.2) v₃ = y₀Pat i.1 := hv₃
        rw [map_add, map_smul, map_sub, h1, h2, h3, sub_self, smul_zero, zero_add] }
  have hBne : ∀ i : PStar G × ℕ, (B i : Set (spaceTimeSpace L M i.1 i.2)).Nonempty := by
    rintro ⟨Ω, n⟩; rcases Dynamics.mem_limitSet_iff.mp hy₀ n with ⟨y, hy⟩
    refine ⟨⟨((spaceTimeWindow M Ω n : Finset G) : Set G).domRestrict y.1,
      (mem_spaceTimeSpace (L := L)).mpr ⟨y.1, y.2, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    rw [spaceTimeVert_of_domRestrict hM hext Ω (Nat.zero_le n) y _ rfl, Nat.sub_zero, hy]
  have hBmap : ∀ {i j : PStar G × ℕ} (hij : i ≤ j),
      Set.MapsTo (spaceTimeTrans hM hext hij) (B j) (B i) := by
    rintro ⟨Ω, n⟩ ⟨Ω', n'⟩ ⟨hΩ, hnn'⟩ v hv
    change spaceTimeVert hM hext Ω (Nat.zero_le n)
      (spaceTimeVert hM hext Ω hnn' (spaceTimeHoriz L M hΩ n' v)) = y₀Pat Ω
    rw [spaceTimeVert_comp hM hext Ω (Nat.zero_le n) hnn',
      spaceTimeVert_spaceTimeHoriz hM hext hΩ (Nat.zero_le n'), hv]
    apply Subtype.ext; ext ⟨g, hg⟩; rfl
  obtain ⟨c, hcB, hcCompat⟩ := AffineSubspace.nonempty_inverseLimit_linear
    (fun hij ↦ spaceTimeTrans hM hext hij)
    (spaceTimeTrans_id hM hext) (spaceTimeTrans_comp hM hext) B hBne hBmap
  have hrow : ∀ n : ℕ, ∃ x ∈ L, ∀ Ω : PStar G,
      ((spaceTimeWindow M Ω n : Finset G) : Set G).domRestrict x = (c (Ω, n)).1 := fun n ↦
    glue_pStar_patterns h1M n (fun Ω ↦ c (Ω, n)) fun {Ω Ω'} hΩ ↦ by
      have h := hcCompat (⟨hΩ, le_rfl⟩ : (Ω, n) ≤ (Ω', n))
      simpa only [spaceTimeTrans, LinearMap.comp_apply, spaceTimeVert_id] using h
  choose x hxMem hxAgree using hrow; let s : ℕ → L := fun n ↦ ⟨x n, hxMem n⟩
  refine ⟨s, Subtype.ext (funext fun g ↦ ?_), fun n ↦ Subtype.ext (funext fun g ↦ ?_)⟩
  · let Ω := PStar.pairOne g
    have h0 : c (Ω, 0) = y₀Pat Ω := by
      have h : spaceTimeVert hM hext Ω le_rfl (c (Ω, 0)) = y₀Pat Ω := hcB (Ω, 0)
      rwa [spaceTimeVert_id] at h
    have hg0 : g ∈ spaceTimeWindow M Ω 0 :=
      mem_spaceTimeWindow_of_mem h1M (PStar.self_mem_pairOne g) 0
    have h1 := (congr_fun (hxAgree 0 Ω) ⟨g, hg0⟩).trans
      (congr_fun (congr_arg Subtype.val h0) ⟨g, hg0⟩)
    simpa [s, y₀Pat, Set.domRestrict_apply] using h1
  · let Ω := PStar.pairOne g
    have hstep : spaceTimeVert hM hext Ω (Nat.le_succ n) (c (Ω, n + 1)) = c (Ω, n) := by
      have h := hcCompat (⟨le_rfl, Nat.le_succ n⟩ : (Ω, n) ≤ (Ω, n + 1))
      simpa only [spaceTimeTrans, LinearMap.comp_apply, spaceTimeHoriz_id] using h
    have hv := spaceTimeVert_of_domRestrict hM hext Ω (Nat.le_succ n) (s (n + 1))
      (c (Ω, n + 1)) (hxAgree (n + 1) Ω).symm
    have hgW : g ∈ spaceTimeWindow M Ω n :=
      mem_spaceTimeWindow_of_mem h1M (PStar.self_mem_pairOne g) n
    have h2 : (spaceTimeVert hM hext Ω (Nat.le_succ n) (c (Ω, n + 1))).1 ⟨g, hgW⟩ =
        (τ (s (n + 1))).1 g := by
      simpa [Set.domRestrict_apply, show n.succ - n = 1 by omega] using congr_fun hv ⟨g, hgW⟩
    simpa [s, Set.domRestrict_apply] using
      h2.symm.trans ((congr_fun (congr_arg Subtype.val hstep) ⟨g, hgW⟩).trans
        (congr_fun (hxAgree n Ω) ⟨g, hgW⟩).symm)
/-- Surjectivity of `backwardOrbitHead τ : BackwardOrbit τ → Dynamics.limitSet τ`. -/
theorem surjective_backwardOrbitHead [FiniteDimensional K A]
    {L : LinearSubshift K G A} {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    Function.Surjective (backwardOrbitHead τ) := by
  rintro ⟨y₀, hy₀⟩; rcases exists_backwardOrbit_of_mem_limitSet hτ hy₀ with ⟨s, hs0, hstep⟩
  exact ⟨⟨s, hstep⟩, Subtype.ext hs0⟩
/-- Strict invariance of the limit set: `τ '' Dynamics.limitSet τ = Dynamics.limitSet τ`. -/
theorem image_limitSet_eq_of_isLinearCAOn [FiniteDimensional K A]
    {L : LinearSubshift K G A} {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    τ '' Dynamics.limitSet τ = Dynamics.limitSet τ :=
  (Dynamics.image_limitSet_eq_iff_forall_backwardOrbit τ).mpr fun _ hy₀ ↦
    exists_backwardOrbit_of_mem_limitSet hτ hy₀
end SpaceTimeSystem

/-! ### Section 4: The closed image property for linear cellular automata -/

section ClosedImage
variable {K G B A : Type*} [Field K] [Group G]
  [AddCommGroup B] [Module K B] [UniformSpace B]
  [AddCommGroup A] [Module K A] [UniformSpace A]
/-- Closed image property: for any linear subshift `L ⊆ B^G` over finite-dimensional `B` and any
linear cellular automaton `τ : B^G → A^G` into discrete `A`, `τ '' L` is closed in `G → A`. -/
theorem isClosed_image_of_isLinearCA [FiniteDimensional K B] [DiscreteTopology A]
    (L : LinearSubshift K G B) {τ : (G → B) → (G → A)} (hτ : IsLinearCA K τ) :
    IsClosed (τ '' (L : Set (G → B))) := by
  rw [← closure_subset_iff_isClosed]; intro x hx
  rcases exists_symmetric_one_mem_linearMemorySet hτ with ⟨M, h1M, _, hM⟩
  have hlin := (hasLinearMemorySet_iff_hasMemorySet_and_linear (K := K)).mp hM
  let τLin : (G → B) →ₗ[K] (G → A) :=
    { toFun := τ, map_add' := hlin.2.1, map_smul' := hlin.2.2 }
  let q : ∀ Ω : PStar G, spaceTimeSpace L M Ω 1 →ₗ[K] (↥(Ω.1 : Set G) → A) := fun Ω ↦
    (restrictLinearMap K A (Ω.1 : Set G)).comp
      (τLin.comp ((extZeroLinearMap K B ((spaceTimeWindow M Ω 1 : Finset G) : Set G)).comp
        (spaceTimeSpace L M Ω 1).subtype))
  have hq_domRestrict : ∀ (Ω : PStar G) (y : G → B) (v : spaceTimeSpace L M Ω 1),
      v.1 = ((spaceTimeWindow M Ω 1 : Finset G) : Set G).domRestrict y →
        q Ω v = (Ω.1 : Set G).domRestrict (τ y) := by
    intro Ω y v hv; ext ⟨ω, hω⟩
    simp only [q, LinearMap.comp_apply, restrictLinearMap_apply, Set.domRestrict_apply,
      Submodule.coe_subtype]
    change τ (extZeroLinearMap K B ((spaceTimeWindow M Ω 1 : Finset G) : Set G) v.1) ω = τ y ω
    refine hM.eq_of_eqOn fun m hm ↦ ?_
    have hωm : ω * m ∈ spaceTimeWindow M Ω 1 :=
      mem_spaceTimeWindow.mpr ⟨ω, hω, m, (finsetPow_one M).symm ▸ hm, rfl⟩
    rw [extZeroLinearMap_apply_mem K B _ hωm, hv, Set.domRestrict_apply]
  let Z : ∀ Ω : PStar G, AffineSubspace K (spaceTimeSpace L M Ω 1) := fun Ω ↦
    { carrier := {v | q Ω v = (Ω.1 : Set G).domRestrict x}
      smul_vsub_vadd_mem' := fun c v₁ v₂ v₃ hv₁ hv₂ hv₃ ↦ by
        change q Ω (c • (v₁ - v₂) + v₃) = (Ω.1 : Set G).domRestrict x
        have h1 : q Ω v₁ = (Ω.1 : Set G).domRestrict x := hv₁
        have h2 : q Ω v₂ = (Ω.1 : Set G).domRestrict x := hv₂
        have h3 : q Ω v₃ = (Ω.1 : Set G).domRestrict x := hv₃
        rw [map_add, map_smul, map_sub, h1, h2, h3, sub_self, smul_zero, zero_add] }
  have hZne : ∀ Ω : PStar G, (Z Ω : Set (spaceTimeSpace L M Ω 1)).Nonempty := fun Ω ↦ by
    let U : Set (G → A) := ⋂ ω : ↥(Ω.1 : Set G), {z : G → A | z ω.1 = x ω.1}
    have hUo : IsOpen U := isOpen_iInter_of_finite fun ω : ↥(Ω.1 : Set G) ↦
      (isOpen_discrete ({x ω.1} : Set A)).preimage
        (continuous_apply ω.1 : Continuous fun z : G → A ↦ z ω.1)
    rcases mem_closure_iff.mp hx U hUo (Set.mem_iInter.mpr fun _ ↦ rfl) with ⟨_, hzU, y, hyL, rfl⟩
    refine ⟨⟨((spaceTimeWindow M Ω 1 : Finset G) : Set G).domRestrict y,
      (mem_spaceTimeSpace (L := L)).mpr ⟨y, hyL, rfl⟩⟩, ?_⟩
    change q Ω _ = (Ω.1 : Set G).domRestrict x
    rw [hq_domRestrict Ω y _ rfl]; ext ⟨ω, hω⟩; exact Set.mem_iInter.mp hzU ⟨ω, hω⟩
  have hZmap : ∀ {Ω Ω' : PStar G} (hΩ : Ω ≤ Ω'),
      Set.MapsTo (spaceTimeHoriz L M hΩ 1) (Z Ω') (Z Ω) := by
    intro Ω Ω' hΩ v hv
    rcases (mem_spaceTimeSpace (L := L)).mp v.2 with ⟨y, _, hyEq⟩
    have hv' : (spaceTimeHoriz L M hΩ 1 v).1 =
        ((spaceTimeWindow M Ω 1 : Finset G) : Set G).domRestrict y := by
      ext ⟨g, hg⟩; rw [spaceTimeHoriz_apply, Set.domRestrict_apply]
      simpa [Set.domRestrict_apply] using
        (congr_fun hyEq ⟨g, spaceTimeWindow_mono_left M hΩ 1 hg⟩).symm
    change q Ω (spaceTimeHoriz L M hΩ 1 v) = (Ω.1 : Set G).domRestrict x
    rw [hq_domRestrict Ω y _ hv']
    have hvEq := (hq_domRestrict Ω' y v hyEq.symm).symm.trans hv
    ext ⟨ω, hω⟩; simpa [Set.domRestrict_apply] using congr_fun hvEq ⟨ω, hΩ hω⟩
  obtain ⟨c, hcZ, hcCompat⟩ := AffineSubspace.nonempty_inverseLimit_linear
    (fun hΩ ↦ spaceTimeHoriz L M hΩ 1) (fun Ω ↦ spaceTimeHoriz_id L M Ω 1)
    (fun h₁ h₂ ↦ spaceTimeHoriz_comp L M h₁ h₂ 1) Z hZne hZmap
  obtain ⟨y, hyMem, hyAgree⟩ := glue_pStar_patterns h1M 1 c hcCompat
  refine ⟨y, hyMem, funext fun g ↦ ?_⟩
  let Ω := PStar.pairOne g
  have hqEq := (hq_domRestrict Ω y (c Ω) (hyAgree Ω).symm).symm.trans (hcZ Ω)
  simpa [Set.domRestrict_apply] using congr_fun hqEq ⟨g, PStar.self_mem_pairOne g⟩
/-- The image of a linear subshift `L ⊆ B^G` under a linear CA `τ : B^G → A^G`. -/
def imageLinearSubshift [FiniteDimensional K B] [DiscreteTopology A]
    (L : LinearSubshift K G B) {τ : (G → B) → (G → A)} (hτ : IsLinearCA K τ) :
    LinearSubshift K G A where
  carrier := τ '' (L : Set (G → B))
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x + y, L.add_mem hx hy,
      ((isLinearCA_iff_isCellularAutomaton_and_linear (K := K)).mp hτ).2.1 x y⟩
  zero_mem' := ⟨0, L.zero_mem, by
    simpa using ((isLinearCA_iff_isCellularAutomaton_and_linear (K := K)).mp hτ).2.2 (0 : K) 0⟩
  smul_mem' := by
    rintro c _ ⟨x, hx, rfl⟩
    exact ⟨c • x, L.smul_mem c hx,
      ((isLinearCA_iff_isCellularAutomaton_and_linear (K := K)).mp hτ).2.2 c x⟩
  isClosed' := isClosed_image_of_isLinearCA L hτ
  shift_mem' := by
    rintro g _ ⟨x, hx, rfl⟩; exact ⟨shiftAct g x, L.shift_mem g hx, hτ.shift_equivariant g x⟩
@[simp, grind =] theorem coe_imageLinearSubshift [FiniteDimensional K B] [DiscreteTopology A]
    (L : LinearSubshift K G B) {τ : (G → B) → (G → A)} (hτ : IsLinearCA K τ) :
    (imageLinearSubshift L hτ : Set (G → A)) = τ '' (L : Set (G → B)) := rfl
@[simp, grind =] theorem mem_imageLinearSubshift [FiniteDimensional K B] [DiscreteTopology A]
    (L : LinearSubshift K G B) {τ : (G → B) → (G → A)} (hτ : IsLinearCA K τ) {y : G → A} :
    y ∈ imageLinearSubshift L hτ ↔ y ∈ τ '' (L : Set (G → B)) := Iff.rfl
/-- Every iterated range `Set.range (τ^[n])` of a linear CA `τ : L → L` over a finite-dimensional
discrete alphabet is closed in `L`. -/
theorem isClosed_range_iterate_of_isLinearCAOn [FiniteDimensional K A] [DiscreteTopology A]
    {L : LinearSubshift K G A} {τ : L → L} (hτ : IsLinearCAOn L L τ) (n : ℕ) :
    IsClosed (Set.range (τ^[n])) := by
  rcases hτ.iterate n with ⟨τ', hτ', hext⟩
  have hpre : Set.range (τ^[n]) = Subtype.val ⁻¹' (τ' '' (L : Set (G → A))) := by
    ext y; simp only [Set.mem_range, Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, by rw [← hext x, hx]⟩,
      fun ⟨x, hxL, hxy⟩ ↦ ⟨⟨x, hxL⟩, Subtype.ext (by rw [hext ⟨x, hxL⟩, hxy])⟩⟩
  rw [hpre]; exact (isClosed_image_of_isLinearCA L hτ').preimage continuous_subtype_val
/-- The `n`-th iterated range `Subtype.val '' Set.range (τ^[n])` as a `LinearSubshift K G A`. -/
def iterateRangeLinearSubshift [FiniteDimensional K A] [DiscreteTopology A]
    (L : LinearSubshift K G A) (τ : L → L) (hτ : IsLinearCAOn L L τ) (n : ℕ) :
    LinearSubshift K G A where
  carrier := Subtype.val '' Set.range (τ^[n])
  add_mem' := by
    rintro _ _ ⟨_, ⟨x, rfl⟩, rfl⟩ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨τ^[n] (x + y), ⟨x + y, rfl⟩,
      congr_arg Subtype.val ((hτ.iterate n).toLinearMap.map_add x y)⟩
  zero_mem' := ⟨τ^[n] 0, ⟨0, rfl⟩, congr_arg Subtype.val (hτ.iterate n).toLinearMap.map_zero⟩
  smul_mem' := by
    rintro c _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨τ^[n] (c • x), ⟨c • x, rfl⟩,
      congr_arg Subtype.val ((hτ.iterate n).toLinearMap.map_smul c x)⟩
  isClosed' := by
    rcases hτ.iterate n with ⟨τ', hτ', hext⟩
    have heq : Subtype.val '' Set.range (τ^[n]) = τ' '' (L : Set (G → A)) := by
      ext y; simp only [Set.mem_image, Set.mem_range, SetLike.mem_coe]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, hxy⟩ ↦ ⟨x.1, x.2, (hext x).symm.trans hxy⟩,
        fun ⟨x, hxL, hxy⟩ ↦ ⟨τ^[n] ⟨x, hxL⟩, ⟨⟨x, hxL⟩, rfl⟩, by rw [hext ⟨x, hxL⟩, hxy]⟩⟩
    rw [heq]; exact isClosed_image_of_isLinearCA L hτ'
  shift_mem' := by
    rintro g _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨τ^[n] (g • x), ⟨g • x, rfl⟩,
      congr_arg Subtype.val ((hτ.iterate n).shift_equivariant g x)⟩
@[simp, grind =] theorem coe_iterateRangeLinearSubshift [FiniteDimensional K A] [DiscreteTopology A]
    (L : LinearSubshift K G A) (τ : L → L) (hτ : IsLinearCAOn L L τ) (n : ℕ) :
    (iterateRangeLinearSubshift L τ hτ n : Set (G → A)) = Subtype.val '' Set.range (τ^[n]) := rfl
@[simp, grind =] theorem mem_iterateRangeLinearSubshift [FiniteDimensional K A] [DiscreteTopology A]
    (L : LinearSubshift K G A) (τ : L → L) (hτ : IsLinearCAOn L L τ) (n : ℕ) {x : G → A} :
    x ∈ iterateRangeLinearSubshift L τ hτ n ↔ ∃ y : L, (τ^[n] y : G → A) = x := by
  change x ∈ Subtype.val '' Set.range (τ^[n]) ↔ _; simp only [Set.mem_image, Set.mem_range]
  exact ⟨fun ⟨_, ⟨y, rfl⟩, h⟩ ↦ ⟨y, h⟩, fun ⟨y, h⟩ ↦ ⟨τ^[n] y, ⟨y, rfl⟩, h⟩⟩
/-- The iterated range linear subshifts form a descending chain. -/
theorem iterateRangeLinearSubshift_antitone [FiniteDimensional K A] [DiscreteTopology A]
    (L : LinearSubshift K G A) (τ : L → L) (hτ : IsLinearCAOn L L τ) :
    Antitone (iterateRangeLinearSubshift L τ hτ) := fun m n hmn _ hx ↦ by
  rcases (mem_iterateRangeLinearSubshift L τ hτ n).mp hx with ⟨y, rfl⟩
  exact (mem_iterateRangeLinearSubshift L τ hτ m).mpr
    ⟨τ^[n - m] y, by rw [← Function.iterate_add_apply, Nat.add_sub_of_le hmn]⟩
/-- The infimum of `iterateRangeLinearSubshift L τ hτ` has carrier `Subtype.val '' limitSet τ`. -/
theorem coe_iInf_iterateRangeLinearSubshift [FiniteDimensional K A] [DiscreteTopology A]
    (L : LinearSubshift K G A) (τ : L → L) (hτ : IsLinearCAOn L L τ) :
    ((⨅ n, iterateRangeLinearSubshift L τ hτ n : LinearSubshift K G A) : Set (G → A)) =
      Subtype.val '' Dynamics.limitSet τ := by
  ext x; rw [LinearSubshift.coe_iInf, Set.mem_iInter]
  simp only [coe_iterateRangeLinearSubshift, Set.mem_image, Dynamics.mem_limitSet_iff]
  refine ⟨fun h ↦ ?_, fun ⟨y, hy, hyx⟩ n ↦ ⟨y, hy n, hyx⟩⟩
  rcases h 0 with ⟨_, ⟨y, rfl⟩, rfl⟩; refine ⟨y, fun n ↦ ?_, rfl⟩
  rcases h n with ⟨z, hz, hzy⟩; rwa [Subtype.ext hzy] at hz
/-- The limit set `Dynamics.limitSet τ` of a linear CA `τ : L → L` is closed in `L`. -/
theorem isClosed_limitSet_of_isLinearCAOn [FiniteDimensional K A] [DiscreteTopology A]
    {L : LinearSubshift K G A} {τ : L → L} (hτ : IsLinearCAOn L L τ) :
    IsClosed (Dynamics.limitSet τ) := by
  rw [Dynamics.limitSet_def]
  exact isClosed_iInter fun n ↦ isClosed_range_iterate_of_isLinearCAOn hτ n
end ClosedImage

/-! ### Section 5: Descending chain condition and groups of `K`-linear Markov type -/

section DescendingChainCondition
variable {K G A : Type*} [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]
private lemma exists_monotone_finset_exhausting [Countable G] (D : Finset G) :
    ∃ M : ℕ → Finset G, Monotone M ∧ D ⊆ M 0 ∧ ∀ g : G, ∃ n : ℕ, g ∈ M n := by
  classical
  have _ : Nonempty G := ⟨1⟩; obtain ⟨e, he⟩ := exists_surjective_nat G
  refine ⟨fun n ↦ D ∪ (Finset.range n).image e,
    fun _ _ hmn ↦ Finset.union_subset_union_right
      (Finset.image_subset_image (Finset.range_mono hmn)),
    Finset.subset_union_left, fun g ↦ ?_⟩
  obtain ⟨k, rfl⟩ := he g
  exact ⟨k + 1, Finset.mem_union_right _
    (Finset.mem_image_of_mem e (Finset.mem_range.mpr (Nat.lt_succ_self k)))⟩
/-- Characterization of linear SFTs over countable groups by the descending chain condition. -/
theorem isSFT_iff_dcc_of_countable [Countable G] [FiniteDimensional K A] [DiscreteTopology A]
    (L : LinearSubshift K G A) :
    IsSFT (L : Set (G → A)) ↔
      ∀ (S : ℕ → LinearSubshift K G A), Antitone S → (⨅ n, S n) = L →
        ∃ n₀ : ℕ, ∀ n ≥ n₀, S n = S n₀ := by
  classical
  constructor
  · rintro ⟨D, P, hDP⟩ S hSanti hSinf
    obtain ⟨M, hMmono, hDM, hMexh⟩ := exists_monotone_finset_exhausting D
    let X : ∀ (i j : ℕ), Submodule K (↥((M i : Finset G) : Set G) → A) :=
      fun i j ↦ (S j).patternSubmodule (M i : Set G)
    have hXanti : ∀ i, Antitone (X i) := fun _ _ _ hj _ ⟨x, hx, hxEq⟩ ↦ ⟨x, hSanti hj hx, hxEq⟩
    have hmin_ex : ∃ d : ℕ, ∃ j : ℕ, Module.finrank K (X 0 j) = d :=
      ⟨Module.finrank K (X 0 0), 0, rfl⟩
    obtain ⟨j₀, hj₀⟩ := Nat.find_spec hmin_ex
    have hX0_eq : ∀ j ≥ j₀, X 0 j = X 0 j₀ := fun j hj ↦
      Submodule.eq_of_le_of_finrank_eq (hXanti 0 hj)
        (le_antisymm (Submodule.finrank_mono (hXanti 0 hj))
          (hj₀ ▸ Nat.find_min' hmin_ex ⟨j, rfl⟩))
    have hW_sub : X 0 j₀ ≤ L.patternSubmodule (M 0 : Set G) := fun w hw ↦ by
      let V : ℕ × ℕ → Type _ := fun p ↦ ↥((M p.1 : Finset G) : Set G) → A
      let f : ∀ {p q : ℕ × ℕ}, p ≤ q → V q →ₗ[K] V p := fun hpq ↦
        { toFun := fun v g ↦ v ⟨g.1, hMmono hpq.1 g.2⟩, map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let Z : ∀ p : ℕ × ℕ, AffineSubspace K (V p) := fun p ↦
        { carrier := {v | v ∈ X p.1 p.2 ∧
            ∀ g : ↥((M 0 : Finset G) : Set G), v ⟨g.1, hMmono (Nat.zero_le p.1) g.2⟩ = w g}
          smul_vsub_vadd_mem' := fun c v₁ v₂ v₃ hv₁ hv₂ hv₃ ↦
            ⟨(X p.1 p.2).add_mem ((X p.1 p.2).smul_mem c ((X p.1 p.2).sub_mem hv₁.1 hv₂.1)) hv₃.1,
              fun g ↦ by
                change c • (v₁ _ - v₂ _) + v₃ _ = w g
                rw [hv₁.2 g, hv₂.2 g, hv₃.2 g, sub_self, smul_zero, zero_add]⟩ }
      have hZne : ∀ p : ℕ × ℕ, (Z p : Set (V p)).Nonempty := by
        rintro ⟨i, j⟩
        have hwk : w ∈ X 0 (max j j₀) := (hX0_eq (max j j₀) (le_max_right j j₀)).symm ▸ hw
        rcases ((S (max j j₀)).mem_patternSubmodule (M 0 : Set G)).mp hwk with ⟨x, hxk, hxEq⟩
        refine ⟨((M i : Finset G) : Set G).domRestrict x,
          ((S j).mem_patternSubmodule (M i : Set G)).mpr ⟨x, hSanti (le_max_left j j₀) hxk, rfl⟩,
          fun g ↦ by simpa [Set.domRestrict_apply] using congr_fun hxEq g⟩
      have hZmap : ∀ {p q : ℕ × ℕ} (hpq : p ≤ q), Set.MapsTo (f hpq) (Z q) (Z p) := by
        rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨hi, hj⟩ v ⟨hvX, hvw⟩
        rcases ((S j').mem_patternSubmodule (M i' : Set G)).mp hvX with ⟨x, hxj', hxEq⟩
        refine ⟨((S j).mem_patternSubmodule (M i : Set G)).mpr ⟨x, hSanti hj hxj', ?_⟩,
          fun g ↦ hvw g⟩
        ext ⟨g, hg⟩; simpa [f, Set.domRestrict_apply] using congr_fun hxEq ⟨g, hMmono hi hg⟩
      obtain ⟨c, hcZ, hcCompat⟩ := AffineSubspace.nonempty_inverseLimit_linear
        f (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) Z hZne hZmap
      let y : G → A := fun g ↦ c ((hMexh g).choose, 0) ⟨g, (hMexh g).choose_spec⟩
      have hyAgree : ∀ (i j : ℕ), ((M i : Finset G) : Set G).domRestrict y = c (i, j) := by
        intro i j; ext ⟨g, hg⟩; let i₁ := (hMexh g).choose; let i₂ := max i i₁
        have hv1 : c (i₂, j) ⟨g, hMmono (le_max_left i i₁) hg⟩ = c (i, j) ⟨g, hg⟩ :=
          congr_fun (hcCompat (⟨le_max_left i i₁, le_rfl⟩ : (i, j) ≤ (i₂, j))) ⟨g, hg⟩
        have hv2 : c (i₂, j) ⟨g, hMmono (le_max_right i i₁) (hMexh g).choose_spec⟩ =
            c (i₁, 0) ⟨g, (hMexh g).choose_spec⟩ :=
          congr_fun (hcCompat (⟨le_max_right i i₁, Nat.zero_le j⟩ : (i₁, 0) ≤ (i₂, j)))
            ⟨g, (hMexh g).choose_spec⟩
        exact hv2.symm.trans hv1
      have hyL : y ∈ L := by
        rw [← hSinf, LinearSubshift.mem_iInf]
        exact fun j ↦ (S j).mem_of_forall_exhausting_patternSubmodule hMmono hMexh fun i ↦ by
          rw [hyAgree i j]; exact (hcZ (i, j)).1
      exact (L.mem_patternSubmodule (M 0 : Set G)).mpr
        ⟨y, hyL, funext fun g ↦ (congr_fun (hyAgree 0 0) g).trans ((hcZ (0, 0)).2 g)⟩
    have hSj₀_le : S j₀ ≤ L := fun x hx ↦ by
      rw [← SetLike.mem_coe, hDP, sftSet_eq_sftSet_patternSet (D := (D : Set G))
        (E := (M 0 : Set G)) (Finset.coe_subset.mpr hDM), ← hDP, mem_sftSet]
      exact fun g ↦ hW_sub ⟨shiftAct g⁻¹ x, (S j₀).shift_mem g⁻¹ hx, rfl⟩
    refine ⟨j₀, fun n hn ↦ le_antisymm (hSanti hn) ?_⟩
    calc S j₀ ≤ L := hSj₀_le
      _ = ⨅ k, S k := hSinf.symm
      _ ≤ S n := iInf_le S n
  · intro hdcc
    obtain ⟨M, hMmono, _, hMexh⟩ := exists_monotone_finset_exhausting (∅ : Finset G)
    let S : ℕ → LinearSubshift K G A := fun n ↦
      sftLinearSubshift (M n) (L.patternSubmodule (M n : Set G))
    have hSanti : Antitone S := fun m n hmn x hx g ↦ by
      rcases (L.mem_patternSubmodule (M n : Set G)).mp (hx g) with ⟨y, hyL, hyEq⟩
      refine (L.mem_patternSubmodule (M m : Set G)).mpr ⟨y, hyL, ?_⟩
      ext ⟨d, hd⟩; simpa [Set.domRestrict_apply] using congr_fun hyEq ⟨d, hMmono hmn hd⟩
    have hLle : ∀ n, L ≤ S n := fun n x hx g ↦ ⟨shiftAct g⁻¹ x, L.shift_mem g⁻¹ hx, rfl⟩
    have hSinf : (⨅ n, S n) = L := le_antisymm (fun x hx ↦ by
      rw [LinearSubshift.mem_iInf] at hx
      exact L.mem_of_forall_exhausting_patternSubmodule hMmono hMexh fun n ↦ by
        have h1 : (M n : Set G).domRestrict (shiftAct (1 : G)⁻¹ x) ∈
            L.patternSubmodule (M n : Set G) := hx n 1
        simpa only [inv_one, shiftAct_one] using h1) (le_iInf hLle)
    obtain ⟨n₀, hn₀⟩ := hdcc S hSanti hSinf
    have hEq : L = S n₀ := le_antisymm (hLle n₀) (by
      rw [← hSinf]; exact le_iInf fun n ↦
        (le_total n n₀).elim (fun hle ↦ hSanti hle) (fun hge ↦ by rw [hn₀ n hge]))
    exact ⟨M n₀, (L.patternSubmodule (M n₀ : Set G) : Set _), congr_arg SetLike.coe hEq⟩
/-- Over a countable group `G` and finite-dimensional discrete `A`, every linear subshift is an
SFT if and only if `LinearSubshift K G A` satisfies the descending chain condition. -/
theorem forall_isSFT_iff_dcc_of_countable [Countable G] [FiniteDimensional K A]
    [DiscreteTopology A] :
    (∀ L : LinearSubshift K G A, IsSFT (L : Set (G → A))) ↔
      ∀ (S : ℕ → LinearSubshift K G A), Antitone S → ∃ n₀ : ℕ, ∀ n ≥ n₀, S n = S n₀ :=
  ⟨fun hSFT S hSanti ↦ (isSFT_iff_dcc_of_countable (⨅ n, S n)).mp (hSFT _) S hSanti rfl,
    fun hdcc L ↦ (isSFT_iff_dcc_of_countable L).mpr fun S hSanti _ ↦ hdcc S hSanti⟩
end DescendingChainCondition

section LinearMarkovType
universe uK uG uA uB
section MapLinearEquiv
variable {K : Type uK} {G : Type uG} {A : Type uA} {B : Type uB}
  [Field K] [Group G] [AddCommGroup A] [Module K A] [UniformSpace A]
  [AddCommGroup B] [Module K B] [UniformSpace B] [DiscreteTopology B]
/-- Transfer a linear subshift `L ⊆ A^G` along a `K`-linear equivalence `e : A ≃ₗ[K] B`. -/
def LinearSubshift.mapLinearEquiv (L : LinearSubshift K G A) (e : A ≃ₗ[K] B) :
    LinearSubshift K G B where
  carrier := (fun y : G → B ↦ fun g ↦ e.symm (y g)) ⁻¹' (L : Set (G → A))
  add_mem' {y₁ y₂} h₁ h₂ := by
    have h : (fun g ↦ e.symm (y₁ g)) + (fun g ↦ e.symm (y₂ g)) ∈ L := L.add_mem h₁ h₂
    have heq : (fun g ↦ e.symm ((y₁ + y₂) g)) =
        (fun g ↦ e.symm (y₁ g)) + (fun g ↦ e.symm (y₂ g)) :=
      funext fun g ↦ map_add e.symm (y₁ g) (y₂ g)
    change (fun g ↦ e.symm ((y₁ + y₂) g)) ∈ L; rwa [heq]
  zero_mem' := by
    have heq : (fun _ : G ↦ e.symm (0 : B)) = (0 : G → A) := funext fun _ ↦ map_zero e.symm
    change (fun _ : G ↦ e.symm (0 : B)) ∈ L; rw [heq]; exact L.zero_mem
  smul_mem' c {y} hy := by
    have h : c • (fun g ↦ e.symm (y g)) ∈ L := L.smul_mem c hy
    have heq : (fun g ↦ e.symm ((c • y) g)) = c • (fun g ↦ e.symm (y g)) :=
      funext fun g ↦ map_smul e.symm c (y g)
    change (fun g ↦ e.symm ((c • y) g)) ∈ L; rwa [heq]
  isClosed' := L.isClosed.preimage
    (continuous_pi fun g ↦ continuous_of_discreteTopology.comp (continuous_apply g))
  shift_mem' k y hy := L.shift_mem k hy
@[simp, grind =] theorem LinearSubshift.mem_mapLinearEquiv (L : LinearSubshift K G A)
    (e : A ≃ₗ[K] B) {y : G → B} : y ∈ L.mapLinearEquiv e ↔ (fun g ↦ e.symm (y g)) ∈ L := Iff.rfl
theorem LinearSubshift.coe_mapLinearEquiv_eq_image (L : LinearSubshift K G A) (e : A ≃ₗ[K] B) :
    (L.mapLinearEquiv e : Set (G → B)) =
      (fun x : G → A ↦ fun g ↦ e (x g)) '' (L : Set (G → A)) := by
  ext y; simp only [SetLike.mem_coe, LinearSubshift.mem_mapLinearEquiv, Set.mem_image]
  refine ⟨fun hy ↦ ⟨fun g ↦ e.symm (y g), hy, funext fun g ↦ e.apply_symm_apply (y g)⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩; simpa [e.symm_apply_apply] using hx
private lemma isSFT_mapLinearEquiv_of_isSFT {L : LinearSubshift K G A} (e : A ≃ₗ[K] B)
    (h : IsSFT (L : Set (G → A))) : IsSFT (L.mapLinearEquiv e : Set (G → B)) := by
  rcases h with ⟨D, P, hDP⟩; refine ⟨D, {q | (fun d ↦ e.symm (q d)) ∈ P}, ?_⟩; ext y
  rw [SetLike.mem_coe, LinearSubshift.mem_mapLinearEquiv, ← SetLike.mem_coe, hDP,
    mem_sftSet, mem_sftSet]; rfl
@[simp, grind =] theorem LinearSubshift.mapLinearEquiv_symm_mapLinearEquiv [DiscreteTopology A]
    (L : LinearSubshift K G A) (e : A ≃ₗ[K] B) :
    (L.mapLinearEquiv e).mapLinearEquiv e.symm = L := by
  ext x; simp [LinearSubshift.mem_mapLinearEquiv]
/-- Transferring a linear subshift along a `K`-linear equivalence preserves `IsSFT`. -/
theorem isSFT_map_linearEquiv_iff [DiscreteTopology A] (L : LinearSubshift K G A) (e : A ≃ₗ[K] B) :
    IsSFT (L.mapLinearEquiv e : Set (G → B)) ↔ IsSFT (L : Set (G → A)) :=
  ⟨fun h ↦ by
      simpa only [LinearSubshift.mapLinearEquiv_symm_mapLinearEquiv] using
        isSFT_mapLinearEquiv_of_isSFT e.symm h,
    isSFT_mapLinearEquiv_of_isSFT e⟩
end MapLinearEquiv
/-- A group `G` is of `K`-linear Markov type if every linear subshift over every finite-dimensional
`K`-vector space (equivalently, every `Fin d → K` with the discrete uniformity) is an SFT. -/
def IsLinearMarkovType (K : Type uK) (G : Type uG) [Field K] [Group G] : Prop :=
  ∀ (d : ℕ) (L : @LinearSubshift K G (Fin d → K) _ _ _ _ ⊥), IsSFT (L : Set (G → Fin d → K))
theorem isLinearMarkovType_def (K : Type uK) (G : Type uG) [Field K] [Group G] :
    IsLinearMarkovType K G ↔
      ∀ (d : ℕ) (L : @LinearSubshift K G (Fin d → K) _ _ _ _ ⊥),
        IsSFT (L : Set (G → Fin d → K)) := Iff.rfl
/-- If `G` is of `K`-linear Markov type, then every linear subshift over any finite-dimensional
discrete `K`-vector space `A` (in any universe) is an SFT. -/
theorem IsLinearMarkovType.isSFT {K : Type uK} {G : Type uG} {A : Type uA}
    [Field K] [Group G] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [UniformSpace A] [DiscreteUniformity A]
    (h : IsLinearMarkovType K G) (L : LinearSubshift K G A) : IsSFT (L : Set (G → A)) := by
  let _ : UniformSpace (Fin (Module.finrank K A) → K) := ⊥
  have _ : DiscreteUniformity (Fin (Module.finrank K A) → K) := ⟨rfl⟩
  let e : A ≃ₗ[K] (Fin (Module.finrank K A) → K) := (Module.finBasis K A).equivFun
  exact (isSFT_map_linearEquiv_iff L e).mp (h (Module.finrank K A) (L.mapLinearEquiv e))
/-- If `G` is a countable group of `K`-linear Markov type, then every descending sequence of
linear subshifts over any finite-dimensional discrete `K`-vector space eventually stabilizes. -/
theorem IsLinearMarkovType.dcc_of_countable {K : Type uK} {G : Type uG} {A : Type uA}
    [Field K] [Group G] [Countable G] [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [UniformSpace A] [DiscreteUniformity A]
    (h : IsLinearMarkovType K G) (S : ℕ → LinearSubshift K G A) (hS : Antitone S) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, S n = S n₀ :=
  forall_isSFT_iff_dcc_of_countable.mp (fun L ↦ h.isSFT L) S hS
/-- Universe-polymorphic characterization of `IsLinearMarkovType`: `G` is of `K`-linear Markov type
if and only if every linear subshift over every finite-dimensional discrete `K`-vector space in
`Type max uK uA` is an SFT. -/
theorem isLinearMarkovType_iff_forall_finiteDimensional
    (K : Type uK) (G : Type uG) [Field K] [Group G] :
    IsLinearMarkovType K G ↔
      ∀ (A : Type max uK uA) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
        [UniformSpace A] [DiscreteUniformity A] (L : LinearSubshift K G A),
        IsSFT (L : Set (G → A)) := by
  refine ⟨fun h A _ _ _ _ _ L ↦ h.isSFT L, fun h d L ↦ ?_⟩
  let _ : UniformSpace (Fin d → K) := ⊥
  have _ : DiscreteUniformity (Fin d → K) := ⟨rfl⟩
  let _ : UniformSpace (ULift.{uA} (Fin d → K)) := ⊥
  have _ : DiscreteUniformity (ULift.{uA} (Fin d → K)) := ⟨rfl⟩
  let e : (Fin d → K) ≃ₗ[K] ULift.{uA} (Fin d → K) := ULift.moduleEquiv.symm
  have _ : FiniteDimensional K (ULift.{uA} (Fin d → K)) := e.finiteDimensional
  exact (isSFT_map_linearEquiv_iff L e).mp (h (ULift.{uA} (Fin d → K)) (L.mapLinearEquiv e))
/-- Over a countable group `G`, `IsLinearMarkovType K G` is equivalent to the descending chain
condition for linear subshifts over every finite-dimensional discrete `K`-vector space in
`Type max uK uA`. -/
theorem isLinearMarkovType_iff_dcc_of_countable
    (K : Type uK) (G : Type uG) [Field K] [Group G] [Countable G] :
    IsLinearMarkovType K G ↔
      ∀ (A : Type max uK uA) [AddCommGroup A] [Module K A] [FiniteDimensional K A]
        [UniformSpace A] [DiscreteUniformity A] (S : ℕ → LinearSubshift K G A),
        Antitone S → ∃ n₀ : ℕ, ∀ n ≥ n₀, S n = S n₀ := by
  rw [isLinearMarkovType_iff_forall_finiteDimensional.{uK, uG, uA}]
  exact ⟨fun h A _ _ _ _ _ ↦ forall_isSFT_iff_dcc_of_countable.mp (h A),
    fun h A _ _ _ _ _ ↦ forall_isSFT_iff_dcc_of_countable.mpr (h A)⟩
end LinearMarkovType

end
end Papers.arxiv_2011_14191
