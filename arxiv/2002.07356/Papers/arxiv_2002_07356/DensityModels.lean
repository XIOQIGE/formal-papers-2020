module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bishop, Michal Ferov, "Density of
   Metric Small Cancellation in Finitely Presented Groups", arXiv:2002.07356 (updated 2020-09-08),
   https://arxiv.org/abs/2002.07356, DOI: https://doi.org/10.46298/jgcc.2020.12.2.6200 (J. Groups
   Complex. Cryptol. 12(2), 2020, gcc:6200). Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2002_07356.LowerBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.GroupTheory.FreeGroup.ProperPower.Basic

/-!
# Random Group Density Models and Genericity of Small Cancellation

This module formalizes Subsection 2.2 (including Proposition 2.1) of Alex Bishop and Michal Ferov,
*Density of Metric Small Cancellation in Finitely Presented Groups* (`arXiv:2002.07356`,
DOI `10.46298/jgcc.2020.12.2.6200`), connecting the finite ball small-cancellation bounds from
`Papers.arxiv_2002_07356.LowerBound` to the three standard models of random presentations:

* **Presentation universe and model probability**: `allPresentations` ($\mathcal{W}$),
  `allPresentations_eq_iUnion`, `smallCancPres`, and `presModelProb` ($p_{m,\ell}$).
* **Few-relations model**: `IsGenericFewRelators`, `IsStronglyGenericFewRelators`,
  `one_sub_presModelProb_smallCanc_le`, `smallCancPres_isStronglyGenericFewRelators`, and
  `smallCancPres_isGenericFewRelators`.
* **Gromov density model**: `gromovRelatorCount`, `IsGenericAtDensity`, `IsNegligibleAtDensity`,
  `one_sub_lowerProbBound_gromov_le`, `one_sub_presModelProb_smallCanc_gromov_le`,
  `tendsto_smallCancProb_ball_of_density_lt`, and `smallCancPres_isGenericAtDensity`.
* **Ashcroft–Roney-Dougal density model (Proposition 2.1)**: `IsGenericAshcroftRoneyDougal`,
  `one_sub_smallCancProb_ard_le`, `tendsto_smallCancProb_ashcroftRoneyDougal_of_le`,
  `tendsto_smallCancProb_sphere_ashcroftRoneyDougal`, and
  `smallCancPres_isGenericAshcroftRoneyDougal`.
* **Intended-domain non-vacuity**: `smallCancPres_intended_domain_witness` on `FreeGroup (Fin 2)`.

## Formalization notes

* **Empty relator at $\ell_1 = 0$**: Subsection 2.2 invokes Theorem 1.1 at $\ell_1 = 0$; using the
  repaired `one_sub_lowerProbBound_zero_le` yields the printed $\ell^3$ error estimates verbatim
  for all $\ell \ge 1$.
* **Gromov density relator count and line 213 typo**: $f_{X,d}(\ell) = (2r-1)^{d\ell}$ is rounded
  to `ℕ` via `Nat.floor` in `gromovRelatorCount` (with general bounded sequences handled in
  `tendsto_smallCancProb_ball_of_density_lt` and `tendsto_smallCancProb_ashcroftRoneyDougal_of_le`);
  line 213 prints $f_{X,d}(d\ell)$ as a minor typo for $f_{X,d}(\ell)$.
* **Positivity hypotheses (`0 ≤ d`, `1 ≤ l`)**: `presModelProb` density statements require
  `0 ≤ d` and `1 ≤ l` so `1 ≤ gromovRelatorCount` and `smallCancPres` is non-empty. See `README.md`.
-/

@[expose] public section

open FreeGroup

namespace Papers.arxiv_2002_07356

section Helpers

private lemma toWord_freeGroupCongr {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w : FreeGroup α) :
    (freeGroupCongr e w).toWord = w.toWord.map (Prod.map e id) := by
  have hred : FreeGroup.IsReduced (w.toWord.map (Prod.map e id)) := by
    rw [FreeGroup.IsReduced, List.isChain_map]
    exact isReduced_toWord.imp fun a b hab hfst ↦ hab (e.injective hfst)
  conv_lhs => rw [← mk_toWord (x := w), freeGroupCongr_apply, FreeGroup.map.mk, toWord_mk]
  have hmap : w.toWord.map (fun x : α × Bool ↦ (e x.1, x.2)) = w.toWord.map (Prod.map e id) :=
    rfl
  rw [hmap, hred.reduce_eq]

private lemma isCyclicallyReduced_freeGroupCongr_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (w : FreeGroup α) :
    IsCyclicallyReduced (freeGroupCongr e w).toWord ↔ IsCyclicallyReduced w.toWord := by
  rw [toWord_freeGroupCongr, isCyclicallyReduced_iff, isCyclicallyReduced_iff]
  have hred :
      FreeGroup.IsReduced (w.toWord.map (Prod.map e id)) ↔ FreeGroup.IsReduced w.toWord := by
    simp only [FreeGroup.IsReduced, List.isChain_map]
    constructor <;> intro h <;> refine h.imp fun a b hab hfst ↦ ?_
    · exact hab (congrArg e hfst)
    · exact hab (e.injective hfst)
  refine and_congr hred ?_
  simp only [List.getLast?_map, List.head?_map, Option.mem_map, Prod.exists, Prod.map_apply, id_eq]
  constructor
  · intro h a ha b hb hfst
    exact h (e a.1, a.2) ⟨a.1, a.2, ha, rfl⟩ (e b.1, b.2) ⟨b.1, b.2, hb, rfl⟩ (congrArg e hfst)
  · rintro h _ ⟨a₁, a₂, ha, rfl⟩ _ ⟨b₁, b₂, hb, rfl⟩ hfst
    exact h (a₁, a₂) ha (b₁, b₂) hb (e.injective hfst)

private lemma mem_cycWordBallFinset_freeGroupCongr_iff {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (e : α ≃ β) (l₁ l₂ : ℕ) (w : FreeGroup α) :
    freeGroupCongr e w ∈ cycWordBallFinset β l₁ l₂ ↔ w ∈ cycWordBallFinset α l₁ l₂ := by
  rw [mem_cycWordBallFinset_iff, mem_cycWordBallFinset_iff, isCyclicallyReduced_freeGroupCongr_iff,
    toWord_freeGroupCongr, List.length_map]

private lemma card_presBallSpace_filter_congr {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (e : α ≃ β) {m l : ℕ}
    (P : (Fin m → FreeGroup α) → Prop) (Q : (Fin m → FreeGroup β) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ W : Fin m → FreeGroup α, P W ↔ Q (fun i ↦ freeGroupCongr e (W i))) :
    ((presBallSpace α l m).filter P).card = ((presBallSpace β l m).filter Q).card := by
  refine Finset.card_bij (fun W _ i ↦ freeGroupCongr e (W i)) ?_ ?_ ?_
  · intro W hW
    rw [Finset.mem_filter, mem_presBallSpace_iff] at hW ⊢
    exact ⟨fun i ↦ (mem_cycWordBallFinset_freeGroupCongr_iff e 0 l (W i)).mpr (hW.1 i),
      (hPQ W).mp hW.2⟩
  · intro W₁ _ W₂ _ h
    ext i
    exact (freeGroupCongr e).injective (congrFun h i)
  · intro V hV
    rw [Finset.mem_filter, mem_presBallSpace_iff] at hV
    let W : Fin m → FreeGroup α := fun i ↦ (freeGroupCongr e).symm (V i)
    have hVW : (fun i ↦ freeGroupCongr e (W i)) = V :=
      funext fun i ↦ (freeGroupCongr e).apply_symm_apply (V i)
    refine ⟨W, Finset.mem_filter.mpr ⟨mem_presBallSpace_iff.mpr fun i ↦ ?_, ?_⟩, hVW⟩
    · rw [← mem_cycWordBallFinset_freeGroupCongr_iff e 0 l (W i)]
      simpa only [W, MulEquiv.apply_symm_apply] using hV.1 i
    · exact (hPQ W).mpr (hVW ▸ hV.2)

private lemma sq_mul_rpow_le_of_le {m : ℕ} {C b d x : ℝ} (lam : ℝ) (hb : 0 < b)
    (hm : (m : ℝ) ≤ C * b ^ (d * x)) :
    (m : ℝ) ^ 2 * b ^ (-(lam * x) - 1) ≤ C ^ 2 * b ^ ((2 * d - lam) * x - 1) := by
  have hm_sq : (m : ℝ) ^ 2 ≤ (C * b ^ (d * x)) ^ 2 := by gcongr
  calc
    (m : ℝ) ^ 2 * b ^ (-(lam * x) - 1)
        ≤ (C * b ^ (d * x)) ^ 2 * b ^ (-(lam * x) - 1) := by gcongr
    _ = C ^ 2 * ((b ^ (d * x)) ^ 2 * b ^ (-(lam * x) - 1)) := by ring
    _ = C ^ 2 * (b ^ (2 * d * x) * b ^ (-(lam * x) - 1)) := by
        rw [← Real.rpow_natCast (b ^ (d * x)) 2, ← Real.rpow_mul hb.le]
        congr 3; push_cast; ring
    _ = C ^ 2 * b ^ ((2 * d - lam) * x - 1) := by
        rw [← Real.rpow_add hb]; congr 2; ring

private lemma rpow_neg_mul_natCast_eq_exp {b : ℝ} (hb : 0 < b) (c : ℝ) (l : ℕ) :
    b ^ (-(c * (l : ℝ))) = Real.exp (-(c * Real.log b) * (l : ℝ)) := by
  rw [Real.rpow_def_of_pos hb]
  congr 1
  ring

end Helpers

section PresentationUniverse

/-- The universe $\mathcal{W}$ of all finite group presentations $\langle X \mid W \rangle$
over alphabet `α` with at least one cyclically reduced relator. -/
noncomputable def allPresentations (α : Type*) : Set (Σ m : ℕ, Fin m → FreeGroup α) := by
  classical
  exact {p | 1 ≤ p.1 ∧ ∀ i : Fin p.1, IsCyclicallyReduced (p.2 i).toWord}

/-- Definitional unfolding of `Papers.arxiv_2002_07356.allPresentations`. -/
lemma allPresentations_def (α : Type*) [inst : DecidableEq α] :
    allPresentations α =
      {p : Σ m : ℕ, Fin m → FreeGroup α |
        1 ≤ p.1 ∧ ∀ i : Fin p.1, IsCyclicallyReduced (p.2 i).toWord} := by
  have h : inst = Classical.decEq α := Subsingleton.elim _ _
  subst h
  rfl

/-- Membership characterization for `Papers.arxiv_2002_07356.allPresentations`. -/
@[simp, grind =]
theorem mem_allPresentations_iff {α : Type*} [DecidableEq α]
    {p : Σ m : ℕ, Fin m → FreeGroup α} :
    p ∈ allPresentations α ↔ 1 ≤ p.1 ∧ ∀ i : Fin p.1, IsCyclicallyReduced (p.2 i).toWord := by
  rw [allPresentations_def, Set.mem_ofPred_eq]

/-- Exhaustion $\mathcal{W} = \bigcup_{m=1}^\infty \bigcup_{\ell=1}^\infty \mathcal{W}_{m,\ell}$
of `allPresentations α` by the finite ball presentation spaces `presBallSpace α l m`. -/
theorem allPresentations_eq_iUnion (α : Type*) [DecidableEq α] [Fintype α] :
    allPresentations α = ⋃ (m ≥ 1) (l ≥ 1), {⟨m, W⟩ | W ∈ presBallSpace α l m} := by
  ext ⟨m, W⟩
  simp only [mem_allPresentations_iff, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨hm, hcr⟩
    let l : ℕ := max 1 (Finset.univ.sup fun i : Fin m ↦ (W i).toWord.length)
    refine ⟨m, hm, l, le_max_left _ _, W, mem_presBallSpace_iff.mpr fun i ↦ ?_, rfl⟩
    rw [mem_cycWordBallFinset_iff]
    exact ⟨Nat.zero_le _,
      (Finset.le_sup (f := fun j : Fin m ↦ (W j).toWord.length) (Finset.mem_univ i)).trans
        (le_max_right _ _), hcr i⟩
  · rintro ⟨m', hm', l, _, W', hW', heq⟩
    cases heq
    refine ⟨hm', fun i ↦ ?_⟩
    exact ((mem_cycWordBallFinset_iff α).mp (mem_presBallSpace_iff.mp hW' i)).2.2

/-- The set of finite presentations in `allPresentations α` satisfying metric small cancellation
$C'(\lambda)$. -/
def smallCancPres (α : Type*) [DecidableEq α] (lam : ℝ) :
    Set (Σ m : ℕ, Fin m → FreeGroup α) :=
  {p | 1 ≤ p.1 ∧ IsMetricSmallCancellation lam (List.ofFn p.2)}

/-- Definitional unfolding of `Papers.arxiv_2002_07356.smallCancPres`. -/
lemma smallCancPres_def (α : Type*) [DecidableEq α] (lam : ℝ) :
    smallCancPres α lam =
      {p : Σ m : ℕ, Fin m → FreeGroup α |
        1 ≤ p.1 ∧ IsMetricSmallCancellation lam (List.ofFn p.2)} := rfl

/-- Membership characterization for `Papers.arxiv_2002_07356.smallCancPres`. -/
@[simp, grind =]
theorem mem_smallCancPres_iff {α : Type*} [DecidableEq α] {lam : ℝ}
    {p : Σ m : ℕ, Fin m → FreeGroup α} :
    p ∈ smallCancPres α lam ↔ 1 ≤ p.1 ∧ IsMetricSmallCancellation lam (List.ofFn p.2) :=
  Iff.rfl

/-- `smallCancPres α lam` is monotone in `λ`. -/
theorem smallCancPres_mono {α : Type*} [DecidableEq α] {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    smallCancPres α lam₁ ⊆ smallCancPres α lam₂ := fun _ hp ↦
  ⟨hp.1, hp.2.mono hlam⟩

/-- Every $C'(\lambda)$ presentation lies in `allPresentations α`. -/
theorem smallCancPres_subset_allPresentations (α : Type*) [DecidableEq α] (lam : ℝ) :
    smallCancPres α lam ⊆ allPresentations α := by
  intro p hp
  rw [mem_smallCancPres_iff] at hp
  rw [mem_allPresentations_iff]
  refine ⟨hp.1, fun i ↦ ?_⟩
  have hcr := (isMetricSmallCancellation_iff_lcp.mp hp.2).2.1
  exact hcr (p.2 i) (List.mem_ofFn.mpr ⟨i, rfl⟩)

/-- Uniform probability $p_{m,\ell}(\mathcal{P}) = |\mathcal{P} \cap \mathcal{W}_{m,\ell}| /
|\mathcal{W}_{m,\ell}|$ that a random presentation from `presBallSpace α l m` belongs to `P`. -/
noncomputable def presModelProb (α : Type*) [DecidableEq α] [Fintype α]
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) (m l : ℕ) : ℝ := by
  classical
  exact (((presBallSpace α l m).filter
    fun W ↦ (⟨m, W⟩ : Σ k, Fin k → FreeGroup α) ∈ P).card : ℝ) /
      ((presBallSpace α l m).card : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.presModelProb`. -/
lemma presModelProb_def (α : Type*) [DecidableEq α] [Fintype α]
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) (m l : ℕ)
    [DecidablePred fun W : Fin m → FreeGroup α ↦ (⟨m, W⟩ : Σ k, Fin k → FreeGroup α) ∈ P] :
    presModelProb α P m l =
      (((presBallSpace α l m).filter
        fun W ↦ (⟨m, W⟩ : Σ k, Fin k → FreeGroup α) ∈ P).card : ℝ) /
        ((presBallSpace α l m).card : ℝ) := by
  unfold presModelProb
  congr 3
  exact Finset.filter_congr_decidable _ _ _

/-- `presModelProb α P m l` is always nonnegative. -/
theorem presModelProb_nonneg (α : Type*) [DecidableEq α] [Fintype α]
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) (m l : ℕ) :
    0 ≤ presModelProb α P m l := by
  classical
  rw [presModelProb_def]
  positivity

/-- `presModelProb α P m l` is at most `1`. -/
theorem presModelProb_le_one (α : Type*) [DecidableEq α] [Fintype α]
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) (m l : ℕ) :
    presModelProb α P m l ≤ 1 := by
  classical
  rw [presModelProb_def]
  have hle : (((presBallSpace α l m).filter
      fun W ↦ (⟨m, W⟩ : Σ k, Fin k → FreeGroup α) ∈ P).card : ℝ) ≤
      ((presBallSpace α l m).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  exact div_le_one_of_le₀ hle (Nat.cast_nonneg _)

/-- `presModelProb α P m l` is monotone in the presentation property `P`. -/
theorem presModelProb_mono (α : Type*) [DecidableEq α] [Fintype α]
    {P Q : Set (Σ m : ℕ, Fin m → FreeGroup α)} (hPQ : P ⊆ Q) (m l : ℕ) :
    presModelProb α P m l ≤ presModelProb α Q m l := by
  classical
  rw [presModelProb_def, presModelProb_def]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine Nat.cast_le.mpr (Finset.card_le_card fun W hW ↦ ?_)
  rw [Finset.mem_filter] at hW ⊢
  exact ⟨hW.1, hPQ hW.2⟩

/-- For `1 ≤ m`, `presModelProb α (smallCancPres α lam) m l` agrees with
`smallCancProb α lam 0 l m`. -/
theorem presModelProb_smallCancPres_eq (α : Type*) [DecidableEq α] [Fintype α]
    (lam : ℝ) {m l : ℕ} (hm : 1 ≤ m) :
    presModelProb α (smallCancPres α lam) m l = smallCancProb α lam 0 l m := by
  classical
  rw [presModelProb_def, smallCancProb_def, presBallSpace_def]
  congr 3
  rw [smallCancFinset_def]
  refine Finset.filter_congr fun W _ ↦ ?_
  simp only [mem_smallCancPres_iff, hm, true_and]

/-- Alphabet-equivalence invariance of `presModelProb` when `P` and `Q` correspond under
`freeGroupCongr e`. -/
theorem presModelProb_congr {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (e : α ≃ β)
    {P : Set (Σ m : ℕ, Fin m → FreeGroup α)} {Q : Set (Σ m : ℕ, Fin m → FreeGroup β)}
    {m l : ℕ}
    (hPQ : ∀ W : Fin m → FreeGroup α,
      (⟨m, W⟩ : Σ k, Fin k → FreeGroup α) ∈ P ↔
        (⟨m, fun i ↦ freeGroupCongr e (W i)⟩ : Σ k, Fin k → FreeGroup β) ∈ Q) :
    presModelProb α P m l = presModelProb β Q m l := by
  classical
  rw [presModelProb_def, presModelProb_def]
  have hnum := card_presBallSpace_filter_congr e (m := m) (l := l)
    (fun W ↦ (⟨m, W⟩ : Σ k, Fin k → FreeGroup α) ∈ P)
    (fun V ↦ (⟨m, V⟩ : Σ k, Fin k → FreeGroup β) ∈ Q) hPQ
  have hden : (presBallSpace α l m).card = (presBallSpace β l m).card := by
    simpa only [Finset.filter_true] using
      card_presBallSpace_filter_congr e (m := m) (l := l)
        (fun _ ↦ True) (fun _ ↦ True) (fun _ ↦ Iff.rfl)
  rw [hnum, hden]

/-- Alphabet-cardinality invariance of `presModelProb α (smallCancPres α lam) m l`. -/
theorem presModelProb_smallCancPres_congr_card {α β : Type*} [DecidableEq α] [Fintype α]
    [DecidableEq β] [Fintype β] (hcard : Fintype.card α = Fintype.card β)
    (lam : ℝ) (m l : ℕ) :
    presModelProb α (smallCancPres α lam) m l = presModelProb β (smallCancPres β lam) m l := by
  refine Trunc.induction_on (Fintype.truncEquivOfCardEq hcard) fun e ↦ ?_
  refine presModelProb_congr e fun W ↦ ?_
  simp only [mem_smallCancPres_iff]
  have hmap : List.ofFn (fun i ↦ freeGroupCongr e (W i)) =
      (List.ofFn W).map (freeGroupCongr e) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, isMetricSmallCancellation_map_freeGroupCongr_iff]

end PresentationUniverse

section FewRelatorsModel

/-- A presentation property `P` is generic in the few-relators model if for every fixed relator
count `m ≥ 1`, `presModelProb α P m l → 1` as `l → ∞`. -/
def IsGenericFewRelators (α : Type*) [DecidableEq α] [Fintype α]
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Filter.Tendsto (fun l ↦ presModelProb α P m l) Filter.atTop (nhds 1)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.IsGenericFewRelators`. -/
lemma isGenericFewRelators_def (α : Type*) [DecidableEq α] [Fintype α]
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) :
    IsGenericFewRelators α P =
      (∀ m : ℕ, 1 ≤ m → Filter.Tendsto (fun l ↦ presModelProb α P m l) Filter.atTop (nhds 1)) :=
  rfl

/-- A presentation property `P` is strongly generic in the few-relators model if for every
fixed `m ≥ 1`, `|1 - presModelProb α P m l|` decays exponentially fast as `l → ∞`. -/
def IsStronglyGenericFewRelators (α : Type*) [DecidableEq α] [Fintype α]
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ C > 0, ∃ c > 0,
    ∀ᶠ l in Filter.atTop, |1 - presModelProb α P m l| ≤ C * Real.exp (-c * (l : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2002_07356.IsStronglyGenericFewRelators`. -/
lemma isStronglyGenericFewRelators_def (α : Type*) [DecidableEq α] [Fintype α]
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) :
    IsStronglyGenericFewRelators α P =
      (∀ m : ℕ, 1 ≤ m → ∃ C > 0, ∃ c > 0,
        ∀ᶠ l in Filter.atTop, |1 - presModelProb α P m l| ≤ C * Real.exp (-c * (l : ℝ))) :=
  rfl

/-- Strong genericity implies genericity in the few-relators model. -/
theorem IsStronglyGenericFewRelators.isGenericFewRelators {α : Type*} [DecidableEq α] [Fintype α]
    {P : Set (Σ m : ℕ, Fin m → FreeGroup α)} (h : IsStronglyGenericFewRelators α P) :
    IsGenericFewRelators α P := by
  rw [isGenericFewRelators_def]
  intro m hm
  obtain ⟨C, _, c, hc, hev⟩ := h m hm
  have hlim_exp : Filter.Tendsto (fun l : ℕ ↦ C * Real.exp (-c * (l : ℝ)))
      Filter.atTop (nhds 0) := by
    have hbot : Filter.Tendsto (fun l : ℕ ↦ -c * (l : ℝ)) Filter.atTop Filter.atBot :=
      tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc)
    simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hbot).const_mul C
  have hlim_abs : Filter.Tendsto (fun l : ℕ ↦ |1 - presModelProb α P m l|)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Filter.Eventually.of_forall fun l ↦ abs_nonneg _) hev
  have hlim_diff : Filter.Tendsto (fun l : ℕ ↦ 1 - presModelProb α P m l)
      Filter.atTop (nhds 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr hlim_abs
  rw [show (fun l ↦ presModelProb α P m l) = fun l ↦ 1 - (1 - presModelProb α P m l) from
    funext fun l ↦ by ring]
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim_diff

/-- Quantitative lower-bound error (`subsec:random-groups`, lines 200–204) on
`1 - presModelProb α (smallCancPres α lam) m l` for `2 ≤ Fintype.card α`, `0 < lam ≤ 1 / 6`,
`1 ≤ m`, and `1 ≤ l`. -/
theorem one_sub_presModelProb_smallCanc_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {m l : ℕ} (hm : 1 ≤ m) (hl : 1 ≤ l) :
    1 - presModelProb α (smallCancPres α lam) m l ≤
      8 * (m : ℝ) ^ 2 * (Fintype.card α : ℝ) * (l : ℝ) ^ 3 *
        (2 * (Fintype.card α : ℝ) - 1) ^ (-(lam * (l : ℝ)) - 1) := by
  rw [presModelProb_smallCancPres_eq α lam hm]
  exact one_sub_smallCancProb_zero_le α hr hlam0 hlam1 hl m

/-- Metric small cancellation $C'(\lambda)$ is strongly generic in the few-relators model
for `2 ≤ Fintype.card α` and `0 < lam ≤ 1 / 6`. -/
theorem smallCancPres_isStronglyGenericFewRelators (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6) :
    IsStronglyGenericFewRelators α (smallCancPres α lam) := by
  rw [isStronglyGenericFewRelators_def]
  intro m hm
  set r : ℕ := Fintype.card α
  set b : ℝ := 2 * (r : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  set c : ℝ := lam * Real.log b / 2
  have hc : 0 < c := by positivity [Real.log_pos hb1]
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set C : ℝ := 8 * (m : ℝ) ^ 2 * (r : ℝ) * b⁻¹
  have hC : 0 < C := by positivity
  refine ⟨C, hC, c, hc, ?_⟩
  have hlim_poly : Filter.Tendsto
      (fun l : ℕ ↦ (l : ℝ) ^ (3 : ℝ) * Real.exp (-c * (l : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 c hc).comp tendsto_natCast_atTop_atTop
  have hev_one : ∀ᶠ l : ℕ in Filter.atTop,
      (l : ℝ) ^ (3 : ℝ) * Real.exp (-c * (l : ℝ)) ≤ 1 :=
    hlim_poly.eventually (eventually_le_nhds zero_lt_one)
  filter_upwards [Filter.eventually_ge_atTop 1, hev_one] with l hl1 hpoly
  have herr := one_sub_presModelProb_smallCanc_le α hr hlam0 hlam1 hm hl1
  have hprob_nn : 0 ≤ 1 - presModelProb α (smallCancPres α lam) m l :=
    sub_nonneg.mpr (presModelProb_le_one α (smallCancPres α lam) m l)
  have hpow_eq : b ^ (-(lam * (l : ℝ)) - 1) =
      b⁻¹ * (Real.exp (-c * (l : ℝ)) * Real.exp (-c * (l : ℝ))) := by
    rw [sub_eq_add_neg, Real.rpow_add hb0, Real.rpow_neg_one, Real.rpow_def_of_pos hb0,
      ← Real.exp_add]
    rw [mul_comm b⁻¹ _]
    congr 2
    dsimp only [c]
    ring
  have hcube : (l : ℝ) ^ (3 : ℝ) = (l : ℝ) ^ 3 := Real.rpow_natCast (l : ℝ) 3
  rw [abs_of_nonneg hprob_nn]
  calc
    1 - presModelProb α (smallCancPres α lam) m l
        ≤ 8 * (m : ℝ) ^ 2 * (r : ℝ) * (l : ℝ) ^ 3 * b ^ (-(lam * (l : ℝ)) - 1) := herr
    _ = C * ((l : ℝ) ^ (3 : ℝ) * Real.exp (-c * (l : ℝ))) * Real.exp (-c * (l : ℝ)) := by
        rw [hpow_eq, hcube]; dsimp only [C]; ring
    _ ≤ C * 1 * Real.exp (-c * (l : ℝ)) := by gcongr
    _ = C * Real.exp (-c * (l : ℝ)) := by ring

/-- Metric small cancellation $C'(\lambda)$ is generic in the few-relators model
for `2 ≤ Fintype.card α` and `0 < lam ≤ 1 / 6`. -/
theorem smallCancPres_isGenericFewRelators (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6) :
    IsGenericFewRelators α (smallCancPres α lam) :=
  (smallCancPres_isStronglyGenericFewRelators α hr hlam0 hlam1).isGenericFewRelators

end FewRelatorsModel

section GromovDensityModel

/-- Integer-rounded Gromov density relator count
$f_{X,d}(\ell) = \lfloor (2r - 1)^{d\ell} \rfloor$. -/
noncomputable def gromovRelatorCount (r : ℕ) (d : ℝ) (l : ℕ) : ℕ :=
  Nat.floor ((2 * (r : ℝ) - 1) ^ (d * (l : ℝ)))

/-- Definitional unfolding of `Papers.arxiv_2002_07356.gromovRelatorCount`. -/
lemma gromovRelatorCount_def (r : ℕ) (d : ℝ) (l : ℕ) :
    gromovRelatorCount r d l = Nat.floor ((2 * (r : ℝ) - 1) ^ (d * (l : ℝ))) := rfl

/-- Upper bound `(gromovRelatorCount r d l : ℝ) ≤ (2 * r - 1) ^ (d * l)` for `1 ≤ r`. -/
theorem gromovRelatorCount_cast_le {r : ℕ} (hr : 1 ≤ r) (d : ℝ) (l : ℕ) :
    (gromovRelatorCount r d l : ℝ) ≤ (2 * (r : ℝ) - 1) ^ (d * (l : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb0 : 0 ≤ 2 * (r : ℝ) - 1 := by linarith
  rw [gromovRelatorCount_def]
  exact Nat.floor_le (Real.rpow_nonneg hb0 _)

/-- Positivity `1 ≤ gromovRelatorCount r d l` for `1 ≤ r` and `0 ≤ d`. -/
theorem one_le_gromovRelatorCount {r : ℕ} (hr : 1 ≤ r) {d : ℝ} (hd : 0 ≤ d) (l : ℕ) :
    1 ≤ gromovRelatorCount r d l := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb1 : 1 ≤ 2 * (r : ℝ) - 1 := by linarith
  have hpow : 1 ≤ (2 * (r : ℝ) - 1) ^ (d * (l : ℝ)) :=
    Real.one_le_rpow hb1 (mul_nonneg hd (Nat.cast_nonneg l))
  rw [gromovRelatorCount_def]
  exact Nat.le_floor (by simpa only [Nat.cast_one] using hpow)

/-- A presentation property `P` is generic at Gromov density `d` if
`presModelProb α P (gromovRelatorCount (Fintype.card α) d l) l → 1` as `l → ∞`. -/
def IsGenericAtDensity (α : Type*) [DecidableEq α] [Fintype α] (d : ℝ)
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) : Prop :=
  Filter.Tendsto (fun l ↦ presModelProb α P (gromovRelatorCount (Fintype.card α) d l) l)
    Filter.atTop (nhds 1)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.IsGenericAtDensity`. -/
lemma isGenericAtDensity_def (α : Type*) [DecidableEq α] [Fintype α] (d : ℝ)
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) :
    IsGenericAtDensity α d P =
      Filter.Tendsto (fun l ↦ presModelProb α P (gromovRelatorCount (Fintype.card α) d l) l)
        Filter.atTop (nhds 1) := rfl

/-- A presentation property `P` is negligible at Gromov density `d` if
`presModelProb α P (gromovRelatorCount (Fintype.card α) d l) l → 0` as `l → ∞`. -/
def IsNegligibleAtDensity (α : Type*) [DecidableEq α] [Fintype α] (d : ℝ)
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) : Prop :=
  Filter.Tendsto (fun l ↦ presModelProb α P (gromovRelatorCount (Fintype.card α) d l) l)
    Filter.atTop (nhds 0)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.IsNegligibleAtDensity`. -/
lemma isNegligibleAtDensity_def (α : Type*) [DecidableEq α] [Fintype α] (d : ℝ)
    (P : Set (Σ m : ℕ, Fin m → FreeGroup α)) :
    IsNegligibleAtDensity α d P =
      Filter.Tendsto (fun l ↦ presModelProb α P (gromovRelatorCount (Fintype.card α) d l) l)
        Filter.atTop (nhds 0) := rfl

/-- Genericity and negligibility at the same density `d` are mutually exclusive. -/
theorem IsGenericAtDensity.not_isNegligibleAtDensity {α : Type*} [DecidableEq α] [Fintype α]
    {d : ℝ} {P : Set (Σ m : ℕ, Fin m → FreeGroup α)} (h : IsGenericAtDensity α d P) :
    ¬ IsNegligibleAtDensity α d P := by
  intro hneg
  exact one_ne_zero (tendsto_nhds_unique h hneg)

/-- Quantitative Gromov-density lower-bound error (`subsec:random-groups`, lines 208–212):
for `2 ≤ r`, `0 < lam ≤ 1 / 6`, `d : ℝ`, and `1 ≤ l`,
`1 - lowerProbBound r lam 0 l (gromovRelatorCount r d l) ≤
8 * r * l^3 * (2 * r - 1)^((2 * d - lam) * l - 1)`. -/
theorem one_sub_lowerProbBound_gromov_le {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (d : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    1 - lowerProbBound r lam 0 l (gromovRelatorCount r d l) ≤
      8 * (r : ℝ) * (l : ℝ) ^ 3 * (2 * (r : ℝ) - 1) ^ ((2 * d - lam) * (l : ℝ) - 1) := by
  set b : ℝ := 2 * (r : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb0 : 0 < b := by linarith
  have hbase := one_sub_lowerProbBound_zero_le hr hlam0 hlam1 hl (gromovRelatorCount r d l)
  have hcast : (gromovRelatorCount r d l : ℝ) ≤ 1 * b ^ (d * (l : ℝ)) := by
    simpa only [one_mul] using gromovRelatorCount_cast_le (by omega : 1 ≤ r) d l
  have hsq := sq_mul_rpow_le_of_le lam hb0 hcast
  have hmul : 8 * (gromovRelatorCount r d l : ℝ) ^ 2 * (r : ℝ) * (l : ℝ) ^ 3 *
      b ^ (-(lam * (l : ℝ)) - 1) ≤
      8 * (r : ℝ) * (l : ℝ) ^ 3 * b ^ ((2 * d - lam) * (l : ℝ) - 1) := by
    calc
      8 * (gromovRelatorCount r d l : ℝ) ^ 2 * (r : ℝ) * (l : ℝ) ^ 3 * b ^ (-(lam * (l : ℝ)) - 1)
          = 8 * (r : ℝ) * (l : ℝ) ^ 3 *
              ((gromovRelatorCount r d l : ℝ) ^ 2 * b ^ (-(lam * (l : ℝ)) - 1)) := by ring
      _ ≤ 8 * (r : ℝ) * (l : ℝ) ^ 3 * (1 ^ 2 * b ^ ((2 * d - lam) * (l : ℝ) - 1)) := by gcongr
      _ = 8 * (r : ℝ) * (l : ℝ) ^ 3 * b ^ ((2 * d - lam) * (l : ℝ) - 1) := by ring
  exact hbase.trans hmul

/-- Quantitative Gromov-density error bound on `1 - presModelProb α (smallCancPres α lam)
(gromovRelatorCount (Fintype.card α) d l) l` for `2 ≤ Fintype.card α`, `0 < lam ≤ 1 / 6`,
`0 ≤ d`, and `1 ≤ l`. -/
theorem one_sub_presModelProb_smallCanc_gromov_le (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    {d : ℝ} (hd : 0 ≤ d) {l : ℕ} (hl : 1 ≤ l) :
    1 - presModelProb α (smallCancPres α lam) (gromovRelatorCount (Fintype.card α) d l) l ≤
      8 * (Fintype.card α : ℝ) * (l : ℝ) ^ 3 *
        (2 * (Fintype.card α : ℝ) - 1) ^ ((2 * d - lam) * (l : ℝ) - 1) := by
  have hm : 1 ≤ gromovRelatorCount (Fintype.card α) d l :=
    one_le_gromovRelatorCount (by omega) hd l
  rw [presModelProb_smallCancPres_eq α lam hm]
  have hle := lowerProbBound_le_smallCancProb α hr hlam0 hlam1 (Nat.zero_le l)
    (gromovRelatorCount (Fintype.card α) d l)
  have hbd := one_sub_lowerProbBound_gromov_le hr hlam0 hlam1 d hl
  linarith

/-- Generalized Gromov-density convergence on `presBallSpace`: for any relator-count sequence
`m : ℕ → ℕ` eventually bounded by `C * (2 * |α| - 1) ^ (d * l)` with `d < lam / 2`,
`smallCancProb α lam 0 l (m l) → 1` as `l → ∞`. -/
theorem tendsto_smallCancProb_ball_of_density_lt (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam d C : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    (hd : d < lam / 2) {m : ℕ → ℕ}
    (hm : ∀ᶠ l in Filter.atTop,
      (m l : ℝ) ≤ C * (2 * (Fintype.card α : ℝ) - 1) ^ (d * (l : ℝ))) :
    Filter.Tendsto (fun l ↦ smallCancProb α lam 0 l (m l)) Filter.atTop (nhds 1) := by
  set r : ℕ := Fintype.card α
  set b : ℝ := 2 * (r : ℝ) - 1
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  set gap : ℝ := lam - 2 * d
  have hgap : 0 < gap := by dsimp only [gap]; linarith
  have hc : 0 < gap * Real.log b := mul_pos hgap (Real.log_pos hb1)
  have hlim_exp : Filter.Tendsto
      (fun l : ℕ ↦ (8 * C₀ ^ 2 * (r : ℝ) * b⁻¹) *
        ((l : ℝ) ^ (3 : ℝ) * Real.exp (-(gap * Real.log b) * (l : ℝ))))
      Filter.atTop (nhds 0) := by
    have hcore := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (gap * Real.log b) hc).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, mul_zero] using
      hcore.const_mul (8 * C₀ ^ 2 * (r : ℝ) * b⁻¹)
  have hlim_err : Filter.Tendsto (fun l : ℕ ↦ 1 - smallCancProb α lam 0 l (m l))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
      (Filter.Eventually.of_forall fun l ↦ sub_nonneg.mpr (smallCancProb_le_one α lam 0 l (m l))) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hm] with l hl1 hml
    have hml₀ : (m l : ℝ) ≤ C₀ * b ^ (d * (l : ℝ)) :=
      hml.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hb0.le _))
    have hsq := sq_mul_rpow_le_of_le lam hb0 hml₀
    have herr := one_sub_smallCancProb_zero_le α hr hlam0 hlam1 hl1 (m l)
    have hpow_eq : b ^ ((2 * d - lam) * (l : ℝ) - 1) =
        b⁻¹ * Real.exp (-(gap * Real.log b) * (l : ℝ)) := by
      rw [sub_eq_add_neg, Real.rpow_add hb0, Real.rpow_neg_one, mul_comm _ b⁻¹]
      congr 1
      rw [show (2 * d - lam) * (l : ℝ) = -(gap * (l : ℝ)) by dsimp only [gap]; ring]
      exact rpow_neg_mul_natCast_eq_exp hb0 gap l
    have hcube : (l : ℝ) ^ (3 : ℝ) = (l : ℝ) ^ 3 := Real.rpow_natCast (l : ℝ) 3
    calc
      1 - smallCancProb α lam 0 l (m l)
          ≤ 8 * (m l : ℝ) ^ 2 * (r : ℝ) * (l : ℝ) ^ 3 * b ^ (-(lam * (l : ℝ)) - 1) := herr
      _ = 8 * (r : ℝ) * (l : ℝ) ^ 3 * ((m l : ℝ) ^ 2 * b ^ (-(lam * (l : ℝ)) - 1)) := by ring
      _ ≤ 8 * (r : ℝ) * (l : ℝ) ^ 3 * (C₀ ^ 2 * b ^ ((2 * d - lam) * (l : ℝ) - 1)) := by gcongr
      _ = (8 * C₀ ^ 2 * (r : ℝ) * b⁻¹) *
            ((l : ℝ) ^ (3 : ℝ) * Real.exp (-(gap * Real.log b) * (l : ℝ))) := by
          rw [hpow_eq, hcube]; ring
  rw [show (fun l ↦ smallCancProb α lam 0 l (m l)) =
      fun l ↦ 1 - (1 - smallCancProb α lam 0 l (m l)) from funext fun l ↦ by ring]
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim_err

/-- Metric small cancellation $C'(\lambda)$ is generic at Gromov density `d` whenever
`2 ≤ Fintype.card α`, `0 < lam ≤ 1 / 6`, `0 ≤ d`, and `d < lam / 2`. -/
theorem smallCancPres_isGenericAtDensity (α : Type*) [DecidableEq α] [Fintype α]
    (hr : 2 ≤ Fintype.card α) {lam d : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 6)
    (hd0 : 0 ≤ d) (hd : d < lam / 2) :
    IsGenericAtDensity α d (smallCancPres α lam) := by
  rw [isGenericAtDensity_def]
  have heq : (fun l ↦ presModelProb α (smallCancPres α lam)
      (gromovRelatorCount (Fintype.card α) d l) l) =
      fun l ↦ smallCancProb α lam 0 l (gromovRelatorCount (Fintype.card α) d l) :=
    funext fun l ↦ presModelProb_smallCancPres_eq α lam (one_le_gromovRelatorCount (by omega) hd0 l)
  rw [heq]
  exact tendsto_smallCancProb_ball_of_density_lt α hr hlam0 hlam1 hd (C := 1)
    (Filter.Eventually.of_forall fun l ↦ by
      simpa only [one_mul] using gromovRelatorCount_cast_le (by omega) d l)

end GromovDensityModel

section AshcroftRoneyDougalModel

/-- A sequence of presentation properties `P r` (indexed by generator rank `r`) is generic at
density `d` and length `l` in the Ashcroft–Roney-Dougal model if
`presModelProb (Fin r) (P r) (gromovRelatorCount r d l) l → 1` as `r → ∞`. -/
def IsGenericAshcroftRoneyDougal (l : ℕ) (d : ℝ)
    (P : ∀ r : ℕ, Set (Σ m : ℕ, Fin m → FreeGroup (Fin r))) : Prop :=
  Filter.Tendsto (fun r : ℕ ↦ presModelProb (Fin r) (P r) (gromovRelatorCount r d l) l)
    Filter.atTop (nhds 1)

/-- Definitional unfolding of `Papers.arxiv_2002_07356.IsGenericAshcroftRoneyDougal`. -/
lemma isGenericAshcroftRoneyDougal_def (l : ℕ) (d : ℝ)
    (P : ∀ r : ℕ, Set (Σ m : ℕ, Fin m → FreeGroup (Fin r))) :
    IsGenericAshcroftRoneyDougal l d P =
      Filter.Tendsto (fun r : ℕ ↦ presModelProb (Fin r) (P r) (gromovRelatorCount r d l) l)
        Filter.atTop (nhds 1) := rfl

/-- Quantitative Ashcroft–Roney-Dougal error bound: for `2 ≤ r`, `0 < lam ≤ 1 / 6`, `d : ℝ`,
and `1 ≤ l`, `1 - smallCancProb (Fin r) lam 0 l (gromovRelatorCount r d l) ≤
8 * l^3 * (2 * r - 1)^((2 * d - lam) * l)`. -/
theorem one_sub_smallCancProb_ard_le {r : ℕ} (hr : 2 ≤ r) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (d : ℝ) {l : ℕ} (hl : 1 ≤ l) :
    1 - smallCancProb (Fin r) lam 0 l (gromovRelatorCount r d l) ≤
      8 * (l : ℝ) ^ 3 * (2 * (r : ℝ) - 1) ^ ((2 * d - lam) * (l : ℝ)) := by
  set b : ℝ := 2 * (r : ℝ) - 1
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hb0 : 0 < b := by linarith
  have hle_prob := lowerProbBound_le_smallCancProb (Fin r) (by simpa only [Fintype.card_fin])
    hlam0 hlam1 (Nat.zero_le l) (gromovRelatorCount r d l)
  rw [Fintype.card_fin] at hle_prob
  have hbd := one_sub_lowerProbBound_gromov_le hr hlam0 hlam1 d hl
  have hrb : (r : ℝ) * b⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact div_le_one_of_le₀ (by dsimp only [b]; linarith) hb0.le
  have hpow_eq : b ^ ((2 * d - lam) * (l : ℝ) - 1) =
      b⁻¹ * b ^ ((2 * d - lam) * (l : ℝ)) := by
    rw [sub_eq_add_neg, Real.rpow_add hb0, Real.rpow_neg_one, mul_comm]
  calc
    1 - smallCancProb (Fin r) lam 0 l (gromovRelatorCount r d l)
        ≤ 1 - lowerProbBound r lam 0 l (gromovRelatorCount r d l) := by linarith
    _ ≤ 8 * (r : ℝ) * (l : ℝ) ^ 3 * b ^ ((2 * d - lam) * (l : ℝ) - 1) := hbd
    _ = 8 * (l : ℝ) ^ 3 * ((r : ℝ) * b⁻¹) * b ^ ((2 * d - lam) * (l : ℝ)) := by
        rw [hpow_eq]; ring
    _ ≤ 8 * (l : ℝ) ^ 3 * 1 * b ^ ((2 * d - lam) * (l : ℝ)) := by gcongr
    _ = 8 * (l : ℝ) ^ 3 * b ^ ((2 * d - lam) * (l : ℝ)) := by ring

/-- Generalized Ashcroft–Roney-Dougal convergence for any length range `l₁ ≤ l₂` (`1 ≤ l₂`) and
any relator-count sequence `m : ℕ → ℕ` eventually bounded by `C * (2 * r - 1) ^ (d * l₂)` with
`d < lam / 2`. -/
theorem tendsto_smallCancProb_ashcroftRoneyDougal_of_le {lam d C : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (hd : d < lam / 2) {l₁ l₂ : ℕ} (hl : l₁ ≤ l₂) (hl₂ : 1 ≤ l₂)
    {m : ℕ → ℕ}
    (hm : ∀ᶠ r in Filter.atTop, (m r : ℝ) ≤ C * (2 * (r : ℝ) - 1) ^ (d * (l₂ : ℝ))) :
    Filter.Tendsto (fun r ↦ smallCancProb (Fin r) lam l₁ l₂ (m r)) Filter.atTop (nhds 1) := by
  set C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  set y : ℝ := (lam - 2 * d) * (l₂ : ℝ)
  have hl₂_pos : (0 : ℝ) < (l₂ : ℝ) := Nat.cast_pos.mpr hl₂
  have hy : 0 < y := mul_pos (by linarith) hl₂_pos
  have hb_top : Filter.Tendsto (fun r : ℕ ↦ 2 * (r : ℝ) - 1) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_add_const_right Filter.atTop (-1) ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have hlim_pow : Filter.Tendsto
      (fun r : ℕ ↦ (8 * C₀ ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1)) *
        (2 * (r : ℝ) - 1) ^ (-y)) Filter.atTop (nhds 0) := by
    have hcore := (tendsto_rpow_neg_atTop hy).comp hb_top
    simpa only [Function.comp_def, mul_zero] using
      hcore.const_mul (8 * C₀ ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1))
  have hlim_err : Filter.Tendsto (fun r : ℕ ↦ 1 - smallCancProb (Fin r) lam l₁ l₂ (m r))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_pow
      (Filter.Eventually.of_forall fun r ↦ sub_nonneg.mpr (smallCancProb_le_one _ lam l₁ l₂ (m r)))
      ?_
    filter_upwards [Filter.eventually_ge_atTop 2, hm] with r hr hmr
    set b : ℝ := 2 * (r : ℝ) - 1
    have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hb0 : 0 < b := by linarith
    have hmr₀ : (m r : ℝ) ≤ C₀ * b ^ (d * (l₂ : ℝ)) :=
      hmr.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg hb0.le _))
    have hsq := sq_mul_rpow_le_of_le lam hb0 hmr₀
    have herr := one_sub_smallCancProb_le (Fin r) (by simpa only [Fintype.card_fin])
      hlam0 hlam1 hl hl₂ (m r)
    rw [Fintype.card_fin] at herr
    have hdiff : 0 ≤ (l₂ : ℝ) - (l₁ : ℝ) + 1 := by
      have hle : (l₁ : ℝ) ≤ (l₂ : ℝ) := by exact_mod_cast hl
      linarith
    have hrb : (r : ℝ) * b⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact div_le_one_of_le₀ (by dsimp only [b]; linarith) hb0.le
    have hpow_eq : b ^ ((2 * d - lam) * (l₂ : ℝ) - 1) = b⁻¹ * b ^ (-y) := by
      rw [sub_eq_add_neg, Real.rpow_add hb0, Real.rpow_neg_one, mul_comm _ b⁻¹]
      congr 2; dsimp only [y]; ring
    calc
      1 - smallCancProb (Fin r) lam l₁ l₂ (m r)
          ≤ 8 * (m r : ℝ) ^ 2 * (r : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
              b ^ (-(lam * (l₂ : ℝ)) - 1) := herr
      _ = 8 * (r : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
            ((m r : ℝ) ^ 2 * b ^ (-(lam * (l₂ : ℝ)) - 1)) := by ring
      _ ≤ 8 * (r : ℝ) * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1) *
            (C₀ ^ 2 * b ^ ((2 * d - lam) * (l₂ : ℝ) - 1)) := by gcongr
      _ = (8 * C₀ ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1)) *
            ((r : ℝ) * b⁻¹) * b ^ (-y) := by rw [hpow_eq]; ring
      _ ≤ (8 * C₀ ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1)) * 1 * b ^ (-y) := by gcongr
      _ = (8 * C₀ ^ 2 * (l₂ : ℝ) ^ 2 * ((l₂ : ℝ) - (l₁ : ℝ) + 1)) * b ^ (-y) := by ring
  rw [show (fun r ↦ smallCancProb (Fin r) lam l₁ l₂ (m r)) =
      fun r ↦ 1 - (1 - smallCancProb (Fin r) lam l₁ l₂ (m r)) from funext fun r ↦ by ring]
  simpa only [sub_zero] using tendsto_const_nhds.sub hlim_err

/-- Fixed-length (`presSphereSpace`) Ashcroft–Roney-Dougal genericity: for `0 < lam ≤ 1 / 6`,
`d < lam / 2`, and `1 ≤ l`, `smallCancProb (Fin r) lam l l (gromovRelatorCount r d l) → 1`
as `r → ∞`. -/
theorem tendsto_smallCancProb_sphere_ashcroftRoneyDougal {lam d : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (hd : d < lam / 2) {l : ℕ} (hl : 1 ≤ l) :
    Filter.Tendsto (fun r : ℕ ↦ smallCancProb (Fin r) lam l l (gromovRelatorCount r d l))
      Filter.atTop (nhds 1) := by
  refine tendsto_smallCancProb_ashcroftRoneyDougal_of_le hlam0 hlam1 hd le_rfl hl (C := 1) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  simpa only [one_mul] using gromovRelatorCount_cast_le hr d l

/-- Metric small cancellation $C'(\lambda)$ is generic in the Ashcroft–Roney-Dougal model
(`subsec:random-groups`, Proposition lines 217–219) whenever `0 < lam ≤ 1 / 6`, `0 ≤ d < lam / 2`,
and `1 ≤ l`. -/
theorem smallCancPres_isGenericAshcroftRoneyDougal {lam d : ℝ} (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 1 / 6) (hd0 : 0 ≤ d) (hd : d < lam / 2) {l : ℕ} (hl : 1 ≤ l) :
    IsGenericAshcroftRoneyDougal l d (fun r ↦ smallCancPres (Fin r) lam) := by
  rw [isGenericAshcroftRoneyDougal_def]
  have hlim : Filter.Tendsto
      (fun r : ℕ ↦ smallCancProb (Fin r) lam 0 l (gromovRelatorCount r d l))
      Filter.atTop (nhds 1) := by
    refine tendsto_smallCancProb_ashcroftRoneyDougal_of_le hlam0 hlam1 hd (Nat.zero_le l) hl
      (C := 1) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with r hr
    simpa only [one_mul] using gromovRelatorCount_cast_le hr d l
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with r hr
  exact (presModelProb_smallCancPres_eq (Fin r) lam (one_le_gromovRelatorCount hr hd0 l)).symm

end AshcroftRoneyDougalModel

section IntendedDomainWitness

private lemma isCyclicallyReduced_two_letters_fin2 (a b : Fin 2) (sa sb : Bool) (hab : a ≠ b) :
    IsCyclicallyReduced (mk [(a, sa)] * mk [(b, sb)]).toWord := by
  have hred : FreeGroup.IsReduced [(a, sa), (b, sb)] := by
    simp only [FreeGroup.IsReduced, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact fun h ↦ False.elim (hab h)
  have hword : (mk [(a, sa)] * mk [(b, sb)]).toWord = [(a, sa), (b, sb)] := by
    rw [mul_mk, List.singleton_append, toWord_mk, hred.reduce_eq]
  rw [hword, isCyclicallyReduced_iff]
  refine ⟨hred, fun x hx y hy hfst ↦ ?_⟩
  simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
    Option.mem_some_iff] at hx hy
  subst hx hy
  exact False.elim (hab hfst.symm)

private lemma isMetricSmallCancellation_one_sixth_fin2 :
    IsMetricSmallCancellation (1 / 6 : ℝ) [of (0 : Fin 2) * of (1 : Fin 2)] := by
  have hcr : IsCyclicallyReduced (of (0 : Fin 2) * of (1 : Fin 2)).toWord := by
    simpa [of] using isCyclicallyReduced_two_letters_fin2 0 1 true true (by decide)
  have hw0 : (of (0 : Fin 2) * of (1 : Fin 2)).toWord =
      [((0 : Fin 2), true), ((1 : Fin 2), true)] := by decide
  have hw_len : (of (0 : Fin 2) * of (1 : Fin 2)).toWord.length = 2 := by rw [hw0]; rfl
  rw [isMetricSmallCancellation_iff_lcp]
  refine ⟨isMinimalRelatorList_singleton_iff.mpr (by decide), ?_, ?_, ?_⟩
  · intro w hw; rwa [List.mem_singleton.mp hw]
  · intro w hw hpow
    rw [List.mem_singleton.mp hw] at hpow
    let f : FreeGroup (Fin 2) →* Multiplicative ℤ :=
      FreeGroup.lift fun i ↦ if i = 0 then Multiplicative.ofAdd 1 else 1
    have hmap : f (of 0 * of 1) = Multiplicative.ofAdd 1 := by simp [f]
    exact False.elim (Group.not_isProperPower_ofAdd_one (hmap ▸ Group.IsProperPower.map f hpow))
  · intro u hu w hw huw
    simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left] at hu hw
    have hlcp0 : lcp u w = 0 := by
      by_contra hne0
      have htake : u.toWord.take 1 = w.toWord.take 1 :=
        (le_lcp_iff.mp (Nat.pos_of_ne_zero hne0)).2.2
      have hhead : ∀ z, z ∈ cyclicSymmFinset [of (0 : Fin 2) * of (1 : Fin 2)] →
          (z = of 0 * of 1 ∧ z.toWord.take 1 = [((0 : Fin 2), true)]) ∨
          (z = of 1 * of 0 ∧ z.toWord.take 1 = [((1 : Fin 2), true)]) ∨
          (z = (of 0 * of 1)⁻¹ ∧ z.toWord.take 1 = [((1 : Fin 2), false)]) ∨
          (z = (of 1 * of 0)⁻¹ ∧ z.toWord.take 1 = [((0 : Fin 2), false)]) := by
        intro z hz
        simp only [mem_cyclicSymmFinset_iff, List.mem_singleton, exists_eq_left] at hz
        rcases hz with ⟨d, hd, rfl | rfl⟩
        · have hd2 : d = 0 ∨ d = 1 := by omega
          rcases hd2 with rfl | rfl
          · left; exact ⟨by simp, by rw [cyclicRotate_zero, hw0]; rfl⟩
          · right; left; exact ⟨by decide, by rw [hcr.toWord_cyclicRotate, hw0]; rfl⟩
        · have hd2 : d = 0 ∨ d = 1 := by omega
          rcases hd2 with rfl | rfl
          · right; right; left; exact ⟨by simp, by rw [toWord_inv, cyclicRotate_zero, hw0]; rfl⟩
          · right; right; right
            exact ⟨by decide, by rw [toWord_inv, hcr.toWord_cyclicRotate, hw0]; rfl⟩
      have hu_mem : u ∈ cyclicSymmFinset [of (0 : Fin 2) * of (1 : Fin 2)] := by
        simpa [mem_cyclicSymmFinset_iff] using hu
      have hw_mem : w ∈ cyclicSymmFinset [of (0 : Fin 2) * of (1 : Fin 2)] := by
        simpa [mem_cyclicSymmFinset_iff] using hw
      rcases hhead u hu_mem with ⟨rfl, hu1⟩ | ⟨rfl, hu1⟩ | ⟨rfl, hu1⟩ | ⟨rfl, hu1⟩ <;>
        rcases hhead w hw_mem with ⟨rfl, hw1⟩ | ⟨rfl, hw1⟩ | ⟨rfl, hw1⟩ | ⟨rfl, hw1⟩ <;>
        first | exact huw rfl | (rw [hu1, hw1] at htake; cases htake)
    have hu_pos : 0 < u.toWord.length := by
      rcases hu with ⟨d, hd, rfl | rfl⟩ <;> simp [hcr.length_toWord_cyclicRotate, hw_len]
    have hw_pos : 0 < w.toWord.length := by
      rcases hw with ⟨d, hd, rfl | rfl⟩ <;> simp [hcr.length_toWord_cyclicRotate, hw_len]
    rw [hlcp0, Nat.cast_zero]
    exact mul_pos (by norm_num) (lt_min (Nat.cast_pos.mpr hu_pos) (Nat.cast_pos.mpr hw_pos))

/-- Joint intended-domain non-vacuity witness on `FreeGroup (Fin 2)` at `lam = 1 / 6`,
`d = 1 / 24`, and `l = 12`, exhibiting both a genuine $C'(1/6)$ presentation and a cyclically
reduced proper-power presentation outside $C'(1/6)$ alongside strong few-relators genericity,
Gromov density genericity, and Ashcroft–Roney-Dougal genericity. -/
theorem smallCancPres_intended_domain_witness :
    (⟨1, fun _ ↦ of (0 : Fin 2) * of 1⟩ :
        Σ m : ℕ, Fin m → FreeGroup (Fin 2)) ∈ smallCancPres (Fin 2) (1 / 6) ∧
      (⟨1, fun _ ↦ of (0 : Fin 2) ^ 2⟩ :
        Σ m : ℕ, Fin m → FreeGroup (Fin 2)) ∈
          allPresentations (Fin 2) \ smallCancPres (Fin 2) (1 / 6) ∧
      IsStronglyGenericFewRelators (Fin 2) (smallCancPres (Fin 2) (1 / 6)) ∧
      IsGenericAtDensity (Fin 2) (1 / 24) (smallCancPres (Fin 2) (1 / 6)) ∧
      IsGenericAshcroftRoneyDougal 12 (1 / 24) (fun r ↦ smallCancPres (Fin r) (1 / 6)) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_smallCancPres_iff]
    refine ⟨le_rfl, ?_⟩
    simpa [List.ofFn_succ] using isMetricSmallCancellation_one_sixth_fin2
  · rw [mem_allPresentations_iff]
    refine ⟨le_rfl, fun _ ↦ ?_⟩
    have hword : ((of (0 : Fin 2)) ^ 2).toWord = List.replicate 2 ((0 : Fin 2), true) := by
      decide
    rw [hword]
    exact (IsCyclicallyReduced.singleton (x := ((0 : Fin 2), true))).flatten_replicate 2
  · rw [mem_smallCancPres_iff]
    rintro ⟨_, hsc⟩
    have hpf := (isMetricSmallCancellation_iff_lcp.mp hsc).2.2.1 ((of (0 : Fin 2)) ^ 2)
      (List.mem_ofFn.mpr ⟨0, rfl⟩)
    exact hpf (Group.isProperPower_iff.mpr ⟨of 0, 2, by decide, rfl⟩)
  · exact smallCancPres_isStronglyGenericFewRelators (Fin 2) (by decide) (by norm_num)
      (by norm_num)
  · exact smallCancPres_isGenericAtDensity (Fin 2) (by decide) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact smallCancPres_isGenericAshcroftRoneyDougal (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by decide)

end IntendedDomainWitness

end Papers.arxiv_2002_07356
