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

public import Papers.arxiv_2011_10554.PercolationClusters
import all Papers.arxiv_2011_10554.FockAlgebra
import all Papers.arxiv_2011_10554.ZeroInteractionConds
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Ring

/-!
# Symmetric Cluster Spin-Flip Expansion and Permutation Equivalence

Formalizes the combinatorial spin-lowering expansion of `phClusterBasisState` (Section III.B,
`Eqs. (11)–(12)`) for `arXiv:2011.10554v4`:

* Cluster down-spin counter `spinDownCount`, configuration fibers `downCountConfigs A r`, and
  existence of a component-preserving permutation equating any two configurations in the same
  `downCountConfigs A r` fiber (`exists_perm_of_spinDownCount_eq`).
* Symmetric factorial expansion `phClusterBasisState_eq_factorial_smul_sum` expressing
  `phClusterBasisState t_f t_fp A r` as `(∏ c, (r c)!) • ∑ σ ∈ downCountConfigs A r, |Φ_{A, σ}⟩`.
* Nonvanishing `phClusterBasisState_ne_zero` whenever `t_fp ≠ 0` and
  `∀ c, r c ≤ (clusterCellFinset A c).card`, and containment
  `phClusterBasisState_mem_flatBandFockSpan`.

## Source correspondence

* `main.tex` (`arXiv:2011.10554v4`): Section III.B (`Eqs. (11)–(12)`, lines 330–355, 430–444),
  formalized under standard Lean axioms.
-/

namespace Papers.arxiv_2011_10554

open Complex

public section

section Expansion

variable {L₁ L₂ : ℕ}

private lemma clusterSpinMinus_vacuumState [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (C : Finset (FCell L₁ L₂)) :
    clusterSpinMinus t_f t_fp C vacuumState = 0 := by
  rw [clusterSpinMinus_def, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [mul_apply_eq_comp, show annihilateOp m .up (vacuumState : FockSpace (OrbitalSite L₁ L₂)) =
    0 from by convert annihilateOp_vacuumState (M := OrbitalSite L₁ L₂) m .up, map_zero]

/-- Number of spin-down cells in component `c` of configuration `σ : A → Spin`. -/
noncomputable def spinDownCount (A : Finset (FCell L₁ L₂)) (σ : A → Spin)
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) : ℕ :=
  (A.attach.filter fun x ↦ x.1 ∈ clusterCellFinset A c ∧ σ x = .down).card

/-- Definitional expansion of `spinDownCount`. -/
lemma spinDownCount_def (A : Finset (FCell L₁ L₂)) (σ : A → Spin)
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    spinDownCount A σ c =
      (A.attach.filter fun x ↦ x.1 ∈ clusterCellFinset A c ∧ σ x = .down).card := by
  unfold spinDownCount; rfl

lemma spinDownCount_le_card (A : Finset (FCell L₁ L₂)) (σ : A → Spin)
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    spinDownCount A σ c ≤ (clusterCellFinset A c).card := by
  rw [spinDownCount_def]
  let f : A → FCell L₁ L₂ := Subtype.val
  have hinj : Function.Injective f := Subtype.coe_injective
  rw [← Finset.card_map ⟨f, hinj⟩]
  refine Finset.card_le_card fun R hR ↦ ?_
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hR
  exact (Finset.mem_filter.mp hx).2.1

private lemma spinDownCount_update_down (A : Finset (FCell L₁ L₂)) (σ : A → Spin)
    {x : A} (hx : σ x = .up)
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    spinDownCount A (Function.update σ x .down) c =
      if x.1 ∈ clusterCellFinset A c then spinDownCount A σ c + 1 else spinDownCount A σ c := by
  simp only [spinDownCount_def]
  by_cases hxc : x.1 ∈ clusterCellFinset A c
  · simp only [hxc, ↓reduceIte]
    have hnot : x ∉ A.attach.filter fun y ↦ y.1 ∈ clusterCellFinset A c ∧ σ y = .down := by
      simp [hx]
    have heq : (A.attach.filter fun y ↦
        y.1 ∈ clusterCellFinset A c ∧ Function.update σ x .down y = .down) =
        insert x (A.attach.filter fun y ↦ y.1 ∈ clusterCellFinset A c ∧ σ y = .down) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert]
      by_cases hyx : y = x
      · subst hyx; simp [hxc]
      · simp [hyx]
    rw [heq, Finset.card_insert_of_notMem hnot]
  · simp only [hxc, ↓reduceIte]
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_attach, true_and]
    by_cases hyx : y = x
    · subst hyx; simp [hxc]
    · simp [Function.update_of_ne hyx]

private lemma spinDownCount_update_up (A : Finset (FCell L₁ L₂)) (σ : A → Spin)
    {x : A} (hx : σ x = .down)
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :
    spinDownCount A (Function.update σ x .up) c =
      if x.1 ∈ clusterCellFinset A c then spinDownCount A σ c - 1 else spinDownCount A σ c := by
  simp only [spinDownCount_def]
  by_cases hxc : x.1 ∈ clusterCellFinset A c
  · simp only [hxc, ↓reduceIte]
    have hmem : x ∈ A.attach.filter fun y ↦ y.1 ∈ clusterCellFinset A c ∧ σ y = .down :=
      Finset.mem_filter.mpr ⟨Finset.mem_attach A x, hxc, hx⟩
    have heq : (A.attach.filter fun y ↦
        y.1 ∈ clusterCellFinset A c ∧ Function.update σ x .up y = .down) =
        (A.attach.filter fun y ↦ y.1 ∈ clusterCellFinset A c ∧ σ y = .down).erase x := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_erase]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, and_comm]
    rw [heq, Finset.card_erase_of_mem hmem]
  · simp only [hxc, ↓reduceIte]
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_attach, true_and]
    by_cases hyx : y = x
    · subst hyx; simp [hxc]
    · simp [Function.update_of_ne hyx]

private lemma foldr_localizedCreate_congr [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (σ₁ σ₂ : FCell L₁ L₂ → Spin) (l : List (FCell L₁ L₂))
    (h : ∀ R ∈ l, σ₁ R = σ₂ R) :
    l.foldr (fun R acc ↦ localizedCreate t_f t_fp R (σ₁ R) * acc) 1 =
      l.foldr (fun R acc ↦ localizedCreate t_f t_fp R (σ₂ R) * acc) 1 := by
  induction l with
  | nil => rfl
  | cons R xs ih =>
    simp only [List.foldr_cons, h R List.mem_cons_self,
      ih fun Q hQ ↦ h Q (List.mem_cons_of_mem R hQ)]

private lemma list_clusterSpinMinus_apply [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent)
    (l : List (FCell L₁ L₂)) (hl : ∀ R ∈ l, R ∈ A) (hnodup : l.Nodup) (σ : A → Spin) :
    clusterSpinMinus t_f t_fp (clusterCellFinset A c)
      ((l.foldr (fun R acc ↦ localizedCreate t_f t_fp R (extendSpin σ R) * acc) 1) vacuumState) =
      ∑ x ∈ (A.attach.filter fun x ↦ x.1 ∈ l ∧ x.1 ∈ clusterCellFinset A c ∧ σ x = .up),
        ((l.foldr (fun R acc ↦
          localizedCreate t_f t_fp R (extendSpin (Function.update σ x .down) R) * acc) 1)
          vacuumState) := by
  classical
  let D := clusterSpinMinus t_f t_fp (clusterCellFinset A c)
  induction l with
  | nil =>
    simp only [List.foldr_nil, one_apply_eq_self, List.not_mem_nil, false_and, Finset.filter_false,
      Finset.sum_empty]
    exact clusterSpinMinus_vacuumState t_f t_fp _
  | cons R xs ih =>
    rw [List.nodup_cons] at hnodup
    have hR : R ∈ A := hl R List.mem_cons_self
    have ih' := ih (fun Q hQ ↦ hl Q (List.mem_cons_of_mem R hQ)) hnodup.2
    simp only [List.foldr_cons, mul_apply_eq_comp]
    by_cases hσR : σ ⟨R, hR⟩ = .up
    · have hexR : extendSpin σ R = .up := by rw [extendSpin_apply_mem _ hR, hσR]
      by_cases hRc : R ∈ clusterCellFinset A c
      · have hcomm : D * localizedCreate t_f t_fp R .up =
            localizedCreate t_f t_fp R .up * D + localizedCreate t_f t_fp R .down :=
          (eq_add_of_sub_eq
            (clusterSpinMinus_comm_localizedCreate_up_mem t_f t_fp hRc)).trans (add_comm _ _)
        rw [hexR, ← mul_apply_eq_comp, hcomm, LinearMap.add_apply, mul_apply_eq_comp, ih', map_sum]
        have hpart : (A.attach.filter fun x ↦
            x.1 ∈ R :: xs ∧ x.1 ∈ clusterCellFinset A c ∧ σ x = .up) =
            insert ⟨R, hR⟩ (A.attach.filter fun x ↦
              x.1 ∈ xs ∧ x.1 ∈ clusterCellFinset A c ∧ σ x = .up) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_insert,
            List.mem_cons]
          constructor
          · rintro ⟨rfl | hxs, hc, hs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxs, hc, hs⟩
          · rintro (rfl | ⟨hxs, hc, hs⟩)
            · exact ⟨Or.inl rfl, hRc, hσR⟩
            · exact ⟨Or.inr hxs, hc, hs⟩
        have hnot : (⟨R, hR⟩ : A) ∉ A.attach.filter fun x ↦
            x.1 ∈ xs ∧ x.1 ∈ clusterCellFinset A c ∧ σ x = .up := by
          simp [hnodup.1]
        rw [hpart, Finset.sum_insert hnot, add_comm]
        congr 1
        · have hxs_eq := foldr_localizedCreate_congr t_f t_fp
              (extendSpin (Function.update σ ⟨R, hR⟩ .down)) (extendSpin σ) xs fun Q hQ ↦ by
            have hQA : Q ∈ A := hl Q (List.mem_cons_of_mem R hQ)
            have hne : (⟨Q, hQA⟩ : A) ≠ ⟨R, hR⟩ := fun heq ↦ hnodup.1 (by
              have hval := congrArg Subtype.val heq; dsimp at hval; rw [← hval]; exact hQ)
            simp [extendSpin_apply_mem _ hQA, Function.update_of_ne hne]
          simp only [extendSpin_apply_mem _ hR, Function.update_self, hxs_eq]
        · refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hxs : x.1 ∈ xs := (Finset.mem_filter.mp hx).2.1
          have hne : (⟨R, hR⟩ : A) ≠ x := fun heq ↦ hnodup.1 (by
            have hval := congrArg Subtype.val heq; dsimp at hval; rw [hval]; exact hxs)
          rw [extendSpin_apply_mem _ hR, Function.update_of_ne hne, hσR]
      · have hcomm : D * localizedCreate t_f t_fp R .up = localizedCreate t_f t_fp R .up * D := by
          apply sub_eq_zero.mp
          apply clusterSpinMinus_comm_localizedCreate_up_of_disjoint
          intro m hm
          by_contra hw
          let c' := ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk
            ⟨R, hR⟩
          have hne : c ≠ c' := fun heq ↦ hRc (mem_clusterCellFinset.mpr ⟨hR, heq.symm⟩)
          have hdisj := disjoint_clusterSupport t_f t_fp A hne
          exact Finset.disjoint_left.mp hdisj hm
            (mem_clusterSupport.mpr ⟨R, mem_clusterCellFinset.mpr ⟨hR, rfl⟩, hw⟩)
        rw [hexR, ← mul_apply_eq_comp, hcomm, mul_apply_eq_comp, ih', map_sum]
        have hpart : (A.attach.filter fun x ↦
            x.1 ∈ R :: xs ∧ x.1 ∈ clusterCellFinset A c ∧ σ x = .up) =
            (A.attach.filter fun x ↦
              x.1 ∈ xs ∧ x.1 ∈ clusterCellFinset A c ∧ σ x = .up) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_attach, true_and, List.mem_cons]
          exact ⟨fun ⟨h1, hc, hs⟩ ↦ ⟨h1.resolve_left fun heq ↦ hRc (heq ▸ hc), hc, hs⟩,
            fun ⟨h1, hc, hs⟩ ↦ ⟨Or.inr h1, hc, hs⟩⟩
        rw [hpart]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxs : x.1 ∈ xs := (Finset.mem_filter.mp hx).2.1
        have hne : (⟨R, hR⟩ : A) ≠ x := fun heq ↦ hnodup.1 (by
          have hval := congrArg Subtype.val heq; dsimp at hval; rw [hval]; exact hxs)
        rw [extendSpin_apply_mem _ hR, Function.update_of_ne hne, hσR]
    · have hdn : σ ⟨R, hR⟩ = .down := by cases h : σ ⟨R, hR⟩ <;> simp_all
      have hexR : extendSpin σ R = .down := by rw [extendSpin_apply_mem _ hR, hdn]
      rw [hexR, ← mul_apply_eq_comp, clusterSpinMinus_comm_localizedCreate_down, mul_apply_eq_comp,
        ih', map_sum]
      have hpart : (A.attach.filter fun x ↦
          x.1 ∈ R :: xs ∧ x.1 ∈ clusterCellFinset A c ∧ σ x = .up) =
          (A.attach.filter fun x ↦
            x.1 ∈ xs ∧ x.1 ∈ clusterCellFinset A c ∧ σ x = .up) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_attach, true_and, List.mem_cons]
        exact ⟨fun ⟨h1, hc, hs⟩ ↦ ⟨h1.resolve_left fun heq ↦ by
          have : x = ⟨R, hR⟩ := Subtype.ext heq; rw [this, hdn] at hs; simp at hs, hc, hs⟩,
          fun ⟨h1, hc, hs⟩ ↦ ⟨Or.inr h1, hc, hs⟩⟩
      rw [hpart]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxs : x.1 ∈ xs := (Finset.mem_filter.mp hx).2.1
      have hne : (⟨R, hR⟩ : A) ≠ x := fun heq ↦ hnodup.1 (by
        have hval := congrArg Subtype.val heq; dsimp at hval; rw [hval]; exact hxs)
      rw [extendSpin_apply_mem _ hR, Function.update_of_ne hne, hdn]

private lemma clusterSpinMinus_prodSpinState [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent)
    (σ : A → Spin) :
    clusterSpinMinus t_f t_fp (clusterCellFinset A c) (prodSpinState t_f t_fp A (extendSpin σ)) =
      ∑ x ∈ (A.attach.filter fun x ↦ x.1 ∈ clusterCellFinset A c ∧ σ x = .up),
        prodSpinState t_f t_fp A (extendSpin (Function.update σ x .down)) := by
  classical
  simp only [prodSpinState_def, prodSpinCreate_def]
  rw [list_clusterSpinMinus_apply t_f t_fp A c (A.sort fCellLE)
    (fun R hR ↦ (Finset.mem_sort fCellLE).mp hR) (A.sort_nodup fCellLE) σ]
  congr 1; ext x
  simp [Finset.mem_sort]

/-- Subset of `A → Spin` configurations having `r c` spin-down sites in each cluster `c`. -/
noncomputable def downCountConfigs (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    Finset (A → Spin) :=
  @Finset.filter (A → Spin) (fun σ : A → Spin ↦ ∀ c, spinDownCount A σ c = r c)
    (Classical.decPred _) Finset.univ

/-- Membership criterion for `downCountConfigs`. -/
@[simp]
lemma mem_downCountConfigs (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ)
    (σ : A → Spin) :
    σ ∈ downCountConfigs A r ↔ ∀ c, spinDownCount A σ c = r c := by
  classical
  simp [downCountConfigs]

private lemma clusterSpinMinus_pow_sum [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    [DecidableEq ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent]
    (S : Finset ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent)
    (c₀ : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) (hc₀ : c₀ ∉ S)
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) (k : ℕ) :
    (clusterSpinMinus t_f t_fp (clusterCellFinset A c₀) ^ k)
      (∑ σ ∈ @Finset.filter (A → Spin) (fun σ : A → Spin ↦
          (∀ c ∈ S, spinDownCount A σ c = r c) ∧ (∀ c ∉ S, spinDownCount A σ c = 0))
          (Classical.decPred _) Finset.univ,
        prodSpinState t_f t_fp A (extendSpin σ)) =
      ((k.factorial : ℂ)) •
        ∑ σ ∈ @Finset.filter (A → Spin) (fun σ : A → Spin ↦
          (∀ c ∈ insert c₀ S,
            spinDownCount A σ c = Function.update r c₀ k c) ∧
          (∀ c ∉ insert c₀ S, spinDownCount A σ c = 0))
          (Classical.decPred _) Finset.univ,
        prodSpinState t_f t_fp A (extendSpin σ) := by
  let F (m : ℕ) : Finset (A → Spin) :=
    @Finset.filter (A → Spin) (fun σ : A → Spin ↦
      (∀ c ∈ insert c₀ S, spinDownCount A σ c = Function.update r c₀ m c) ∧
      (∀ c ∉ insert c₀ S, spinDownCount A σ c = 0))
      (Classical.decPred _) Finset.univ
  have hF0 : (@Finset.filter (A → Spin) (fun σ : A → Spin ↦
      (∀ c ∈ S, spinDownCount A σ c = r c) ∧ (∀ c ∉ S, spinDownCount A σ c = 0))
      (Classical.decPred _) Finset.univ) = F 0 := by
    ext σ; simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; refine ⟨?_, fun c hc ↦ h2 c fun h ↦ hc (Finset.mem_insert_of_mem h)⟩
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hS
      · simp [h2 c hc₀]
      · have hne : c ≠ c₀ := fun heq ↦ hc₀ (heq ▸ hS)
        simp [Function.update_of_ne hne, h1 c hS]
    · rintro ⟨h1, h2⟩; refine ⟨fun c hS ↦ ?_, fun c hc ↦ ?_⟩
      · have hne : c ≠ c₀ := fun heq ↦ hc₀ (heq ▸ hS)
        simpa [Function.update_of_ne hne] using h1 c (Finset.mem_insert_of_mem hS)
      · by_cases heq : c = c₀
        · subst heq; simpa using h1 c (Finset.mem_insert_self _ _)
        · exact h2 c (fun hmem ↦ (Finset.mem_insert.mp hmem).elim heq hc)
  have hmain : ∀ m : ℕ, (clusterSpinMinus t_f t_fp (clusterCellFinset A c₀) ^ m)
      (∑ σ ∈ F 0, prodSpinState t_f t_fp A (extendSpin σ)) =
      ((m.factorial : ℂ)) • ∑ σ ∈ F m, prodSpinState t_f t_fp A (extendSpin σ) := by
    intro m
    induction m with
    | zero => simp [F]
    | succ k ih =>
      classical
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, map_sum]
      simp_rw [clusterSpinMinus_prodSpinState]
      let upSet (σ : A → Spin) : Finset A :=
        A.attach.filter fun x ↦ x.1 ∈ clusterCellFinset A c₀ ∧ σ x = .up
      let downSet (τ : A → Spin) : Finset A :=
        A.attach.filter fun x ↦ x.1 ∈ clusterCellFinset A c₀ ∧ τ x = .down
      have hreidx :
          ((F k).sigma upSet).sum
            (fun p ↦ prodSpinState t_f t_fp A (extendSpin (Function.update p.1 p.2 .down))) =
          ((F (k + 1)).sigma downSet).sum
            (fun q ↦ prodSpinState t_f t_fp A (extendSpin q.1)) := by
        refine Finset.sum_bij'
          (fun p _ ↦ ⟨Function.update p.1 p.2 .down, p.2⟩)
          (fun q _ ↦ ⟨Function.update q.1 q.2 .up, q.2⟩)
          (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ rfl)
        · simp only [Finset.mem_sigma, F, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_attach, upSet] at hp
          rcases hp with ⟨⟨h1, h2⟩, hx1, hx2⟩
          simp only [Finset.mem_sigma, F, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_attach, downSet, Function.update_self, and_true]
          refine ⟨⟨?_, ?_⟩, hx1⟩
          · intro c hc
            rw [spinDownCount_update_down A p.1 hx2 c]
            by_cases heq : c = c₀
            · subst heq; simp only [hx1, ↓reduceIte]
              simpa using h1 c (Finset.mem_insert_self _ _)
            · have hxnc : p.2.1 ∉ clusterCellFinset A c :=
                Finset.disjoint_left.mp (clusterCellFinset_disjoint A (Ne.symm heq)) hx1
              simpa [hxnc, Function.update_of_ne heq] using h1 c hc
          · intro c hnc
            rw [spinDownCount_update_down A p.1 hx2 c]
            have heq : c ≠ c₀ := fun h ↦ hnc (h ▸ Finset.mem_insert_self _ _)
            have hxnc : p.2.1 ∉ clusterCellFinset A c :=
              Finset.disjoint_left.mp (clusterCellFinset_disjoint A (Ne.symm heq)) hx1
            simp [hxnc, h2 c hnc]
        · simp only [Finset.mem_sigma, F, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_attach, downSet] at hq
          rcases hq with ⟨⟨h1, h2⟩, hx1, hx2⟩
          simp only [Finset.mem_sigma, F, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_attach, upSet, Function.update_self, and_true]
          refine ⟨⟨?_, ?_⟩, hx1⟩
          · intro c hc
            rw [spinDownCount_update_up A q.1 hx2 c]
            by_cases heq : c = c₀
            · subst heq
              have hk1 := h1 c (Finset.mem_insert_self _ _)
              simp only [Function.update_self] at hk1
              simp [hx1, hk1]
            · have hxnc : q.2.1 ∉ clusterCellFinset A c :=
                Finset.disjoint_left.mp (clusterCellFinset_disjoint A (Ne.symm heq)) hx1
              simpa [hxnc, Function.update_of_ne heq] using h1 c hc
          · intro c hnc
            rw [spinDownCount_update_up A q.1 hx2 c]
            have heq : c ≠ c₀ := fun h ↦ hnc (h ▸ Finset.mem_insert_self _ _)
            have hxnc : q.2.1 ∉ clusterCellFinset A c :=
              Finset.disjoint_left.mp (clusterCellFinset_disjoint A (Ne.symm heq)) hx1
            simp [hxnc, h2 c hnc]
        · simp only [Finset.mem_sigma, upSet, Finset.mem_filter, Finset.mem_attach, true_and] at hp
          refine Sigma.ext (funext fun y ↦ ?_) HEq.rfl
          by_cases hy : y = p.2
          · subst hy; simp [hp.2.2]
          · simp [Function.update_of_ne hy]
        · simp only [Finset.mem_sigma, downSet, Finset.mem_filter, Finset.mem_attach,
            true_and] at hq
          refine Sigma.ext (funext fun y ↦ ?_) HEq.rfl
          by_cases hy : y = q.2
          · subst hy; simp [hq.2.2]
          · simp [Function.update_of_ne hy]
      have hreidx' :
          (∑ σ ∈ F k, ∑ x ∈ upSet σ,
            prodSpinState t_f t_fp A (extendSpin (Function.update σ x .down))) =
          ∑ τ ∈ F (k + 1), ((k + 1 : ℕ) : ℂ) • prodSpinState t_f t_fp A (extendSpin τ) := by
        have h1 : (∑ σ ∈ F k, ∑ x ∈ upSet σ,
              prodSpinState t_f t_fp A (extendSpin (Function.update σ x .down))) =
            ((F k).sigma upSet).sum (fun p ↦
              prodSpinState t_f t_fp A (extendSpin (Function.update p.1 p.2 .down))) :=
          (Finset.sum_sigma (F k) upSet (fun p ↦
            prodSpinState t_f t_fp A (extendSpin (Function.update p.1 p.2 .down)))).symm
        have h2 : ((F (k + 1)).sigma downSet).sum
              (fun q ↦ prodSpinState t_f t_fp A (extendSpin q.1)) =
            ∑ τ ∈ F (k + 1), ∑ _ ∈ downSet τ,
              prodSpinState t_f t_fp A (extendSpin τ) :=
          Finset.sum_sigma (F (k + 1)) downSet (fun q ↦
            prodSpinState t_f t_fp A (extendSpin q.1))
        rw [h1, hreidx, h2]
        refine Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hds : (downSet τ).card = spinDownCount A τ c₀ := by
          rw [spinDownCount_def]
        have hm1 : spinDownCount A τ c₀ = k + 1 := by
          have hm := ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hτ).2.1 c₀
            (Finset.mem_insert_self _ _)
          simpa using hm
        have hcard : (downSet τ).card = k + 1 := hds.trans hm1
        rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add, Nat.cast_one]
      have hup : ∀ σ : A → Spin,
          (A.attach.filter fun x ↦ x.1 ∈ clusterCellFinset A c₀ ∧ σ x = .up) = upSet σ :=
        fun _ ↦ by ext x; simp only [upSet, Finset.mem_filter]
      simp_rw [hup]
      rw [hreidx', ← Finset.smul_sum, smul_smul]
      congr 1
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
  rw [hF0]
  exact hmain k

/-- Symmetric spin-flip expansion of `phClusterBasisState` as `(∏ c, (r c)!)` times the sum over
all spin configurations in `downCountConfigs A r`. -/
theorem phClusterBasisState_eq_factorial_smul_sum [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    phClusterBasisState t_f t_fp A r =
      (∏ c ∈ clusterComponents A, ((r c).factorial : ℂ)) •
        ∑ σ ∈ downCountConfigs A r, prodSpinState t_f t_fp A (extendSpin σ) := by
  classical
  let fop (c : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent) :=
    clusterSpinMinus t_f t_fp (clusterCellFinset A c) ^ r c
  have hfop : ∀ S : Finset ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent,
      (S : Set _).Pairwise (Function.onFun Commute fop) := fun _ _ _ _ _ _ ↦
    (commute_clusterSpinMinus t_f t_fp _ _).pow_left _ |>.pow_right _
  have hgen : ∀ S : Finset ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent,
      (S.noncommProd fop (hfop S)) (fmSeedState t_f t_fp A) =
      (∏ c ∈ S, ((r c).factorial : ℂ)) •
        ∑ σ ∈ Finset.univ.filter (fun σ : A → Spin ↦
          (∀ c ∈ S, spinDownCount A σ c = r c) ∧ (∀ c ∉ S, spinDownCount A σ c = 0)),
        prodSpinState t_f t_fp A (extendSpin σ) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      rw [Finset.noncommProd_empty, one_apply_eq_self, Finset.prod_empty, one_smul]
      have hfilt : (Finset.univ.filter fun σ : A → Spin ↦
          (∀ c ∈ (∅ : Finset _), spinDownCount A σ c = r c) ∧
          (∀ c ∉ (∅ : Finset _), spinDownCount A σ c = 0)) =
          {(fun _ : A ↦ .up)} := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          IsEmpty.forall_iff, implies_true, Finset.mem_singleton]
        constructor
        · intro h0; ext ⟨R, hR⟩
          by_contra hne
          have hdn : σ ⟨R, hR⟩ = .down := by cases h : σ ⟨R, hR⟩ <;> simp_all
          let c := ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk
            ⟨R, hR⟩
          have hpos : 0 < spinDownCount A σ c := by
            rw [spinDownCount_def]
            exact Finset.card_pos.mpr ⟨⟨R, hR⟩, by simp [c, hdn]⟩
          have hcz : spinDownCount A σ c = 0 := h0 c not_false
          omega
        · rintro rfl c _; simp [spinDownCount_def]
      rw [hfilt, Finset.sum_singleton, fmSeedState_def]
      congr 1
      ext R
      by_cases hR : R ∈ A <;> simp [hR]
    | insert c₀ S hc₀ ih =>
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hc₀, mul_apply_eq_comp, ih, map_smul]
      dsimp only [fop]
      have hfilteq : (Finset.univ.filter fun σ : A → Spin ↦
          (∀ c ∈ S, spinDownCount A σ c = r c) ∧ (∀ c ∉ S, spinDownCount A σ c = 0)) =
          (@Finset.filter (A → Spin) (fun σ : A → Spin ↦
            (∀ c ∈ S, spinDownCount A σ c = r c) ∧ (∀ c ∉ S, spinDownCount A σ c = 0))
            (Classical.decPred _) Finset.univ) := by ext; simp
      rw [hfilteq, clusterSpinMinus_pow_sum t_f t_fp A S c₀ hc₀ r (r c₀), smul_smul,
        Finset.prod_insert hc₀, mul_comm ((r c₀).factorial : ℂ)]
      congr 2; ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        rintro c (rfl | hc)
        · simpa using h1 c (Or.inl rfl)
        · have hne : c ≠ c₀ := fun heq ↦ hc₀ (heq ▸ hc)
          simpa [Function.update_of_ne hne] using h1 c (Or.inr hc)
      · rintro ⟨h1, h2⟩; refine ⟨?_, h2⟩
        rintro c (rfl | hc)
        · simpa using h1 c (Or.inl rfl)
        · have hne : c ≠ c₀ := fun heq ↦ hc₀ (heq ▸ hc)
          simpa [Function.update_of_ne hne] using h1 c (Or.inr hc)
  have heq_prod : phClusterBasisState t_f t_fp A r =
      ((clusterComponents A).noncommProd fop (hfop (clusterComponents A)))
        (fmSeedState t_f t_fp A) := by
    rw [phClusterBasisState_def]
  rw [heq_prod, hgen (clusterComponents A)]
  congr 2; ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_downCountConfigs]
  exact ⟨fun ⟨h1, _⟩ c ↦ h1 c (mem_clusterComponents A c),
    fun h ↦ ⟨fun c _ ↦ h c, fun c hc ↦ absurd (mem_clusterComponents A c) hc⟩⟩

/-- Every `phClusterBasisState` is nonzero when `ht_fp : t_fp ≠ 0` and
`∀ c, r c ≤ (clusterCellFinset A c).card`. -/
theorem phClusterBasisState_ne_zero [NeZero L₁] [NeZero L₂] {t_f t_fp : ℝ} (ht_fp : t_fp ≠ 0)
    (A : Finset (FCell L₁ L₂))
    {r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ}
    (hr : ∀ c, r c ≤ (clusterCellFinset A c).card) :
    phClusterBasisState t_f t_fp A r ≠ 0 := by
  classical
  have hex : ∀ c, ∃ T ⊆ clusterCellFinset A c, T.card = r c :=
    fun c ↦ Finset.exists_subset_card_eq (hr c)
  choose T hTsub hTcard using hex
  let comp (x : A) :=
    ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk x
  let σ₀ : A → Spin := fun x ↦ if x.1 ∈ T (comp x) then .down else .up
  have hσ₀ : σ₀ ∈ downCountConfigs A r := by
    rw [mem_downCountConfigs]; intro c
    rw [spinDownCount_def]
    have hfilt : (A.attach.filter fun x ↦ x.1 ∈ clusterCellFinset A c ∧ σ₀ x = .down) =
        (T c).attach.map (⟨fun y : T c ↦ ⟨y.1, clusterCellFinset_subset (hTsub c y.2)⟩,
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : A → _) h)⟩ : ↥(T c) ↪ ↥A) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_map, Subtype.exists]
      constructor
      · rintro ⟨hxc, hs⟩
        have hcomp : comp x = c := (mem_clusterCellFinset.mp hxc).2
        have hxT : x.1 ∈ T c := by
          dsimp only [σ₀] at hs; rw [hcomp] at hs; by_contra hnt; simp [hnt] at hs
        exact ⟨x.1, hxT, Subtype.ext rfl⟩
      · rintro ⟨y, hyT, hyx⟩
        have hyx' : y = x.1 := congrArg Subtype.val hyx
        have hxc : x.1 ∈ clusterCellFinset A c := by
          rw [← hyx']; exact hTsub c hyT
        have hcomp : comp x = c := (mem_clusterCellFinset.mp hxc).2
        refine ⟨hxc, ?_⟩
        dsimp only [σ₀]; rw [hcomp, ← hyx']; simp [hyT]
    rw [hfilt, Finset.card_map, Finset.card_attach, hTcard c]
  intro hzero
  have hcoeff := congrArg (spinConfigCoeff t_f t_fp · A σ₀) hzero
  have hsum : (∑ τ ∈ downCountConfigs A r,
      spinDualAnnihilate t_f t_fp A σ₀ (prodSpinState t_f t_fp A (extendSpin τ)) ∅) = 1 := by
    rw [Finset.sum_eq_single σ₀]
    · have h1 := spinConfigCoeff_prodSpinState_eq (L₁ := L₁) (L₂ := L₂) (t_f := t_f)
        ht_fp A σ₀ σ₀
      rw [spinConfigCoeff_def] at h1
      simpa using h1
    · intro τ _ hne
      have h0 := spinConfigCoeff_prodSpinState_eq (L₁ := L₁) (L₂ := L₂) (t_f := t_f)
        ht_fp A σ₀ τ
      rw [spinConfigCoeff_def] at h0
      simpa [hne.symm] using h0
    · intro h; exact absurd hσ₀ h
  rw [phClusterBasisState_eq_factorial_smul_sum, spinConfigCoeff_def, map_smul, map_sum,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hsum, mul_one, spinConfigCoeff_def,
    map_zero, Pi.zero_apply] at hcoeff
  have hprod : (∏ c ∈ clusterComponents A, ((r c).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact hprod hcoeff

/-- Every `phClusterBasisState t_f t_fp A r` belongs to `flatBandFockSpan t_f t_fp A.card`. -/
theorem phClusterBasisState_mem_flatBandFockSpan [NeZero L₁] [NeZero L₂]
    (t_f t_fp : ℝ) (A : Finset (FCell L₁ L₂))
    (r : ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).ConnectedComponent → ℕ) :
    phClusterBasisState t_f t_fp A r ∈ flatBandFockSpan t_f t_fp A.card := by
  rw [phClusterBasisState_eq_factorial_smul_sum]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun σ _ ↦
    prodSpinState_mem_flatBandFockSpan t_f t_fp A (extendSpin σ))

/-- Any two spin configurations on `A` with identical per-cluster down-spin counts are related by
a connected-component-preserving permutation of `A`. -/
theorem exists_perm_of_spinDownCount_eq (A : Finset (FCell L₁ L₂)) {σ₁ σ₂ : A → Spin}
    (h : ∀ c, spinDownCount A σ₁ c = spinDownCount A σ₂ c) :
    ∃ π : Equiv.Perm A,
      (∀ x : A,
        ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk (π x) =
          ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk x) ∧
      σ₁ ∘ π = σ₂ := by
  classical
  let comp (x : A) :=
    ((overlapGraph L₁ L₂).induce (A : Set (FCell L₁ L₂))).connectedComponentMk x
  let D (σ : A → Spin) (c) : Finset A := A.attach.filter fun x ↦ comp x = c ∧ σ x = .down
  let U (σ : A → Spin) (c) : Finset A := A.attach.filter fun x ↦ comp x = c ∧ σ x = .up
  have hD_eq (σ : A → Spin) (c) : (D σ c).card = spinDownCount A σ c := by
    rw [spinDownCount_def]; congr 1; ext x; simp [D, comp]
  have hpart (σ : A → Spin) (c) :
      (D σ c).card + (U σ c).card = (A.attach.filter fun x ↦ comp x = c).card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      have h1' := (Finset.mem_filter.mp h1).2.2
      have h2' := (Finset.mem_filter.mp h2).2.2
      simp [h1'] at h2')]
    congr 1; ext x; simp only [D, U, Finset.mem_union, Finset.mem_filter, Finset.mem_attach,
      true_and]
    cases σ x <;> simp
  have hU_eq (c) : (U σ₁ c).card = (U σ₂ c).card := by
    have hd : (D σ₁ c).card = (D σ₂ c).card := by rw [hD_eq, hD_eq, h c]
    have p1 := hpart σ₁ c; have p2 := hpart σ₂ c; omega
  have hDeq : ∀ c, Nonempty (D σ₂ c ≃ D σ₁ c) := fun c ↦
    ⟨Finset.equivOfCardEq (by rw [hD_eq, hD_eq, h c])⟩
  have hUeq : ∀ c, Nonempty (U σ₂ c ≃ U σ₁ c) := fun c ↦
    ⟨Finset.equivOfCardEq (hU_eq c).symm⟩
  let fD (c) : D σ₂ c ≃ D σ₁ c := Classical.choice (hDeq c)
  let fU (c) : U σ₂ c ≃ U σ₁ c := Classical.choice (hUeq c)
  let toF (x : A) : A :=
    if hx : σ₂ x = .down then
      (fD (comp x) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach A x, rfl, hx⟩⟩).1
    else
      have hup : σ₂ x = .up := by cases h' : σ₂ x <;> simp_all
      (fU (comp x) ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach A x, rfl, hup⟩⟩).1
  let invF (y : A) : A :=
    if hy : σ₁ y = .down then
      ((fD (comp y)).symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_attach A y, rfl, hy⟩⟩).1
    else
      have hup : σ₁ y = .up := by cases h' : σ₁ y <;> simp_all
      ((fU (comp y)).symm ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_attach A y, rfl, hup⟩⟩).1
  have htoF_comp (x : A) : comp (toF x) = comp x := by
    dsimp only [toF]; split_ifs with hx
    · exact (Finset.mem_filter.mp (fD (comp x) _).2).2.1
    · exact (Finset.mem_filter.mp (fU (comp x) _).2).2.1
  have htoF_spin (x : A) : σ₁ (toF x) = σ₂ x := by
    dsimp only [toF]; split_ifs with hx
    · rw [(Finset.mem_filter.mp (fD (comp x) _).2).2.2, hx]
    · have hup : σ₂ x = .up := by cases h' : σ₂ x <;> simp_all
      rw [(Finset.mem_filter.mp (fU (comp x) _).2).2.2, hup]
  have hinvF_comp (y : A) : comp (invF y) = comp y := by
    dsimp only [invF]; split_ifs with hy
    · exact (Finset.mem_filter.mp ((fD (comp y)).symm _).2).2.1
    · exact (Finset.mem_filter.mp ((fU (comp y)).symm _).2).2.1
  have hinvF_spin (y : A) : σ₂ (invF y) = σ₁ y := by
    dsimp only [invF]; split_ifs with hy
    · rw [(Finset.mem_filter.mp ((fD (comp y)).symm _).2).2.2, hy]
    · have hup : σ₁ y = .up := by cases h' : σ₁ y <;> simp_all
      rw [(Finset.mem_filter.mp ((fU (comp y)).symm _).2).2.2, hup]
  refine ⟨⟨toF, invF, fun x ↦ ?_, fun y ↦ ?_⟩, htoF_comp, funext htoF_spin⟩
  · by_cases hx : σ₂ x = .down
    · have hs : σ₁ (toF x) = .down := (htoF_spin x).trans hx
      dsimp only [invF]; rw [dite_eq_left_of_eq_true (eq_true hs)]
      have haux : ∀ c', c' = comp x →
          ∀ z : D σ₁ c', z.1 = toF x → ((fD c').symm z).1 = x := by
        rintro c' rfl z hz
        have hz' : z = fD (comp x)
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach A x, rfl, hx⟩⟩ :=
          Subtype.ext (hz.trans (by simp [toF, hx]))
        rw [hz', Equiv.symm_apply_apply]
      exact haux (comp (toF x)) (htoF_comp x) _ rfl
    · have hup : σ₂ x = .up := by cases h' : σ₂ x <;> simp_all
      have hs : σ₁ (toF x) = .up := (htoF_spin x).trans hup
      have hnd : ¬ (σ₁ (toF x) = .down) := by rw [hs]; decide
      dsimp only [invF]; rw [dite_eq_right_of_eq_false (eq_false hnd)]
      have haux : ∀ c', c' = comp x →
          ∀ z : U σ₁ c', z.1 = toF x → ((fU c').symm z).1 = x := by
        rintro c' rfl z hz
        have hz' : z = fU (comp x)
            ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_attach A x, rfl, hup⟩⟩ :=
          Subtype.ext (hz.trans (by simp [toF, hx]))
        rw [hz', Equiv.symm_apply_apply]
      exact haux (comp (toF x)) (htoF_comp x) _ rfl
  · by_cases hy : σ₁ y = .down
    · have hs : σ₂ (invF y) = .down := (hinvF_spin y).trans hy
      dsimp only [toF]; rw [dite_eq_left_of_eq_true (eq_true hs)]
      have haux : ∀ c', c' = comp y →
          ∀ z : D σ₂ c', z.1 = invF y → (fD c' z).1 = y := by
        rintro c' rfl z hz
        have hz' : z = (fD (comp y)).symm
            ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_attach A y, rfl, hy⟩⟩ :=
          Subtype.ext (hz.trans (by simp [invF, hy]))
        rw [hz', Equiv.apply_symm_apply]
      exact haux (comp (invF y)) (hinvF_comp y) _ rfl
    · have hup : σ₁ y = .up := by cases h' : σ₁ y <;> simp_all
      have hs : σ₂ (invF y) = .up := (hinvF_spin y).trans hup
      have hnd : ¬ (σ₂ (invF y) = .down) := by rw [hs]; decide
      dsimp only [toF]; rw [dite_eq_right_of_eq_false (eq_false hnd)]
      have haux : ∀ c', c' = comp y →
          ∀ z : U σ₂ c', z.1 = invF y → (fU c' z).1 = y := by
        rintro c' rfl z hz
        have hz' : z = (fU (comp y)).symm
            ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_attach A y, rfl, hup⟩⟩ :=
          Subtype.ext (hz.trans (by simp [invF, hy]))
        rw [hz', Equiv.apply_symm_apply]
      exact haux (comp (invF y)) (hinvF_comp y) _ rfl

end Expansion

end

end Papers.arxiv_2011_10554
