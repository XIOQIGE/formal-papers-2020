module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Steinicke, Markus Penz, Bine
   Penz, "On a combinatorial problem in the Secret Santa ritual", arXiv:2003.06269 (v1),
   https://arxiv.org/abs/2003.06269. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2003_06269.Basic
public import PaperLib.Combinatorics.Analytic.CompositionalEgf
import PaperLib.Combinatorics.Derangements.CycleClassification
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.RingTheory.PowerSeries.Log
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.Order.Partition.FormPerm
import TauCeti.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bóna's Cycle-Length EGF Theorem and Exact Pair Counts

Formalization of Section III.C and Section IV of `arXiv:2003.06269v1` under standard Lean axioms:

- **Bóna's Theorem 4.34 (Eq. (19))**: For any set `M : Set ℕ` with `0 ∉ M`, the
  exponential generating series of permutations of `Fin N` all of whose cycle lengths (including
  fixed points as $1$-cycles) lie in `M` equals $\exp(\sum_{k \in M} X^k / k)$.
- **Specialization to $M = \{3, 4, \dots\}$ (Eq. (23), Eq. (25))**: Closed-form
  exponential generating function $(1 - X) G_{\ge 3}(X) = e^{-X - X^2 / 2}$, double-sum and
  contracted-sum formulas for $g_{\ge 3}(N)$, and $|P_N| = |F_N| - g_{\ge 3}(N)$.
- **Exact $k$ $2$-cycles (Eq. (30))**: Exact formula
  $|P_N^k| = \frac{N!}{(N - 2k)!\, 2^k\, k!} g_{\ge 3}(N - 2k)$ for $2k \le N$, vanishing for
  $N < 2k$, specialization at $k = 0$, and partition sum $\sum_{k=0}^{\lfloor N/2 \rfloor}
  |P_N^k| = |F_N|$.

## Main declarations

- `Papers.arxiv_2003_06269.permsWithCycleLengthsIn`: permutations of `Fin N` whose full cycle
  lengths lie in `M`.
- `Papers.arxiv_2003_06269.bonaCycleLengthEgf`: the exponential generating series
  $\sum_{k \in M,\, k > 0} X^k / k$.
- `Papers.arxiv_2003_06269.egf_card_permsWithCycleLengthsIn`: Bóna's Theorem 4.34
  (Eq. (19)).
- `Papers.arxiv_2003_06269.permsCycleLengthsGeThree`: fixed-point-free permutations of `Fin N`
  with no $2$-cycles ($g_{\ge 3}(N)$).
- `Papers.arxiv_2003_06269.egf_card_permsCycleLengthsGeThree`: closed-form series identity
  $(1 - X) G_{\ge 3}(X) = e^{-X} e^{-X^2 / 2}$.
- `Papers.arxiv_2003_06269.card_permsCycleLengthsGeThree_eq_double_sum`: double-sum expansion
  for $g_{\ge 3}(N)$ (Eq. (23)).
- `Papers.arxiv_2003_06269.card_permsCycleLengthsGeThree_eq_contracted_sum`: contracted-sum
  expansion for $g_{\ge 3}(N)$.
- `Papers.arxiv_2003_06269.card_twoCycleDerangements_eq_numDerangements_sub`:
  $|P_N| = |F_N| - g_{\ge 3}(N)$ (Eq. (25)).
- `Papers.arxiv_2003_06269.card_exactTwoCycleDerangements_of_two_mul_le`: exact count $|P_N^k|$
  for $2k \le N$ (Eq. (30)).
- `Papers.arxiv_2003_06269.sum_card_exactTwoCycleDerangements`: partition identity
  $\sum_{k=0}^{\lfloor N/2 \rfloor} |P_N^k| = |F_N|$.

## Source correspondence

- `arXiv:2003.06269v1`, Section III.C (Eq. (19), Eq. (23), Eq. (25))
  and Section IV (Eq. (30)).
-/

public section

namespace Papers.arxiv_2003_06269

open Equiv Equiv.Perm Finset PowerSeries

/-! ### Bóna's Theorem 4.34: Cycle-Length Restricted Permutations -/

section BonaTheorem

/-- The finite set of permutations of `Fin N` all of whose cycle lengths (including $1$-cycles
for fixed points) belong to `M`. -/
noncomputable def permsWithCycleLengthsIn (M : Set ℕ) (N : ℕ) : Finset (Perm (Fin N)) :=
  @Finset.filter _ (fun σ : Perm (Fin N) ↦
    (∀ c ∈ σ.cycleType, c ∈ M) ∧ (∀ x : Fin N, σ x = x → 1 ∈ M))
    (Classical.decPred _) Finset.univ

theorem permsWithCycleLengthsIn_def (M : Set ℕ) (N : ℕ) :
    permsWithCycleLengthsIn M N =
      @Finset.filter _ (fun σ : Perm (Fin N) ↦
        (∀ c ∈ σ.cycleType, c ∈ M) ∧ (∀ x : Fin N, σ x = x → 1 ∈ M))
        (Classical.decPred _) Finset.univ := by
  unfold permsWithCycleLengthsIn; rfl

@[simp]
theorem mem_permsWithCycleLengthsIn_iff {M : Set ℕ} {N : ℕ} {σ : Perm (Fin N)} :
    σ ∈ permsWithCycleLengthsIn M N ↔
      (∀ c ∈ σ.cycleType, c ∈ M) ∧ (∀ x : Fin N, σ x = x → 1 ∈ M) := by
  rw [permsWithCycleLengthsIn_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) Finset.univ σ).trans (by simp)

private lemma mem_permsWithCycleLengthsIn_iff_fullCycleType {M : Set ℕ} {N : ℕ}
    {σ : Perm (Fin N)} :
    σ ∈ permsWithCycleLengthsIn M N ↔ ∀ c ∈ fullCycleType σ, c ∈ M := by
  rw [mem_permsWithCycleLengthsIn_iff, fullCycleType_def, parts_partition]
  simp only [Multiset.mem_add, or_imp, forall_and]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h c hc
    obtain ⟨hne, rfl⟩ := Multiset.mem_replicate.mp hc
    have hlt : σ.support.card < Fintype.card (Fin N) := by
      rw [Fintype.card_fin] at hne ⊢
      omega
    have hne_univ : σ.support ≠ Finset.univ := fun huniv ↦ by
      rw [huniv, Finset.card_univ] at hlt
      exact lt_irrefl _ hlt
    have hex : ∃ x : Fin N, x ∉ σ.support := by
      by_contra hall
      push Not at hall
      exact hne_univ (Finset.eq_univ_of_forall hall)
    obtain ⟨x, hx⟩ := hex
    exact h x (notMem_support.mp hx)
  · intro h x hx
    refine h (1 : ℕ) (Multiset.mem_replicate.mpr ⟨?_, rfl⟩)
    have hlt : σ.support.card < Fintype.card (Fin N) := by
      refine Finset.card_lt_card ⟨Finset.subset_univ _, fun huniv ↦ ?_⟩
      have hmem : x ∈ σ.support := huniv (Finset.mem_univ x)
      exact (mem_support.mp hmem) hx
    omega

/-- The exponential generating series $\sum_{k \in M,\, k > 0} (k - 1)!\, \frac{X^k}{k!} =
\sum_{k \in M,\, k > 0} \frac{X^k}{k}$ (`arXiv:2003.06269v1`, Theorem 4.34,
Eq. (19)). -/
noncomputable def bonaCycleLengthEgf (M : Set ℕ) : PowerSeries ℚ :=
  PowerSeries.egf fun k ↦
    @ite _ (k ∈ M ∧ 0 < k) (Classical.propDecidable _) (((k - 1).factorial : ℚ)) 0

theorem bonaCycleLengthEgf_def (M : Set ℕ) :
    bonaCycleLengthEgf M =
      PowerSeries.egf fun k ↦
        @ite _ (k ∈ M ∧ 0 < k) (Classical.propDecidable _) (((k - 1).factorial : ℚ)) 0 := by
  unfold bonaCycleLengthEgf; rfl

@[simp]
theorem coeff_bonaCycleLengthEgf (M : Set ℕ) (k : ℕ) :
    coeff k (bonaCycleLengthEgf M) =
      @ite _ (k ∈ M ∧ 0 < k) (Classical.propDecidable _) ((1 : ℚ) / (k : ℚ)) 0 := by
  rw [bonaCycleLengthEgf_def, coeff_egf]
  by_cases hk : k ∈ M ∧ 0 < k
  · rw [ite_eq_left hk, ite_eq_left hk]
    have hpos : 0 < k := hk.2
    have hfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
      exact_mod_cast (Nat.mul_factorial_pred (Nat.ne_of_gt hpos)).symm
    have hkf : ((k - 1).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    rw [hfac, Algebra.algebraMap_self, RingHom.id_apply]
    field_simp
  · rw [ite_eq_right hk, ite_eq_right hk, mul_zero]

private noncomputable def cyclePartition {N : ℕ} (σ : Perm (Fin N)) :
    Finpartition (Finset.univ : Finset (Fin N)) := by
  classical
  exact Finpartition.ofSetoid (SameCycle.setoid σ)

private lemma mem_cyclePartition_part_iff {N : ℕ} (σ : Perm (Fin N)) (x y : Fin N) :
    y ∈ (cyclePartition σ).part x ↔ σ.SameCycle x y := by
  classical
  rw [cyclePartition, Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

private lemma cyclePartition_part_eq_iff {N : ℕ} (σ : Perm (Fin N)) (x y : Fin N) :
    σ.SameCycle x y ↔ (cyclePartition σ).part x = (cyclePartition σ).part y := by
  rw [← mem_cyclePartition_part_iff,
    (cyclePartition σ).mem_part_iff_part_eq_part (Finset.mem_univ y) (Finset.mem_univ x),
    eq_comm]

private lemma fullCycleType_eq_map_card_cyclePartition {N : ℕ} (σ : Perm (Fin N)) :
    fullCycleType σ = (cyclePartition σ).parts.val.map Finset.card := by
  rw [fullCycleType_eq_map_card_filter σ (cyclePartition σ).part (cyclePartition_part_eq_iff σ)]
  refine Multiset.map_congr (congrArg Finset.val ?_) fun B hB ↦ ?_
  · ext B
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ (cyclePartition σ).part_mem.2 (Finset.mem_univ x), fun hB ↦ by
      obtain ⟨x, hx⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
      exact ⟨x, (cyclePartition σ).part_eq_of_mem hB hx⟩⟩
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (cyclePartition σ).part_eq_iff_mem hB

private lemma mem_permsWithCycleLengthsIn_iff_cyclePartition {M : Set ℕ} {N : ℕ}
    {σ : Perm (Fin N)} :
    σ ∈ permsWithCycleLengthsIn M N ↔
      ∀ B ∈ (cyclePartition σ).parts, B.card ∈ M ∧ 0 < B.card := by
  rw [mem_permsWithCycleLengthsIn_iff_fullCycleType, fullCycleType_eq_map_card_cyclePartition]
  simp only [Multiset.mem_map, Finset.mem_val, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  exact ⟨fun h B hB ↦ ⟨h B hB, Finset.card_pos.mpr ((cyclePartition σ).nonempty_of_mem_parts hB)⟩,
    fun h B hB ↦ (h B hB).1⟩

private def IsCyclicPerm {α : Type*} (τ : Perm α) : Prop :=
  ∀ x y : α, τ.SameCycle x y

private noncomputable def cyclicPermsFinset (α : Type*) [Fintype α] [DecidableEq α] :
    Finset (Perm α) := by
  classical
  exact Finset.univ.filter IsCyclicPerm

private lemma mem_cyclicPermsFinset_iff {α : Type*} [Fintype α] [DecidableEq α] {τ : Perm α} :
    τ ∈ cyclicPermsFinset α ↔ IsCyclicPerm τ := by
  classical
  rw [cyclicPermsFinset, Finset.mem_filter]
  simp

private lemma card_cyclicPermsFinset_of_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {b : ℕ} (hb : 0 < b) (hα : Fintype.card α = b) :
    (cyclicPermsFinset α).card = (b - 1).factorial := by
  classical
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | hb2
  · have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have huniv : cyclicPermsFinset α = Finset.univ := by
      ext τ
      simp only [mem_cyclicPermsFinset_iff, Finset.mem_univ, iff_true]
      intro x y
      rw [Subsingleton.elim x y]
    rw [huniv, Finset.card_univ, Fintype.card_perm, hα]
    rfl
  · have hset : cyclicPermsFinset α =
        Finset.univ.filter fun τ : Perm α ↦ τ.cycleType = {b} := by
      ext τ
      simp only [mem_cyclicPermsFinset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        cycleType_eq_singleton_iff]
      constructor
      · intro hcyc
        have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨x, y, hxy⟩ := exists_pair_ne α
        have hne1 : τ ≠ 1 := by
          rintro rfl
          obtain ⟨k, rfl⟩ := hcyc x y
          simp at hxy
        obtain ⟨x₀, hx₀⟩ : ∃ x₀, τ x₀ ≠ x₀ := by
          by_contra hall
          push Not at hall
          exact hne1 (Perm.ext hall)
        have hsupp : τ.support = Finset.univ := by
          ext z
          simp only [mem_support, Finset.mem_univ, iff_true]
          intro hz
          obtain ⟨k, hk⟩ := hcyc z x₀
          have hfix := zpow_apply_eq_self_of_apply_eq_self hz k
          exact hx₀ ((hk.symm.trans hfix) ▸ hz)
        refine ⟨⟨x₀, hx₀, fun z _ ↦ hcyc x₀ z⟩, by rw [hsupp, Finset.card_univ, hα]⟩
      · rintro ⟨hc, hsupp⟩ x y
        have hsupp_univ : τ.support = Finset.univ :=
          Finset.eq_univ_of_card _ (by omega)
        have hx : τ x ≠ x := mem_support.mp (hsupp_univ.symm ▸ Finset.mem_univ x)
        have hy : τ y ≠ y := mem_support.mp (hsupp_univ.symm ▸ Finset.mem_univ y)
        exact hc.sameCycle hx hy
    rw [hset, card_of_cycleType_singleton (by omega) (by omega), hα, Nat.choose_self, mul_one]

private noncomputable def fiberPermToFun {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N)))
    (σ : Perm (Fin N)) (hσP : cyclePartition σ = P)
    (B : P.parts) : Perm B.1 :=
  have hinv : ∀ x : Fin N, σ x ∈ B.1 ↔ x ∈ B.1 := by
    intro x
    have hx_same : σ.SameCycle x (σ x) := ⟨1, by simp⟩
    have hpart_σ : (cyclePartition σ).part (σ x) = (cyclePartition σ).part x :=
      ((cyclePartition_part_eq_iff σ x (σ x)).mp hx_same).symm
    have hpart : P.part (σ x) = P.part x := by
      rw [← hσP, hpart_σ]
    constructor
    · intro hσx
      have hpσx : P.part (σ x) = B.1 := P.part_eq_of_mem B.2 hσx
      rw [← hpσx, hpart]
      exact P.mem_part_self.2 (Finset.mem_univ _)
    · intro hx
      have hpx : P.part x = B.1 := P.part_eq_of_mem B.2 hx
      rw [← hpx, ← hpart]
      exact P.mem_part_self.2 (Finset.mem_univ _)
  σ.subtypePerm hinv

private lemma fiberPermToFun_mem {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N)))
    {σ : Perm (Fin N)} (hσP : cyclePartition σ = P) (B : P.parts) :
    fiberPermToFun P σ hσP B ∈ cyclicPermsFinset B.1 := by
  rw [mem_cyclicPermsFinset_iff]
  intro x y
  dsimp only [fiberPermToFun]
  rw [sameCycle_subtypePerm]
  have hx : P.part x.1 = B.1 := P.part_eq_of_mem B.2 x.2
  have hy : P.part y.1 = B.1 := P.part_eq_of_mem B.2 y.2
  rw [cyclePartition_part_eq_iff, hσP, hx, hy]

private lemma part_subtype_val_eq {N : ℕ} (P : Finpartition (Finset.univ : Finset (Fin N)))
    (f : ∀ B : P.parts, Perm B.1) {B₁ B₂ : P.parts} (hB : B₁ = B₂) (y : Fin N)
    (hy₁ : y ∈ B₁.1) (hy₂ : y ∈ B₂.1) :
    (f B₁ ⟨y, hy₁⟩).1 = (f B₂ ⟨y, hy₂⟩).1 := by
  subst hB
  rfl

private lemma fiberPerm_part_apply_eq {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N)))
    (f : ∀ B : P.parts, Perm B.1) {x y : Fin N} (hy : y ∈ P.part x) :
    (f ⟨P.part y, P.part_mem.2 (Finset.mem_univ y)⟩
      ⟨y, P.mem_part_self.2 (Finset.mem_univ y)⟩).1 =
    (f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ ⟨y, hy⟩).1 :=
  part_subtype_val_eq P f
    (Subtype.ext (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ x)) hy)) y _ hy

private lemma fiberPerm_part_symm_apply_eq {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N)))
    (f : ∀ B : P.parts, Perm B.1) {x y : Fin N} (hy : y ∈ P.part x) :
    ((f ⟨P.part y, P.part_mem.2 (Finset.mem_univ y)⟩).symm
      ⟨y, P.mem_part_self.2 (Finset.mem_univ y)⟩).1 =
    ((f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩).symm ⟨y, hy⟩).1 :=
  part_subtype_val_eq P (fun B ↦ (f B).symm)
    (Subtype.ext (P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ x)) hy)) y _ hy

private noncomputable def fiberPermInvPerm {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N)))
    (f : ∀ B : P.parts, Perm B.1) : Perm (Fin N) where
  toFun x :=
    (f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
      ⟨x, P.mem_part_self.2 (Finset.mem_univ x)⟩).1
  invFun x :=
    ((f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩).symm
      ⟨x, P.mem_part_self.2 (Finset.mem_univ x)⟩).1
  left_inv x := by
    dsimp only
    let y := f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
      ⟨x, P.mem_part_self.2 (Finset.mem_univ x)⟩
    rw [fiberPerm_part_symm_apply_eq P f y.2]
    exact congrArg Subtype.val ((f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩).symm_apply_apply _)
  right_inv x := by
    dsimp only
    let y := (f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩).symm
      ⟨x, P.mem_part_self.2 (Finset.mem_univ x)⟩
    rw [fiberPerm_part_apply_eq P f y.2]
    exact congrArg Subtype.val ((f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩).apply_symm_apply _)

private lemma cyclePartition_fiberPermInvPerm {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N)))
    (f : ∀ B : P.parts, Perm B.1) (hf : ∀ B : P.parts, IsCyclicPerm (f B)) :
    cyclePartition (fiberPermInvPerm P f) = P := by
  let σ := fiberPermInvPerm P f
  have hpart_σ : ∀ x, P.part (σ x) = P.part x := fun x ↦
    P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ x))
      (f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
        ⟨x, P.mem_part_self.2 (Finset.mem_univ x)⟩).2
  have hpart_symm : ∀ x, P.part (σ.symm x) = P.part x := fun x ↦
    P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ x))
      ((f ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩).symm
        ⟨x, P.mem_part_self.2 (Finset.mem_univ x)⟩).2
  refine Finpartition.ext (Finset.ext fun B ↦ ?_)
  have hpart_iff : ∀ x y : Fin N, y ∈ (cyclePartition σ).part x ↔ y ∈ P.part x := by
    intro x y
    rw [mem_cyclePartition_part_iff]
    constructor
    · rintro ⟨k, rfl⟩
      induction k using Int.induction_on with
      | zero => simp [P.mem_part_self.2 (Finset.mem_univ x)]
      | succ k ih =>
        rw [add_comm (k : ℤ) 1, zpow_one_add, Perm.mul_apply]
        have h1 : P.part ((σ ^ (k : ℤ)) x) = P.part x :=
          P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ x)) ih
        have h2 : P.part (σ ((σ ^ (k : ℤ)) x)) = P.part ((σ ^ (k : ℤ)) x) := hpart_σ _
        rw [← h1, ← h2]
        exact P.mem_part_self.2 (Finset.mem_univ _)
      | pred k ih =>
        rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, Perm.inv_def]
        have h1 : P.part ((σ ^ (-(k : ℤ))) x) = P.part x :=
          P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ x)) ih
        have h2 : P.part (σ.symm ((σ ^ (-(k : ℤ))) x)) = P.part ((σ ^ (-(k : ℤ))) x) :=
          hpart_symm _
        rw [← h1, ← h2]
        exact P.mem_part_self.2 (Finset.mem_univ _)
    · intro hy
      let B₀ : P.parts := ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
      obtain ⟨k, hk⟩ := hf B₀ ⟨x, P.mem_part_self.2 (Finset.mem_univ x)⟩ ⟨y, hy⟩
      refine ⟨k, ?_⟩
      have hpow : ∀ (m : ℤ) (z : B₀.1), ((σ ^ m) z.1) = ((f B₀ ^ m) z).1 := by
        intro m
        induction m using Int.induction_on with
        | zero => intro z; rfl
        | succ m ih =>
          intro z
          rw [add_comm (m : ℤ) 1, zpow_one_add, Perm.mul_apply, zpow_one_add, Perm.mul_apply, ih]
          have hz : ((f B₀ ^ (m : ℤ)) z).1 ∈ P.part x := ((f B₀ ^ (m : ℤ)) z).2
          exact fiberPerm_part_apply_eq P f hz
        | pred m ih =>
          intro z
          rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Perm.mul_apply, zpow_add, zpow_neg_one,
            Perm.mul_apply, Perm.inv_def, Perm.inv_def, ih]
          have hz : ((f B₀ ^ (-(m : ℤ))) z).1 ∈ P.part x := ((f B₀ ^ (-(m : ℤ))) z).2
          exact fiberPerm_part_symm_apply_eq P f hz
      simpa [hk] using hpow k ⟨x, P.mem_part_self.2 (Finset.mem_univ x)⟩
  constructor
  · intro hB
    obtain ⟨x, hx⟩ := (cyclePartition σ).nonempty_of_mem_parts hB
    have heq : (cyclePartition σ).part x = P.part x := Finset.ext (hpart_iff x)
    rw [← (cyclePartition σ).part_eq_of_mem hB hx, heq]
    exact P.part_mem.2 (Finset.mem_univ x)
  · intro hB
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    have heq : (cyclePartition σ).part x = P.part x := Finset.ext (hpart_iff x)
    rw [← P.part_eq_of_mem hB hx, ← heq]
    exact (cyclePartition σ).part_mem.2 (Finset.mem_univ x)

private lemma card_fiber_cyclePartition {N : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin N))) :
    (Finset.univ.filter fun σ : Perm (Fin N) ↦ cyclePartition σ = P).card =
      ∏ B ∈ P.parts, (cyclicPermsFinset B).card := by
  classical
  rw [← Finset.prod_coe_sort P.parts, ← Fintype.card_piFinset]
  refine Finset.card_bij
    (fun σ hσ ↦ fiberPermToFun P σ (Finset.mem_filter.mp hσ).2)
    (fun σ hσ ↦ Fintype.mem_piFinset.mpr fun B ↦
      fiberPermToFun_mem P (Finset.mem_filter.mp hσ).2 B)
    (fun σ₁ hσ₁ σ₂ hσ₂ hsub ↦ ?_) (fun f hf ↦ ?_)
  · ext x
    have h1 := congrArg (fun g : ∀ B : P.parts, Perm B.1 ↦
      (g ⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩
        ⟨x, P.mem_part_self.2 (Finset.mem_univ x)⟩).1) hsub
    exact congrArg Fin.val (by simpa [fiberPermToFun] using h1)
  · have hf' : ∀ B : P.parts, IsCyclicPerm (f B) := fun B ↦
      mem_cyclicPermsFinset_iff.mp (Fintype.mem_piFinset.mp hf B)
    refine ⟨fiberPermInvPerm P f,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, cyclePartition_fiberPermInvPerm P f hf'⟩, ?_⟩
    funext B
    ext ⟨x, hx⟩
    have hB : (⟨P.part x, P.part_mem.2 (Finset.mem_univ x)⟩ : P.parts) = B :=
      Subtype.ext (P.part_eq_of_mem B.2 hx)
    exact congrArg Fin.val (part_subtype_val_eq P f hB x _ hx)

private lemma card_permsWithCycleLengthsIn_eq_sum_finpartition (M : Set ℕ) (N : ℕ) :
    (permsWithCycleLengthsIn M N).card =
      ∑ P : Finpartition (Finset.univ : Finset (Fin N)),
        ∏ B ∈ P.parts,
          @ite _ (B.card ∈ M ∧ 0 < B.card) (Classical.propDecidable _)
            ((B.card - 1).factorial) 0 := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := cyclePartition) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  by_cases hP : ∀ B ∈ P.parts, B.card ∈ M ∧ 0 < B.card
  · have hfib : ((permsWithCycleLengthsIn M N).filter fun σ ↦ cyclePartition σ = P) =
        Finset.univ.filter fun σ : Perm (Fin N) ↦ cyclePartition σ = P := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact mem_permsWithCycleLengthsIn_iff_cyclePartition.mpr hP
    rw [hfib, card_fiber_cyclePartition]
    refine Finset.prod_congr rfl fun B hB ↦ ?_
    rw [ite_eq_left (hP B hB)]
    exact card_cyclicPermsFinset_of_card_eq (hP B hB).2 (Fintype.card_coe B)
  · have hemp : ((permsWithCycleLengthsIn M N).filter fun σ ↦ cyclePartition σ = P) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      obtain ⟨hσM, rfl⟩ := Finset.mem_filter.mp hσ
      exact hP (mem_permsWithCycleLengthsIn_iff_cyclePartition.mp hσM)
    rw [hemp, Finset.card_empty]
    push Not at hP
    obtain ⟨B, hB, hBn⟩ := hP
    symm
    exact Finset.prod_eq_zero hB (ite_eq_right fun h : B.card ∈ M ∧ 0 < B.card ↦ by
      have := hBn h.1
      omega)

/-- **Bóna's Theorem 4.34 (Eq. (19))**: For any set `M : Set ℕ` with `0 ∉ M`, the
exponential generating function of permutations of `Fin N` whose cycle lengths all lie in `M`
equals $\exp(\sum_{k \in M} X^k / k)$. -/
theorem egf_card_permsWithCycleLengthsIn (M : Set ℕ) (hM : 0 ∉ M) :
    PowerSeries.egf (fun N ↦ ((permsWithCycleLengthsIn M N).card : ℚ)) =
      (PowerSeries.exp ℚ).subst (bonaCycleLengthEgf M) := by
  have hexp : PowerSeries.exp ℚ = PowerSeries.egf (fun _ ↦ (1 : ℚ)) :=
    PowerSeries.ext fun n ↦ by simp
  let f : ℕ → ℚ := fun k ↦
    @ite _ (k ∈ M ∧ 0 < k) (Classical.propDecidable _) (((k - 1).factorial : ℚ)) 0
  have hf0 : f 0 = 0 := by
    have : ¬ (0 ∈ M ∧ 0 < 0) := fun h ↦ hM h.1
    dsimp only [f]
    rw [ite_eq_right this]
  refine PowerSeries.ext fun N ↦ ?_
  have hcomp := PowerSeries.factorial_mul_coeff_egf_subst_egf (fun _ ↦ (1 : ℚ)) hf0 N
  rw [← hexp, ← bonaCycleLengthEgf_def] at hcomp
  have hcard : ((permsWithCycleLengthsIn M N).card : ℚ) =
      (N.factorial : ℚ) * coeff N ((PowerSeries.exp ℚ).subst (bonaCycleLengthEgf M)) := by
    rw [hcomp, card_permsWithCycleLengthsIn_eq_sum_finpartition]
    push_cast
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [one_mul]
  rw [coeff_egf, hcard, ← mul_assoc, Algebra.algebraMap_self, RingHom.id_apply]
  have hNf : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  field_simp

end BonaTheorem

/-! ### Specialization to Cycle Lengths $\ge 3$ ($g_{\ge 3}(N)$) -/

section CycleLengthsGeThree

/-- The finite set of permutations of `Fin N` all of whose cycle lengths are at least $3$
(i.e., fixed-point-free permutations without $2$-cycles). -/
noncomputable def permsCycleLengthsGeThree (N : ℕ) : Finset (Perm (Fin N)) :=
  permsWithCycleLengthsIn {k | 3 ≤ k} N

theorem permsCycleLengthsGeThree_def (N : ℕ) :
    permsCycleLengthsGeThree N = permsWithCycleLengthsIn {k | 3 ≤ k} N := by
  unfold permsCycleLengthsGeThree; rfl

@[simp]
theorem mem_permsCycleLengthsGeThree_iff {N : ℕ} {σ : Perm (Fin N)} :
    σ ∈ permsCycleLengthsGeThree N ↔
      σ ∈ derangements (Fin N) ∧ ∀ c ∈ σ.cycleType, 3 ≤ c := by
  rw [permsCycleLengthsGeThree_def, mem_permsWithCycleLengthsIn_iff]
  simp only [Set.mem_ofPred_eq, Nat.not_ofNat_le_one, imp_false, and_comm]
  rfl

/-- Fixed-point-free permutations with all cycle lengths $\ge 3$ coincide with $P_N^0$. -/
theorem permsCycleLengthsGeThree_eq_exactTwoCycleDerangements_zero (N : ℕ) :
    permsCycleLengthsGeThree N = exactTwoCycleDerangements N 0 := by
  ext σ
  rw [mem_permsCycleLengthsGeThree_iff, mem_exactTwoCycleDerangements_iff, Multiset.count_eq_zero]
  refine and_congr_right fun _ ↦ ⟨fun h h2 ↦ by have := h 2 h2; omega, fun h c hc ↦ ?_⟩
  have hc2 := two_le_of_mem_cycleType hc
  have hcne : c ≠ 2 := fun hce ↦ h (hce ▸ hc)
  omega

private lemma coeff_bonaCycleLengthEgf_ge_three (k : ℕ) :
    coeff k (bonaCycleLengthEgf {k | 3 ≤ k}) = if 3 ≤ k then (1 : ℚ) / (k : ℚ) else 0 := by
  rw [coeff_bonaCycleLengthEgf]
  by_cases hk : 3 ≤ k
  · have hk' : k ∈ ({k | 3 ≤ k} : Set ℕ) ∧ 0 < k := ⟨hk, by omega⟩
    rw [ite_eq_left hk', ite_eq_left hk]
  · have hk' : ¬ (k ∈ ({k | 3 ≤ k} : Set ℕ) ∧ 0 < k) := fun h ↦ hk h.1
    rw [ite_eq_right hk', ite_eq_right hk]

private lemma one_sub_X_mul_derivative_bonaCycleLengthEgf_ge_three :
    (1 - (X : PowerSeries ℚ)) * d⁄dX (bonaCycleLengthEgf {k | 3 ≤ k}) = X ^ 2 := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sub_mul, one_mul, map_sub, coeff_derivative, coeff_bonaCycleLengthEgf_ge_three, coeff_X_pow]
  rcases n with _ | _ | _ | m
  · rw [coeff_zero_X_mul]
    simp
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_bonaCycleLengthEgf_ge_three]
    simp
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_bonaCycleLengthEgf_ge_three]
    simp
    norm_num
  · rw [coeff_succ_X_mul, coeff_derivative, coeff_bonaCycleLengthEgf_ge_three]
    simp only [show 3 ≤ m + 3 + 1 by omega, ↓reduceIte, show 3 ≤ m + 2 + 1 by omega]
    have h1 : ((m + 3 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((m + 2 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma derivative_rescale_exp (a : ℚ) :
    d⁄dX (PowerSeries.rescale a (PowerSeries.exp ℚ)) =
      C a * PowerSeries.rescale a (PowerSeries.exp ℚ) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [coeff_derivative, coeff_rescale, coeff_exp, coeff_C_mul, coeff_rescale, coeff_exp,
    Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add_one, pow_succ]
  have hn1 : (n : ℚ) + 1 ≠ 0 := by positivity
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp

/-- Closed-form exponential generating function identity
$(1 - X) G_{\ge 3}(X) = e^{-X} e^{-X^2 / 2}$ (`arXiv:2003.06269v1`, Section III.C). -/
theorem egf_card_permsCycleLengthsGeThree :
    (1 - PowerSeries.X) * PowerSeries.egf (fun N ↦ ((permsCycleLengthsGeThree N).card : ℚ)) =
      PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) *
        (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2) := by
  have hegf : PowerSeries.egf (fun N ↦ ((permsCycleLengthsGeThree N).card : ℚ)) =
      (PowerSeries.exp ℚ).subst (bonaCycleLengthEgf {k | 3 ≤ k}) := by
    have h := egf_card_permsWithCycleLengthsIn {k | 3 ≤ k} (by decide)
    simpa only [permsCycleLengthsGeThree_def] using h
  rw [hegf]
  set F : PowerSeries ℚ := bonaCycleLengthEgf {k | 3 ≤ k}
  set E₁ : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)
  set E₂ : PowerSeries ℚ :=
    (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2)
  have hF0 : constantCoeff F = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_bonaCycleLengthEgf_ge_three]
    simp
  have hFs : HasSubst F := .of_constantCoeff_zero' hF0
  have hX2s : HasSubst (PowerSeries.X ^ 2 : PowerSeries ℚ) :=
    .of_constantCoeff_zero' (by simp)
  have hLHS_ode :
      (1 - (X : PowerSeries ℚ)) *
          d⁄dX ((1 - (X : PowerSeries ℚ)) * (PowerSeries.exp ℚ).subst F) =
        ((X : PowerSeries ℚ) ^ 2 - 1) *
          ((1 - (X : PowerSeries ℚ)) * (PowerSeries.exp ℚ).subst F) := by
    rw [Derivation.leibniz, map_sub, derivative_one, derivative_X, zero_sub, derivative_subst hFs,
      derivative_exp, smul_eq_mul, smul_eq_mul]
    have hmul :
        (1 - (X : PowerSeries ℚ)) *
            ((1 - (X : PowerSeries ℚ)) * ((PowerSeries.exp ℚ).subst F * d⁄dX F) +
              (PowerSeries.exp ℚ).subst F * (-1)) =
          (PowerSeries.exp ℚ).subst F *
            (((1 - (X : PowerSeries ℚ)) * d⁄dX F) * (1 - (X : PowerSeries ℚ)) -
              (1 - (X : PowerSeries ℚ))) := by ring
    rw [hmul, one_sub_X_mul_derivative_bonaCycleLengthEgf_ge_three]
    ring
  have hRHS_ode :
      (1 - (X : PowerSeries ℚ)) * d⁄dX (E₁ * E₂) = ((X : PowerSeries ℚ) ^ 2 - 1) * (E₁ * E₂) := by
    have hE₁ : d⁄dX E₁ = -E₁ := by
      dsimp only [E₁]
      rw [derivative_rescale_exp, map_neg, map_one, neg_one_mul]
    have hE₂ : d⁄dX E₂ = -((X : PowerSeries ℚ) * E₂) := by
      dsimp only [E₂]
      rw [derivative_subst hX2s, derivative_rescale_exp, subst_mul hX2s, subst_C,
        derivative_pow, show 2 - 1 = 1 from rfl, derivative_X]
      have h2 : ((2 : ℕ) : PowerSeries ℚ) = 2 := by norm_num
      have hc : C (-1 / 2 : ℚ) * (2 : PowerSeries ℚ) = -1 := by
        rw [← map_ofNat C 2, ← map_mul]
        norm_num
      calc
        C (-1 / 2 : ℚ) *
            (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (X ^ 2) *
            (((2 : ℕ) : PowerSeries ℚ) * (X : PowerSeries ℚ) ^ 1 * 1)
          = (C (-1 / 2 : ℚ) * (2 : PowerSeries ℚ)) *
              ((X : PowerSeries ℚ) *
                (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (X ^ 2)) := by
            rw [h2]; ring
        _ = -((X : PowerSeries ℚ) *
              (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (X ^ 2)) := by
            rw [hc]; ring
    rw [Derivation.leibniz, hE₁, hE₂, smul_eq_mul, smul_eq_mul]
    ring
  refine PowerSeries.eq_of_mul_derivative_eq_linear (U := 1 - X) (P := X ^ 2 - 1) (R := 0)
    (by simp) ?_ (by rw [add_zero]; exact hLHS_ode) (by rw [add_zero]; exact hRHS_ode)
  have hE₁0 : constantCoeff E₁ = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [E₁]
  have hE₂0 : constantCoeff E₂ = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    dsimp only [E₂]
    rw [coeff_subst_eq_sum_range _ (by simp) 0]
    simp
  rw [map_mul, map_sub, map_one, constantCoeff_X, sub_zero, one_mul, constantCoeff_eq,
    constantCoeff_subst_of_constantCoeff_zero (by simpa [constantCoeff_eq] using hF0),
    constantCoeff_exp, map_one, map_mul, hE₁0, hE₂0, mul_one]

private lemma coeff_rescale_neg_half_exp_subst_X_sq (j : ℕ) :
    coeff j ((PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2)) =
      if Even j then
        (-1 : ℚ) ^ (j / 2) / (((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
      else 0 := by
  rw [coeff_subst_eq_sum_range _ (by simp) j]
  have hterm : ∀ r ∈ Finset.range (j + 1),
      coeff r (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)) •
        coeff j ((PowerSeries.X ^ 2 : PowerSeries ℚ) ^ r) =
        if 2 * r = j then
          (-1 : ℚ) ^ r / ((r.factorial : ℚ) * (2 : ℚ) ^ r)
        else 0 := by
    intro r _
    rw [← pow_mul, coeff_X_pow, smul_eq_mul]
    by_cases hr : 2 * r = j
    · subst hr
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one, coeff_rescale, coeff_exp,
        Algebra.algebraMap_self, RingHom.id_apply]
      have h2 : (2 : ℚ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
      have hrf : (r.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      rw [div_pow]
      field_simp
    · have hr' : j ≠ 2 * r := Ne.symm hr
      rw [ite_eq_right hr', ite_eq_right hr, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  rcases Nat.even_or_odd j with hj | hj
  · rw [ite_eq_left hj, Finset.sum_eq_single (j / 2)]
    · have h2j : 2 * (j / 2) = j := Nat.two_mul_div_two_of_even hj
      rw [ite_eq_left h2j]
    · intro r _ hrne
      refine ite_eq_right fun h2r ↦ hrne ?_
      omega
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hj)]
    refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun h2r ↦ ?_
    obtain ⟨m, rfl⟩ := hj
    omega

/-- Double-sum expansion for $g_{\ge 3}(N)$ (`arXiv:2003.06269v1`, Eq. (23)). -/
theorem card_permsCycleLengthsGeThree_eq_double_sum (N : ℕ) :
    ((permsCycleLengthsGeThree N).card : ℚ) =
      (N.factorial : ℚ) *
        ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
          if Even j then
            (-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (j / 2) /
              (((k - j).factorial : ℚ) * ((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
          else 0 := by
  set G : PowerSeries ℚ := PowerSeries.egf (fun n ↦ ((permsCycleLengthsGeThree n).card : ℚ))
  set R : PowerSeries ℚ := PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) *
    (PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2)
  have hGR : (1 - X) * G = R := egf_card_permsCycleLengthsGeThree
  have hcoeffR : ∀ k : ℕ, coeff k R =
      ∑ j ∈ Finset.range (k + 1),
        if Even j then
          (-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (j / 2) /
            (((k - j).factorial : ℚ) * ((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
        else 0 := by
    intro k
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ coeff a (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) *
        coeff b ((PowerSeries.rescale (-1 / 2 : ℚ) (PowerSeries.exp ℚ)).subst (PowerSeries.X ^ 2)))
      k, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.succ_sub_one, Nat.sub_sub_self hjk, coeff_rescale, coeff_exp, Algebra.algebraMap_self,
      RingHom.id_apply, coeff_rescale_neg_half_exp_subst_X_sq]
    split_ifs <;> ring
  have hsum : ∀ n : ℕ, coeff n G = ∑ k ∈ Finset.range (n + 1), coeff k R := by
    intro n
    induction n with
    | zero =>
      have h0 := congrArg (coeff 0) hGR
      rw [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero] at h0
      simpa using h0
    | succ m ih =>
      have hm := congrArg (coeff (m + 1)) hGR
      rw [sub_mul, one_mul, map_sub, coeff_succ_X_mul] at hm
      rw [Finset.sum_range_succ, ← ih]
      linarith
  have hN := hsum N
  rw [coeff_egf, Algebra.algebraMap_self, RingHom.id_apply] at hN
  have hNf : (N.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  calc
    ((permsCycleLengthsGeThree N).card : ℚ)
      = (N.factorial : ℚ) *
          ((1 / (N.factorial : ℚ)) * ((permsCycleLengthsGeThree N).card : ℚ)) := by
            field_simp
    _ = (N.factorial : ℚ) * ∑ k ∈ Finset.range (N + 1), coeff k R := by rw [hN]
    _ = (N.factorial : ℚ) *
          ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (k + 1),
            if Even j then
              (-1 : ℚ) ^ (k - j) * (-1 : ℚ) ^ (j / 2) /
                (((k - j).factorial : ℚ) * ((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
            else 0 := by
          simp_rw [hcoeffR]

/-- Contracted-sum formula for $g_{\ge 3}(N)$ (`arXiv:2003.06269v1`, Eq. (24)). -/
theorem card_permsCycleLengthsGeThree_eq_contracted_sum (N : ℕ) :
    ((permsCycleLengthsGeThree N).card : ℚ) =
      (N.factorial : ℚ) *
        ∑ k ∈ Finset.range (N + 1), (-1 : ℚ) ^ k *
          ∑ j ∈ Finset.range (k / 2 + 1),
            (-1 : ℚ) ^ j / (((k - 2 * j).factorial : ℚ) * (j.factorial : ℚ) * (2 : ℚ) ^ j) := by
  rw [card_permsCycleLengthsGeThree_eq_double_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine (Finset.sum_bij (s := Finset.range (k / 2 + 1))
    (t := (Finset.range (k + 1)).filter Even) (fun j _ ↦ 2 * j)
    (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ by omega) (fun m hm ↦ ?_) (fun j hj ↦ ?_)).symm
  · rw [Finset.mem_filter, Finset.mem_range]
    rw [Finset.mem_range] at hj
    exact ⟨by omega, even_two.mul_right j⟩
  · rw [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨j, rfl⟩ := hm.2
    exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩
  · have hjle : 2 * j ≤ k := by
      rw [Finset.mem_range] at hj
      omega
    have hpow : (-1 : ℚ) ^ (k - 2 * j) = (-1 : ℚ) ^ k := by
      have hk_eq : k = (k - 2 * j) + 2 * j := by omega
      conv_rhs => rw [hk_eq, pow_add, pow_mul]
      norm_num
    simp only [Nat.mul_div_cancel_left j (by decide : 0 < 2), hpow]
    ring

/-- Subtraction formula $|P_N| = |F_N| - g_{\ge 3}(N)$ (`arXiv:2003.06269v1`, Eq. (25)). -/
theorem card_twoCycleDerangements_eq_numDerangements_sub (N : ℕ) :
    (twoCycleDerangements N).card =
      numDerangements N - (permsCycleLengthsGeThree N).card := by
  rw [permsCycleLengthsGeThree_eq_exactTwoCycleDerangements_zero,
    card_twoCycleDerangements_eq_sub_zero]

end CycleLengthsGeThree

/-! ### Section IV: Fixed-Point-Free Permutations with Exactly $k$ $2$-Cycles -/

section ExactTwoCycles

private lemma exists_apply_apply_eq_self_of_two_mem_cycleType {α : Type*} [Fintype α]
    [DecidableEq α] {τ : Perm α} (h2 : 2 ∈ τ.cycleType) :
    ∃ x : α, τ (τ x) = x := by
  obtain ⟨g, r, rfl, hdisj, hg, hsupp⟩ := mem_cycleType_iff.mp h2
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < g.support.card)
  have hg2 : g ^ 2 = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, hg.orderOf, hsupp]
  have hgx : g x ≠ x := mem_support.mp hx
  have hggx : g (g x) ≠ g x := fun h ↦ hgx (g.injective h)
  have hr_fix : r x = x := (hdisj x).resolve_left hgx
  have hrgx_fix : r (g x) = g x := (hdisj (g x)).resolve_left hggx
  refine ⟨x, ?_⟩
  rw [Perm.mul_apply, Perm.mul_apply, hr_fix, hrgx_fix]
  simpa [sq, Perm.mul_apply] using DFunLike.congr_fun hg2 x

private noncomputable def twoCycleSupport {N : ℕ} (σ : Perm (Fin N)) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter fun x ↦ σ x ≠ x ∧ σ (σ x) = x

private lemma mem_twoCycleSupport_iff {N : ℕ} {σ : Perm (Fin N)} {x : Fin N} :
    x ∈ twoCycleSupport σ ↔ σ x ≠ x ∧ σ (σ x) = x := by
  classical
  rw [twoCycleSupport, Finset.mem_filter]
  simp

private lemma twoCycleSupport_invariant {N : ℕ} (σ : Perm (Fin N)) (x : Fin N) :
    σ x ∈ twoCycleSupport σ ↔ x ∈ twoCycleSupport σ := by
  simp only [mem_twoCycleSupport_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hx2 : σ (σ x) = x := σ.injective h2
    exact ⟨fun hx ↦ h1 (congrArg σ hx), hx2⟩
  · rintro ⟨hx1, hx2⟩
    refine ⟨?_, congrArg σ hx2⟩
    rw [hx2]
    exact hx1.symm

private lemma card_twoCycleSupport_of_mem_derangements {N : ℕ} {σ : Perm (Fin N)}
    (hder : σ ∈ derangements (Fin N)) :
    (twoCycleSupport σ).card = 2 * σ.cycleType.count 2 := by
  classical
  have hinv := twoCycleSupport_invariant σ
  let τ₁ : Perm (twoCycleSupport σ) := σ.subtypePerm hinv
  let τ₂ : Perm {x : Fin N // x ∉ twoCycleSupport σ} :=
    σ.subtypePerm fun x ↦ not_congr (hinv x)
  have hct : σ.fullCycleType = τ₁.fullCycleType + τ₂.fullCycleType := by
    convert fullCycleType_eq_add_subtypePerm σ (fun x ↦ x ∈ twoCycleSupport σ) hinv
  have hder₁ : τ₁ ∈ derangements (twoCycleSupport σ) := fun x hx ↦
    (mem_twoCycleSupport_iff.mp x.2).1 (congrArg Subtype.val hx)
  have hsq₁ : τ₁ ^ 2 = 1 := by
    ext x : 1
    simpa [sq, Perm.mul_apply, τ₁] using Subtype.ext (mem_twoCycleSupport_iff.mp x.2).2
  have hct₁ : τ₁.cycleType = Multiset.replicate τ₁.cycleType.card 2 :=
    cycleType_of_pow_prime_eq_one hsq₁
  have hsum₁ : τ₁.cycleType.sum = (twoCycleSupport σ).card := by
    simpa using (mem_derangements_iff_sum_cycleType_eq_card.mp hder₁)
  have h2_not_τ₂ : 2 ∉ τ₂.cycleType := by
    intro h2
    obtain ⟨x, hsq⟩ := exists_apply_apply_eq_self_of_two_mem_cycleType h2
    exact x.2 (mem_twoCycleSupport_iff.mpr ⟨hder x.1, congrArg Subtype.val hsq⟩)
  have hcnt : σ.cycleType.count 2 = τ₁.cycleType.card := by
    have h2ne : (2 : ℕ) ≠ 1 := by decide
    have h1 := count_fullCycleType_of_ne_one τ₁ h2ne
    have h2 := count_fullCycleType_of_ne_one τ₂ h2ne
    rw [← count_fullCycleType_of_ne_one σ h2ne, hct, Multiset.count_add, h1, h2,
      Multiset.count_eq_zero_of_notMem h2_not_τ₂, add_zero, hct₁, Multiset.count_replicate_self,
      Multiset.card_replicate]
  rw [hct₁, Multiset.sum_replicate, smul_eq_mul] at hsum₁
  omega

private noncomputable def fixedPointFreeInvolutions {N : ℕ} (S : Finset (Fin N)) :
    Finset (Perm S) := by
  classical
  exact Finset.univ.filter fun τ ↦ ∀ x : S, τ x ≠ x ∧ τ (τ x) = x

private noncomputable def fixedPointFreeInvolutionsOn (M : ℕ) : Finset (Perm (Fin M)) := by
  classical
  exact Finset.univ.filter fun τ ↦ ∀ x : Fin M, τ x ≠ x ∧ τ (τ x) = x

private noncomputable def noOneOrTwoCyclePerms {N : ℕ} (T : Finset (Fin N)) :
    Finset (Perm T) := by
  classical
  exact Finset.univ.filter fun τ ↦ ∀ x : T, τ x ≠ x ∧ τ (τ x) ≠ x

private lemma card_noOneOrTwoCyclePerms_eq {N : ℕ} (T : Finset (Fin N)) :
    (noOneOrTwoCyclePerms T).card = (permsCycleLengthsGeThree T.card).card := by
  classical
  let e : T ≃ Fin T.card := Fintype.equivFinOfCardEq (Fintype.card_coe T)
  refine Finset.card_bij (fun τ _ ↦ e.permCongr τ) (fun τ hτ ↦ ?_)
    (fun _ _ _ _ h ↦ e.permCongr.injective h) (fun σ hσ ↦ ?_)
  · rw [noOneOrTwoCyclePerms, Finset.mem_filter] at hτ
    rw [mem_permsCycleLengthsGeThree_iff]
    refine ⟨fun x hx ↦ ?_, fun c hc ↦ ?_⟩
    · have h1 := (hτ.2 (e.symm x)).1
      exact h1 (e.injective (by simpa [Equiv.permCongr_apply] using hx))
    · have hc2 := two_le_of_mem_cycleType hc
      have hcne : c ≠ 2 := by
        rintro rfl
        obtain ⟨x, hsq⟩ := exists_apply_apply_eq_self_of_two_mem_cycleType hc
        have h2 := (hτ.2 (e.symm x)).2
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hsq
        exact h2 (e.injective (by simpa using hsq))
      omega
  · rw [mem_permsCycleLengthsGeThree_iff] at hσ
    refine ⟨e.symm.permCongr σ, ?_, by ext x; simp⟩
    rw [noOneOrTwoCyclePerms, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun x ↦ ⟨fun hx ↦ ?_, fun hxx ↦ ?_⟩⟩
    · simp only [Equiv.permCongr_apply, Equiv.symm_symm] at hx
      exact hσ.1 (e x) (e.symm.injective (by simpa using hx))
    · simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply] at hxx
      have hsq : σ (σ (e x)) = e x := e.symm.injective (by simpa using hxx)
      have hne1 : σ (e x) ≠ e x := hσ.1 (e x)
      have hsupp2 : 2 ≤ (twoCycleSupport σ).card := by
        refine Finset.one_lt_card.mpr ⟨e x, mem_twoCycleSupport_iff.mpr ⟨hne1, hsq⟩,
          σ (e x), mem_twoCycleSupport_iff.mpr ⟨by rw [hsq]; exact hne1.symm, congrArg σ hsq⟩,
          hne1.symm⟩
      have hcnt := card_twoCycleSupport_of_mem_derangements hσ.1
      have hmem2 : 2 ∈ σ.cycleType := Multiset.count_pos.mp (by omega)
      have h3 := hσ.2 2 hmem2
      omega

private lemma card_fixedPointFreeInvolutions_eq_on {N M : ℕ} {S : Finset (Fin N)}
    (hSM : S.card = M) :
    (fixedPointFreeInvolutions S).card = (fixedPointFreeInvolutionsOn M).card := by
  classical
  let e : S ≃ Fin M := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hSM])
  refine Finset.card_bij (fun ρ _ ↦ e.permCongr ρ)
    (fun ρ hρ ↦ by
      rw [fixedPointFreeInvolutions, Finset.mem_filter] at hρ
      rw [fixedPointFreeInvolutionsOn, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
      · exact (hρ.2 (e.symm x)).1 (e.injective (by simpa [Equiv.permCongr_apply] using hx))
      · simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        exact (congrArg e (hρ.2 (e.symm x)).2).trans (e.apply_symm_apply x))
    (fun _ _ _ _ h ↦ e.permCongr.injective h)
    (fun ρ hρ ↦ ⟨e.symm.permCongr ρ, by
      rw [fixedPointFreeInvolutionsOn, Finset.mem_filter] at hρ
      rw [fixedPointFreeInvolutions, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
      · simp only [Equiv.permCongr_apply, Equiv.symm_symm] at hx
        exact (hρ.2 (e x)).1 (e.symm.injective (by simpa using hx))
      · simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
        exact (congrArg e.symm (hρ.2 (e x)).2).trans (e.symm_apply_apply x), by ext x; simp⟩)

private lemma card_fixedPointFreeInvolutionsOn_fiber {k : ℕ} {y : Fin (2 * (k + 1))}
    (hy0 : y ≠ 0) :
    ((fixedPointFreeInvolutionsOn (2 * (k + 1))).filter fun τ ↦ τ 0 = y).card =
      (fixedPointFreeInvolutions ((Finset.univ.erase 0).erase y)).card := by
  classical
  let R : Finset (Fin (2 * (k + 1))) := (Finset.univ.erase 0).erase y
  refine Finset.card_bij
    (fun τ hτ ↦ τ.subtypePerm fun x ↦ by
      have hτI := (Finset.mem_filter.mp hτ).1
      have hτ0 := (Finset.mem_filter.mp hτ).2
      have hτinv := (Finset.mem_filter.mp hτI).2
      have hτy : τ y = 0 := by rw [← hτ0]; exact (hτinv 0).2
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 ((congrArg τ h).trans hτy),
          fun h ↦ h1 ((congrArg τ h).trans hτ0)⟩,
        fun ⟨hxy, hx0⟩ ↦ ⟨fun h ↦ hx0 (((hτinv x).2.symm.trans (congrArg τ h)).trans hτy),
          fun h ↦ hxy (((hτinv x).2.symm.trans (congrArg τ h)).trans hτ0)⟩⟩)
    (fun τ hτ ↦ ?_) (fun τ₁ hτ₁ τ₂ hτ₂ hsub ↦ ?_) (fun ρ hρ ↦ ?_)
  · rw [fixedPointFreeInvolutions, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun x ↦ ?_⟩
    have hτinv := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2 x.1
    exact ⟨fun h ↦ hτinv.1 (congrArg Subtype.val h), Subtype.ext hτinv.2⟩
  · ext x
    by_cases hx0 : x = 0
    · subst hx0
      rw [(Finset.mem_filter.mp hτ₁).2, (Finset.mem_filter.mp hτ₂).2]
    · by_cases hxy : x = y
      · subst hxy
        have h1 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hτ₁).1).2 0).2
        have h2 := ((Finset.mem_filter.mp (Finset.mem_filter.mp hτ₂).1).2 0).2
        rw [(Finset.mem_filter.mp hτ₁).2] at h1
        rw [(Finset.mem_filter.mp hτ₂).2] at h2
        rw [h1, h2]
      · have hxR : x ∈ R :=
          Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩
        have hval := congrArg Subtype.val (DFunLike.congr_fun hsub ⟨x, hxR⟩)
        rw [Perm.subtypePerm_apply, Perm.subtypePerm_apply] at hval
        exact congrArg Fin.val hval
  · let toF : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) := fun x ↦
      if hx0 : x = 0 then y
      else if hxy : x = y then 0
      else (ρ ⟨x, Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩⟩).1
    have hinv : ∀ x, toF (toF x) = x := by
      intro x
      by_cases hx0 : x = 0
      · subst hx0
        simp [toF, hy0]
      · by_cases hxy : x = y
        · subst hxy
          simp [toF]
        · have hxR : x ∈ R :=
            Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩
          have hmem := (ρ ⟨x, hxR⟩).2
          have hy' : (ρ ⟨x, hxR⟩).1 ≠ y := (Finset.mem_erase.mp hmem).1
          have h0' : (ρ ⟨x, hxR⟩).1 ≠ 0 :=
            (Finset.mem_erase.mp (Finset.mem_erase.mp hmem).2).1
          have hρinv := (Finset.mem_filter.mp hρ).2 ⟨x, hxR⟩
          simp [toF, hx0, hxy, hy', h0', congrArg Subtype.val hρinv.2]
    let τ : Perm (Fin (2 * (k + 1))) :=
      { toFun := toF, invFun := toF, left_inv := hinv, right_inv := hinv }
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun x ↦ ⟨?_, hinv x⟩⟩, by simp [τ, toF]⟩, ?_⟩
    · change toF x ≠ x
      by_cases hx0 : x = 0
      · subst hx0
        simp only [toF, dite_eq_left]
        exact hy0
      · by_cases hxy : x = y
        · subst hxy
          simp only [toF, dite_eq_right hx0, dite_eq_left]
          exact hy0.symm
        · have hxR : x ∈ R :=
            Finset.mem_erase.mpr ⟨hxy, Finset.mem_erase.mpr ⟨hx0, Finset.mem_univ x⟩⟩
          have hρ1 := ((Finset.mem_filter.mp hρ).2 ⟨x, hxR⟩).1
          simp only [toF, dite_eq_right hx0, dite_eq_right hxy]
          exact fun h ↦ hρ1 (Subtype.ext h)
    · ext ⟨x, hxR⟩
      have hxy : x ≠ y := (Finset.mem_erase.mp hxR).1
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1
      refine congrArg Fin.val ?_
      change toF x = (ρ ⟨x, hxR⟩).1
      simp [toF, hx0, hxy]

private lemma card_fixedPointFreeInvolutionsOn_mul (k : ℕ) :
    (fixedPointFreeInvolutionsOn (2 * k)).card *
      (2 ^ k * k.factorial) = (2 * k).factorial := by
  classical
  induction k with
  | zero =>
    have huniv : fixedPointFreeInvolutionsOn 0 = Finset.univ := by
      ext τ
      simp only [fixedPointFreeInvolutionsOn, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      intro x
      exact Fin.elim0 x
    rw [huniv, Finset.card_univ, Fintype.card_perm]
    simp
  | succ k ih =>
    let I := fixedPointFreeInvolutionsOn (2 * (k + 1))
    let Y := (Finset.univ : Finset (Fin (2 * (k + 1)))).erase 0
    have hcardY : Y.card = 2 * k + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]
      omega
    have hfib : I.card = ∑ y ∈ Y, (I.filter fun τ ↦ τ 0 = y).card := by
      refine Finset.card_eq_sum_card_fiberwise fun τ hτ ↦ ?_
      have hτ' : τ ∈ fixedPointFreeInvolutionsOn (2 * (k + 1)) := Finset.mem_coe.mp hτ
      rw [fixedPointFreeInvolutionsOn, Finset.mem_filter] at hτ'
      dsimp only [Y]
      rw [Finset.mem_coe, Finset.mem_erase]
      exact ⟨(hτ'.2 0).1, Finset.mem_univ _⟩
    have hconst : ∀ y ∈ Y, (I.filter fun τ ↦ τ 0 = y).card =
        (fixedPointFreeInvolutionsOn (2 * k)).card := by
      intro y hy
      have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
      have hcardR : ((Finset.univ.erase 0).erase y).card = 2 * k := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy0, Finset.mem_univ y⟩), hcardY]
        omega
      rw [card_fixedPointFreeInvolutionsOn_fiber hy0, card_fixedPointFreeInvolutions_eq_on hcardR]
    rw [hfib, Finset.sum_congr rfl hconst, Finset.sum_const, hcardY, smul_eq_mul]
    have hfac1 : (2 * (k + 1)).factorial = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h2k, Nat.factorial_succ, Nat.factorial_succ]
      ring
    calc
      ((2 * k + 1) * (fixedPointFreeInvolutionsOn (2 * k)).card) *
          (2 ^ (k + 1) * (k + 1).factorial)
        = (2 * k + 2) * (2 * k + 1) *
            ((fixedPointFreeInvolutionsOn (2 * k)).card * (2 ^ k * k.factorial)) := by
            rw [pow_succ, Nat.factorial_succ]
            ring
      _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by rw [ih]
      _ = (2 * (k + 1)).factorial := hfac1.symm

private noncomputable def exactTwoCycleSplitPerm {N : ℕ} (S : Finset (Fin N))
    (τ₁ : Perm S) (τ₂ : Perm (Finset.univ \ S : Finset (Fin N))) : Perm (Fin N) where
  toFun x :=
    if hx : x ∈ S then (τ₁ ⟨x, hx⟩).1
    else (τ₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  invFun x :=
    if hx : x ∈ S then (τ₁.symm ⟨x, hx⟩).1
    else (τ₂.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1
  left_inv x := by
    dsimp only
    split_ifs with hx h1 h2
    · exact congrArg Subtype.val (τ₁.symm_apply_apply ⟨x, hx⟩)
    · exact False.elim (h1 (τ₁ ⟨x, hx⟩).2)
    · exact False.elim ((Finset.mem_sdiff.mp (τ₂ ⟨x, _⟩).2).2 h2)
    · exact congrArg Subtype.val (τ₂.symm_apply_apply ⟨x, _⟩)
  right_inv x := by
    dsimp only
    split_ifs with hx h1 h2
    · exact congrArg Subtype.val (τ₁.apply_symm_apply ⟨x, hx⟩)
    · exact False.elim (h1 (τ₁.symm ⟨x, hx⟩).2)
    · exact False.elim ((Finset.mem_sdiff.mp (τ₂.symm ⟨x, _⟩).2).2 h2)
    · exact congrArg Subtype.val (τ₂.apply_symm_apply ⟨x, _⟩)

private lemma twoCycleSupport_exactTwoCycleSplitPerm {N : ℕ} (S : Finset (Fin N))
    {τ₁ : Perm S} {τ₂ : Perm (Finset.univ \ S : Finset (Fin N))}
    (hτ₁ : τ₁ ∈ fixedPointFreeInvolutions S)
    (hτ₂ : τ₂ ∈ noOneOrTwoCyclePerms (Finset.univ \ S : Finset (Fin N))) :
    twoCycleSupport (exactTwoCycleSplitPerm S τ₁ τ₂) = S := by
  classical
  have h1 := (Finset.mem_filter.mp hτ₁).2
  have h2 := (Finset.mem_filter.mp hτ₂).2
  ext x
  rw [mem_twoCycleSupport_iff]
  change (if hx : x ∈ S then (τ₁ ⟨x, hx⟩).1
      else (τ₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1) ≠ x ∧
    (if hx1 : (if hx : x ∈ S then (τ₁ ⟨x, hx⟩).1
        else (τ₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1) ∈ S then
      (τ₁ ⟨_, hx1⟩).1
    else
      (τ₂ ⟨_, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx1⟩⟩).1) = x ↔ x ∈ S
  split_ifs with hx ha hb
  · refine iff_of_true ⟨fun h ↦ (h1 ⟨x, hx⟩).1 (Subtype.ext h), ?_⟩ hx
    exact congrArg Subtype.val (h1 ⟨x, hx⟩).2
  · exact False.elim (ha (τ₁ ⟨x, hx⟩).2)
  · exact False.elim ((Finset.mem_sdiff.mp (τ₂ ⟨x, _⟩).2).2 hb)
  · refine iff_of_false (fun ⟨_, hxx⟩ ↦ ?_) hx
    exact (h2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).2 (Subtype.ext hxx)

private lemma exactTwoCycleSplitPerm_mem {N k : ℕ} {S : Finset (Fin N)} (hS : S.card = 2 * k)
    {τ₁ : Perm S} {τ₂ : Perm (Finset.univ \ S : Finset (Fin N))}
    (hτ₁ : τ₁ ∈ fixedPointFreeInvolutions S)
    (hτ₂ : τ₂ ∈ noOneOrTwoCyclePerms (Finset.univ \ S : Finset (Fin N))) :
    exactTwoCycleSplitPerm S τ₁ τ₂ ∈ exactTwoCycleDerangements N k := by
  classical
  let σ := exactTwoCycleSplitPerm S τ₁ τ₂
  have h1 := (Finset.mem_filter.mp hτ₁).2
  have h2 := (Finset.mem_filter.mp hτ₂).2
  have hder : σ ∈ derangements (Fin N) := by
    intro x
    change (if hx : x ∈ S then (τ₁ ⟨x, hx⟩).1
      else (τ₂ ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1) ≠ x
    split_ifs with hx
    · exact fun h ↦ (h1 ⟨x, hx⟩).1 (Subtype.ext h)
    · exact fun h ↦ (h2 ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩).1 (Subtype.ext h)
  have hcard := card_twoCycleSupport_of_mem_derangements hder
  rw [twoCycleSupport_exactTwoCycleSplitPerm S hτ₁ hτ₂, hS] at hcard
  dsimp only [σ] at hcard
  exact mem_exactTwoCycleDerangements_iff.mpr ⟨hder, by omega⟩

private noncomputable def exactTwoCycleToFun (N k : ℕ)
    (σ : {σ : Perm (Fin N) // σ ∈ exactTwoCycleDerangements N k}) :
    Σ S : (Finset.univ : Finset (Fin N)).powersetCard (2 * k),
      {τ₁ : Perm S.1 // τ₁ ∈ fixedPointFreeInvolutions S.1} ×
        {τ₂ : Perm (Finset.univ \ S.1 : Finset (Fin N)) //
          τ₂ ∈ noOneOrTwoCyclePerms (Finset.univ \ S.1 : Finset (Fin N))} := by
  classical
  let S := twoCycleSupport σ.1
  have hmem := mem_exactTwoCycleDerangements_iff.mp σ.2
  have hS_card : S.card = 2 * k := by
    rw [card_twoCycleSupport_of_mem_derangements hmem.1, hmem.2]
  have hinv := twoCycleSupport_invariant σ.1
  have hinv_compl : ∀ x : Fin N, x ∈ (Finset.univ \ S : Finset (Fin N)) ↔
      σ.1 x ∈ (Finset.univ \ S : Finset (Fin N)) := by
    intro x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact (not_congr (hinv x)).symm
  exact ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS_card⟩⟩,
    ⟨σ.1.subtypePerm hinv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦
      ⟨fun h ↦ (mem_twoCycleSupport_iff.mp x.2).1 (congrArg Subtype.val h),
        Subtype.ext (mem_twoCycleSupport_iff.mp x.2).2⟩⟩⟩,
    ⟨σ.1.subtypePerm fun x ↦ (hinv_compl x).symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦
      ⟨fun h ↦ hmem.1 x.1 (congrArg Subtype.val h), fun hxx ↦ by
        have hxS : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
        exact hxS (mem_twoCycleSupport_iff.mpr ⟨hmem.1 x.1, congrArg Subtype.val hxx⟩)⟩⟩⟩⟩

private lemma subtypePerm_heq_of_eq {N : ℕ} {S S' : Finset (Fin N)} (hSS' : S' = S)
    (σ : Perm (Fin N)) (hinv : ∀ x, σ x ∈ S' ↔ x ∈ S')
    (τ : Perm S) (hτ : ∀ x : S, σ x.1 = (τ x).1) :
    HEq (σ.subtypePerm hinv) τ := by
  subst hSS'
  rw [heq_iff_eq]
  ext x
  exact congrArg Fin.val (hτ x)

private lemma finset_perm_subtype_heq {N : ℕ} {S₁ S₂ : Finset (Fin N)} (hS : S₁ = S₂)
    {P : ∀ T : Finset (Fin N), Perm T → Prop}
    {τ₁ : Perm S₁} {τ₂ : Perm S₂} (hτ : HEq τ₁ τ₂)
    (h₁ : P S₁ τ₁) (h₂ : P S₂ τ₂) :
    HEq (⟨τ₁, h₁⟩ : {τ : Perm S₁ // P S₁ τ}) (⟨τ₂, h₂⟩ : {τ : Perm S₂ // P S₂ τ}) := by
  subst hS
  rw [heq_iff_eq] at hτ
  subst hτ
  rfl

private lemma prod_heq_of_heq {α₁ α₂ β₁ β₂ : Type} {a₁ : α₁} {a₂ : α₂} {b₁ : β₁} {b₂ : β₂}
    (hα : α₁ = α₂) (hβ : β₁ = β₂) (ha : HEq a₁ a₂) (hb : HEq b₁ b₂) :
    HEq (a₁, b₁) (a₂, b₂) := by
  subst hα hβ
  rw [heq_iff_eq] at ha hb ⊢
  exact Prod.ext ha hb

private noncomputable def exactTwoCycleEquiv (N k : ℕ) :
    {σ : Perm (Fin N) // σ ∈ exactTwoCycleDerangements N k} ≃
      Σ S : (Finset.univ : Finset (Fin N)).powersetCard (2 * k),
        {τ₁ : Perm S.1 // τ₁ ∈ fixedPointFreeInvolutions S.1} ×
          {τ₂ : Perm (Finset.univ \ S.1 : Finset (Fin N)) //
            τ₂ ∈ noOneOrTwoCyclePerms (Finset.univ \ S.1 : Finset (Fin N))} where
  toFun := exactTwoCycleToFun N k
  invFun p :=
    ⟨exactTwoCycleSplitPerm p.1.1 p.2.1.1 p.2.2.1,
      exactTwoCycleSplitPerm_mem (Finset.mem_powersetCard.mp p.1.2).2 p.2.1.2 p.2.2.2⟩
  left_inv σ := by
    ext x : 2
    change (exactTwoCycleSplitPerm _ _ _) x = σ.1 x
    dsimp only [exactTwoCycleSplitPerm, exactTwoCycleToFun, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨⟨S, hS⟩, ⟨τ₁, hτ₁⟩, ⟨τ₂, hτ₂⟩⟩
    have hsuppS := twoCycleSupport_exactTwoCycleSplitPerm S hτ₁ hτ₂
    refine Sigma.ext (Subtype.ext hsuppS) ?_
    dsimp only [exactTwoCycleToFun]
    have hcompl : (Finset.univ \ twoCycleSupport (exactTwoCycleSplitPerm S τ₁ τ₂) :
        Finset (Fin N)) = (Finset.univ \ S : Finset (Fin N)) := by
      rw [hsuppS]
    refine prod_heq_of_heq
      (congrArg (fun T : Finset (Fin N) ↦
        {τ : Perm T // τ ∈ fixedPointFreeInvolutions T}) hsuppS)
      (congrArg (fun T : Finset (Fin N) ↦
        {τ : Perm T // τ ∈ noOneOrTwoCyclePerms T}) hcompl) ?_ ?_
    · refine finset_perm_subtype_heq (P := fun T τ ↦ τ ∈ fixedPointFreeInvolutions T) hsuppS
        (subtypePerm_heq_of_eq hsuppS _ _ τ₁ fun x ↦ ?_) _ _
      simp [exactTwoCycleSplitPerm, x.2]
    · refine finset_perm_subtype_heq (P := fun T τ ↦ τ ∈ noOneOrTwoCyclePerms T) hcompl
        (subtypePerm_heq_of_eq hcompl _ _ τ₂ fun x ↦ ?_) _ _
      have hxS : x.1 ∉ S := (Finset.mem_sdiff.mp x.2).2
      simp [exactTwoCycleSplitPerm, hxS]

/-- Exact formula for the number $|P_N^k|$ of fixed-point-free permutations of `Fin N` with
exact $k$ $2$-cycles when $2k \le N$ (`arXiv:2003.06269v1`, Section IV, Eq. (30)). -/
theorem card_exactTwoCycleDerangements_of_two_mul_le {N k : ℕ} (hk : 2 * k ≤ N) :
    (exactTwoCycleDerangements N k).card =
      N.factorial / ((N - 2 * k).factorial * 2 ^ k * k.factorial) *
        (permsCycleLengthsGeThree (N - 2 * k)).card := by
  let a := (fixedPointFreeInvolutionsOn (2 * k)).card
  have hcard : (exactTwoCycleDerangements N k).card =
      N.choose (2 * k) * a * (permsCycleLengthsGeThree (N - 2 * k)).card := by
    rw [← Fintype.card_coe, Fintype.card_congr (exactTwoCycleEquiv N k), Fintype.card_sigma]
    have hterm : ∀ S : (Finset.univ : Finset (Fin N)).powersetCard (2 * k),
        Fintype.card
            ({τ₁ : Perm S.1 // τ₁ ∈ fixedPointFreeInvolutions S.1} ×
              {τ₂ : Perm (Finset.univ \ S.1 : Finset (Fin N)) //
                τ₂ ∈ noOneOrTwoCyclePerms (Finset.univ \ S.1 : Finset (Fin N))}) =
          a * (permsCycleLengthsGeThree (N - 2 * k)).card := by
      intro S
      have hS_card : S.1.card = 2 * k := (Finset.mem_powersetCard.mp S.2).2
      have hcompl_card : (Finset.univ \ S.1 : Finset (Fin N)).card = N - 2 * k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          hS_card]
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
        card_fixedPointFreeInvolutions_eq_on hS_card, card_noOneOrTwoCyclePerms_eq, hcompl_card]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hdiv : N.choose (2 * k) * a =
      N.factorial / ((N - 2 * k).factorial * 2 ^ k * k.factorial) := by
    symm
    refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
    calc
      N.factorial = N.choose (2 * k) * (2 * k).factorial * (N - 2 * k).factorial :=
        (Nat.choose_mul_factorial_mul_factorial hk).symm
      _ = N.choose (2 * k) * (a * (2 ^ k * k.factorial)) * (N - 2 * k).factorial := by
        rw [card_fixedPointFreeInvolutionsOn_mul k]
      _ = N.choose (2 * k) * a * ((N - 2 * k).factorial * 2 ^ k * k.factorial) := by ring
  rw [hcard, hdiv]

/-- Rational double-sum formula for $|P_N^k|$ when $2k \le N$ (`arXiv:2003.06269v1`,
Eq. (30)). -/
theorem card_exactTwoCycleDerangements_rat_of_two_mul_le {N k : ℕ} (hk : 2 * k ≤ N) :
    ((exactTwoCycleDerangements N k).card : ℚ) =
      ((N.factorial : ℚ) / ((2 : ℚ) ^ k * (k.factorial : ℚ))) *
        ∑ m ∈ Finset.range (N - 2 * k + 1), ∑ j ∈ Finset.range (m + 1),
          if Even j then
            (-1 : ℚ) ^ (m - j) * (-1 : ℚ) ^ (j / 2) /
              (((m - j).factorial : ℚ) * ((j / 2).factorial : ℚ) * (2 : ℚ) ^ (j / 2))
          else 0 := by
  rw [card_exactTwoCycleDerangements_of_two_mul_le hk, Nat.cast_mul,
    card_permsCycleLengthsGeThree_eq_double_sum]
  have hdvd : (N - 2 * k).factorial * 2 ^ k * k.factorial ∣ N.factorial := by
    refine ⟨N.choose (2 * k) * (fixedPointFreeInvolutionsOn (2 * k)).card, ?_⟩
    calc
      N.factorial = N.choose (2 * k) * (2 * k).factorial * (N - 2 * k).factorial :=
        (Nat.choose_mul_factorial_mul_factorial hk).symm
      _ = N.choose (2 * k) *
            ((fixedPointFreeInvolutionsOn (2 * k)).card * (2 ^ k * k.factorial)) *
              (N - 2 * k).factorial := by
          rw [card_fixedPointFreeInvolutionsOn_mul k]
      _ = (N - 2 * k).factorial * 2 ^ k * k.factorial *
            (N.choose (2 * k) * (fixedPointFreeInvolutionsOn (2 * k)).card) := by ring
  rw [Nat.cast_div hdvd (by positivity), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h1 : (((N - 2 * k).factorial : ℚ)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2 : ((2 : ℚ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
  have h3 : ((k.factorial : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

private lemma two_mul_count_two_le_card {N : ℕ} (σ : Perm (Fin N)) :
    2 * σ.cycleType.count 2 ≤ N := by
  have hrep : Multiset.replicate (σ.cycleType.count 2) 2 ≤ σ.cycleType :=
    Multiset.le_count_iff_replicate_le.mp (le_rfl : σ.cycleType.count 2 ≤ σ.cycleType.count 2)
  obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hrep
  have hsum := congrArg Multiset.sum ht
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_comm] at hsum
  have hsumN : σ.cycleType.sum ≤ N := by
    simpa using sum_cycleType_le σ
  omega

/-- When $N < 2k$, no permutation of `Fin N` can have $k$ disjoint $2$-cycles, so $|P_N^k| = 0$. -/
theorem card_exactTwoCycleDerangements_of_lt {N k : ℕ} (hk : N < 2 * k) :
    (exactTwoCycleDerangements N k).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro σ hσ
  rw [mem_exactTwoCycleDerangements_iff] at hσ
  have hle := two_mul_count_two_le_card σ
  omega

/-- At $k = 0$, $|P_N^0| = g_{\ge 3}(N)$ (`arXiv:2003.06269v1`, Section IV). -/
theorem card_exactTwoCycleDerangements_zero (N : ℕ) :
    (exactTwoCycleDerangements N 0).card = (permsCycleLengthsGeThree N).card := by
  rw [permsCycleLengthsGeThree_eq_exactTwoCycleDerangements_zero]

/-- Partition identity $\sum_{k=0}^{\lfloor N/2 \rfloor} |P_N^k| = |F_N|$
(`arXiv:2003.06269v1`, Section IV). -/
theorem sum_card_exactTwoCycleDerangements (N : ℕ) :
    ∑ k ∈ Finset.range (N / 2 + 1), (exactTwoCycleDerangements N k).card = numDerangements N := by
  rw [← card_secretSantaConfigs]
  simp_rw [exactTwoCycleDerangements_def]
  symm
  refine Finset.card_eq_sum_card_fiberwise (t := Finset.range (N / 2 + 1)) fun σ _ ↦ ?_
  rw [Finset.mem_coe, Finset.mem_range, numPairs_def]
  have hle := two_mul_count_two_le_card σ
  omega

end ExactTwoCycles

end Papers.arxiv_2003_06269
