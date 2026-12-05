module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serge Bouc, "Germs in a poset",
   arXiv:2012.05171 (v1), https://arxiv.org/abs/2012.05171v1. Original paper copyright (c) 2020
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Birkhoff
public import Papers.arxiv_2012_05171.JoinIrreducible

import Mathlib.Data.Set.Finite.Basic

/-!
# Join-Irreducible Germ Closure Isomorphism and Lower-Set Lattice Consistency

This module completes Section 4 of Serge Bouc, *"Germs in a poset"* (`arXiv:2012.05171v1`),
proving $\overline{G}(\mathrm{Irr}(T)) = G_T$ and the mutual inverse order isomorphisms
$\nu : G(\mathrm{Irr}(T)) \simeq G_T$ and $\alpha : G_T \to G(\mathrm{Irr}(T))$ in any finite
lattice $T$, establishing $G(U) = G_{I_\downarrow(U)}$ with $\Lambda(U) =
\Lambda(\mathrm{Irr}(I_\downarrow(U)))$, $\widehat{G}(U) = \widehat{G}_{I_\downarrow(U)}$, and
$\sigma^\infty(]\,.\,, u[_U) = ]\,.\,, \mathrm{cogerm}(u)]_U$ for any finite poset $U$, and
verifying Section 3–4 non-vacuity, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2012_05171.germClosureImage_joinIrreducible_eq`,
  `Papers.arxiv_2012_05171.joinIrreducible_isGermExtensible_and_image_eq`,
  `Papers.arxiv_2012_05171.joinIrreducible_isGermExtensible_of_nonempty`: germ extensibility of
  $\mathrm{Irr}(T)$ and $\overline{G}(\mathrm{Irr}(T)) = G_T$.
- `Papers.arxiv_2012_05171.germClosureJoinIrreducibleIso`,
  `Papers.arxiv_2012_05171.joinIrreducibleAlpha`,
  `Papers.arxiv_2012_05171.coe_joinIrreducibleAlpha_apply`,
  `Papers.arxiv_2012_05171.germClosureJoinIrreducibleIso_apply`,
  `Papers.arxiv_2012_05171.germClosureJoinIrreducibleIso_symm_apply`,
  `Papers.arxiv_2012_05171.joinIrreducibleAlpha_spec`: $G(\mathrm{Irr}(T)) \simeq G_T$ and
  $\alpha(t) = \{e \in \mathrm{Irr}(T) \mid e \le t\}$.
- `Papers.arxiv_2012_05171.supIrred_lowerSet_iff`,
  `Papers.arxiv_2012_05171.lowerSet_supIrred_iso`,
  `Papers.arxiv_2012_05171.coe_lowerSet_supIrred_iso_apply`,
  `Papers.arxiv_2012_05171.germLambda_eq_irrMeetClosure_lowerSet`,
  `Papers.arxiv_2012_05171.germHat_eq_germHatLatticeSet_lowerSet`,
  `Papers.arxiv_2012_05171.irrLowerJoin_Iic_lowerSet`,
  `Papers.arxiv_2012_05171.irrUpperMeetLimit_Iio_cogerm`,
  `Papers.arxiv_2012_05171.germClosure_eq_germLatticeSet_lowerSet`,
  `Papers.arxiv_2012_05171.germClosureIsoGermLatticeSetLowerSet`: consistency of $G(U)$ with
  $G_{I_\downarrow(U)}$.
- `Papers.arxiv_2012_05171.nonVacuity_fin2Prod`,
  `Papers.arxiv_2012_05171.nonVacuity_lowerSetVPoset`: Section 3–4 non-vacuity checks.

## Source correspondence

- `main.tex` (Section 4, lines 666–703, `arXiv:2012.05171v1`):
  -  (lines 666–694):
    `Papers.arxiv_2012_05171.germClosureImage_joinIrreducible_eq`,
    `Papers.arxiv_2012_05171.joinIrreducible_isGermExtensible_and_image_eq`,
    `Papers.arxiv_2012_05171.joinIrreducible_isGermExtensible_of_nonempty`,
    `Papers.arxiv_2012_05171.germClosureJoinIrreducibleIso`,
    `Papers.arxiv_2012_05171.joinIrreducibleAlpha`,
    `Papers.arxiv_2012_05171.joinIrreducibleAlpha_spec`
  - Consistency of $G(U)$ with $G_{I_\downarrow(U)}$ (lines 696–703):
    `Papers.arxiv_2012_05171.supIrred_lowerSet_iff`,
    `Papers.arxiv_2012_05171.lowerSet_supIrred_iso`,
    `Papers.arxiv_2012_05171.germLambda_eq_irrMeetClosure_lowerSet`,
    `Papers.arxiv_2012_05171.germHat_eq_germHatLatticeSet_lowerSet`,
    `Papers.arxiv_2012_05171.irrUpperMeetLimit_Iio_cogerm`,
    `Papers.arxiv_2012_05171.germClosure_eq_germLatticeSet_lowerSet`,
    `Papers.arxiv_2012_05171.germClosureIsoGermLatticeSetLowerSet`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_05171

open Set

section JoinIrreducibleImage

variable {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]

private lemma germJoinMap_joinIrreducible_lowerConeIn (B : Set (joinIrreducibleSet T)) :
    germJoinMap (joinIrreducibleSet T)
      ⟨lowerConeIn B, lowerConeIn_mem_germClosureSet B⟩ =
      (B.toFinite.toFinset).inf Subtype.val := by
  refine le_antisymm (germJoinMap_lowerConeIn_le_inf _ B) ?_
  set m : T := (B.toFinite.toFinset).inf Subtype.val
  nth_rw 1 [← sup_joinIrreducibleSet_le_eq m]
  rw [germJoinMap_lowerConeIn]
  refine Finset.sup_le fun e he ↦ ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
  have heCone : ∀ b ∈ B, (⟨e, he.1⟩ : joinIrreducibleSet T) ≤ b := fun b hb ↦
    he.2.trans (Finset.inf_le (f := Subtype.val) ((Set.Finite.mem_toFinset _).mpr hb))
  exact Finset.le_sup (f := (Subtype.val : joinIrreducibleSet T → T)) (b := ⟨e, he.1⟩)
    ((Set.Finite.mem_toFinset _).mpr heCone)

private lemma germJoinMap_joinIrreducible_Iio_mem (g : joinIrreducibleSet T)
    (hMem : LowerSet.Iio g ∈ germClosureSet ↥(joinIrreducibleSet T)) (hg : IsGerm g) :
    germJoinMap (joinIrreducibleSet T) ⟨LowerSet.Iio g, hMem⟩ ∈ germHatLatticeSet T := by
  obtain ⟨t, htEq⟩ : ∃ t : T, irrLowerJoin (g : T) = t := ⟨_, rfl⟩
  have hJoinEq : germJoinMap (joinIrreducibleSet T) ⟨LowerSet.Iio g, hMem⟩ = t := by
    rw [germJoinMap_Iio, ← htEq, irrLowerJoin_def]
    refine le_antisymm (Finset.sup_le fun u hu ↦ ?_) (Finset.sup_le fun e he ↦ ?_)
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
      exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨u.2, hu⟩)
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      exact Finset.le_sup (f := (Subtype.val : joinIrreducibleSet T → T)) (b := ⟨e, he.1⟩)
        ((Set.Finite.mem_toFinset _).mpr he.2)
  rw [hJoinEq, mem_germHatLatticeSet_iff]
  set g_hat : joinIrreducibleSet T := cogerm hg
  have hgPair : IsGermPair g g_hat := cogerm_spec hg
  have htg_lt : t < (g : T) := htEq ▸ irrLowerJoin_lt_of_mem g.2
  have htE : t ∉ joinIrreducibleSet T := fun htMem ↦
    not_lt_of_ge (hgPair.isLUB_Iio.2 (show (⟨t, htMem⟩ : joinIrreducibleSet T) ∈
      upperBounds (Set.Iio g) from fun _ hu ↦ htEq ▸ le_irrLowerJoin_of_lt g.2 hu))
      (show (⟨t, htMem⟩ : joinIrreducibleSet T) < g from htg_lt)
  have hSigmaT : irrUpperMeet t = (g : T) := by
    rw [irrUpperMeet_def]
    refine le_antisymm (Finset.inf_le (f := id)
      ((Set.Finite.mem_toFinset _).mpr ⟨g.2, htg_lt⟩)) (Finset.le_inf fun e he ↦ ?_)
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
    exact hgPair.isLUB_Iio.2 (show (⟨e, he.1⟩ : joinIrreducibleSet T) ∈ upperBounds (Set.Iio g)
      from fun _ hu ↦ (htEq ▸ le_irrLowerJoin_of_lt g.2 hu).trans he.2.le)
  have htNotL : t ∉ irrMeetClosure T := fun htL ↦
    htg_lt.ne (hSigmaT ▸ irrUpperMeet_eq_self_of_mem_sdiff htL htE).symm
  have hUpperInd : ∀ x : joinIrreducibleSet T,
      g ≤ x → x ≤ g_hat → irrUpperMeetLimit (x : T) = (g_hat : T) := by
    intro x
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      intro hgx hxg
      rcases eq_or_lt_of_le hxg with rfl | hxg_lt
      · refine irrUpperMeetLimit_of_eq (le_antisymm ?_ (le_irrUpperMeet _))
        rw [← sup_joinIrreducibleSet_le_eq (irrUpperMeet (g_hat : T))]
        refine Finset.sup_le fun f hf ↦ ?_
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hf
        refine hgPair.isGLB_Ioi.2 (show (⟨f, hf.1⟩ : joinIrreducibleSet T) ∈
          lowerBounds (Set.Ioi g_hat) from fun v hv ↦ hf.2.trans ?_)
        rw [irrUpperMeet_def]
        exact Finset.inf_le (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨v.2, hv⟩)
      · obtain ⟨y, hyMem, hyMin⟩ :=
          wellFounded_lt.has_min (Set.Ioc x g_hat) ⟨g_hat, hxg_lt, le_rfl⟩
        have hyLeast : ∀ z ∈ Set.Ioc x g_hat, y ≤ z := fun z hz ↦
          hgPair.isChain_Icc.le_of_not_gt ⟨hgx.trans hz.1.le, hz.2⟩
            ⟨hgx.trans hyMem.1.le, hyMem.2⟩ (fun hzy ↦ hyMin z hz hzy)
        have hSigmaX : irrUpperMeet (x : T) = (y : T) := by
          rw [irrUpperMeet_def]
          refine le_antisymm (Finset.inf_le (f := id)
            ((Set.Finite.mem_toFinset _).mpr ⟨y.2, hyMem.1⟩)) (Finset.le_inf fun e he ↦ ?_)
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
          have hxe : x < ⟨e, he.1⟩ := he.2
          exact (hgPair.le_or_gt_of_le (hgx.trans hxe.le)).elim
            (fun heg ↦ hyLeast ⟨e, he.1⟩ ⟨hxe, heg⟩) (fun hge ↦ hyMem.2.trans hge.le)
        rw [← irrUpperMeetLimit_irrUpperMeet, hSigmaX]
        exact ih y hyMem.1 (hgx.trans hyMem.1.le) hyMem.2
  have hLowerInd : ∀ x : joinIrreducibleSet T,
      g ≤ x → x ≤ g_hat → irrLowerJoinLimit (x : T) = t := by
    intro x
    induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hgx hxg
      rcases eq_or_lt_of_le hgx with rfl | hgx_lt
      · rw [← irrLowerJoinLimit_irrLowerJoin, htEq]
        exact irrLowerJoinLimit_eq_self_of_notMem htE
      · obtain ⟨y, hyMem, hyMax⟩ :=
          wellFounded_gt.has_min (Set.Ico g x) ⟨g, le_rfl, hgx_lt⟩
        have hyGreatest : ∀ z ∈ Set.Ico g x, z ≤ y := fun z hz ↦
          hgPair.isChain_Icc.le_of_not_gt ⟨hyMem.1, hyMem.2.le.trans hxg⟩
            ⟨hz.1, hz.2.le.trans hxg⟩ (fun hyz ↦ hyMax z hz hyz)
        have hLowerX : irrLowerJoin (x : T) = (y : T) := by
          rw [irrLowerJoin_def]
          refine le_antisymm (Finset.sup_le fun e he ↦ ?_)
            (Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨y.2, hyMem.2⟩))
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
          have hex : (⟨e, he.1⟩ : joinIrreducibleSet T) < x := he.2
          exact (hgPair.lt_or_le_of_le (hex.le.trans hxg)).elim
            (fun heg ↦ (heg.trans_le hyMem.1).le) (fun hge ↦ hyGreatest ⟨e, he.1⟩ ⟨hge, hex⟩)
        rw [← irrLowerJoinLimit_irrLowerJoin, hLowerX]
        exact ih y hyMem.2 hyMem.1 (hyMem.2.le.trans hxg)
  refine ⟨mem_germSharpLatticeSet_iff.mpr ?_, htNotL⟩
  calc t = irrLowerJoinLimit (g_hat : T) := (hLowerInd g_hat hgPair.le le_rfl).symm
    _ = irrLowerJoinLimit (irrUpperMeetLimit (g : T)) := by rw [hUpperInd g le_rfl hgPair.le]
    _ = irrLowerJoinLimit (irrUpperMeetLimit (irrUpperMeet t)) := by rw [hSigmaT]
    _ = irrLowerJoinLimit (irrUpperMeetLimit t) := by rw [irrUpperMeetLimit_irrUpperMeet]

private lemma mem_germClosureImage_joinIrreducible_of_mem_germHatLatticeSet
    {t : T} (ht : t ∈ germHatLatticeSet T) :
    t ∈ germClosureImage (joinIrreducibleSet T) := by
  classical
  obtain ⟨_, htNotL⟩ := mem_germHatLatticeSet_iff.mp ht
  set E := joinIrreducibleSet T
  set n := irrUpperMeetStabilize t
  have hn1 : 1 ≤ n := one_le_irrUpperMeetStabilize_of_notMem htNotL
  have hγE : irrUpperMeet^[1] t ∈ E :=
    irrUpperMeet_iterate_mem_joinIrreducibleSet_of_mem_germHatLatticeSet ht le_rfl hn1
  have hEnE : irrUpperMeet^[n] t ∈ E :=
    irrUpperMeet_iterate_mem_joinIrreducibleSet_of_mem_germHatLatticeSet ht hn1 le_rfl
  let γ : E := ⟨irrUpperMeet^[1] t, hγE⟩
  let e_n : E := ⟨irrUpperMeet^[n] t, hEnE⟩
  have hγ_le_en : γ ≤ e_n := irrUpperMeet_iterate_monotone t hn1
  have hLUB : IsLUB (Set.Iio γ) γ := by
    refine ⟨fun _ hu ↦ hu.le, fun f hf ↦ ?_⟩
    have ht_le_f : t ≤ (f : T) := by
      rw [← sup_joinIrreducibleSet_le_eq t]
      refine Finset.sup_le fun e he ↦ ?_
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      exact hf (show (⟨e, he.1⟩ : E) < γ from he.2.trans_lt (lt_irrUpperMeet_of_notMem htNotL))
    have ht_lt_f : t < (f : T) := lt_of_le_of_ne ht_le_f
      (fun hEq ↦ notMem_joinIrreducibleSet_of_notMem_irrMeetClosure htNotL (hEq ▸ f.2))
    change irrUpperMeet t ≤ (f : T)
    rw [irrUpperMeet_def]
    exact Finset.inf_le (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨f.2, ht_lt_f⟩)
  have hGLB : IsGLB (Set.Ioi e_n) e_n := by
    refine ⟨fun _ hu ↦ hu.le, fun f hf ↦ ?_⟩
    have hFix : irrUpperMeet (e_n : T) = (e_n : T) := by
      change irrUpperMeet (irrUpperMeet^[n] t) = irrUpperMeet^[n] t
      rw [← irrUpperMeetLimit_def t]
      exact irrUpperMeet_irrUpperMeetLimit t
    change (f : T) ≤ (e_n : T)
    rw [← hFix, irrUpperMeet_def]
    refine Finset.le_inf fun e he ↦ ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
    exact hf (show e_n < ⟨e, he.1⟩ from he.2)
  have hAbove : ∀ w : E, γ ≤ w →
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ (w : T) = irrUpperMeet^[i] t) ∨ e_n < w := by
    intro w hγw
    let P : ℕ → Prop := fun k ↦
      ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ i + k = n + 1 ∧ irrUpperMeet^[i] t ≤ (w : T)
    have hEx : ∃ k : ℕ, P k := ⟨n, 1, le_rfl, hn1, Nat.add_comm 1 n, hγw⟩
    obtain ⟨i, hi1, hin, hik, hiw⟩ := Nat.find_spec hEx
    rcases eq_or_lt_of_le hiw with hEq | hlt
    · exact Or.inl ⟨i, hi1, hin, hEq.symm⟩
    · rcases eq_or_lt_of_le hin with rfl | hin_lt
      · exact Or.inr hlt
      · exfalso
        have hk1 : 1 ≤ Nat.find hEx := by omega
        have hNext : irrUpperMeet^[i + 1] t ≤ (w : T) := by
          rw [Function.iterate_succ_apply', irrUpperMeet_def]
          exact Finset.inf_le (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨w.2, hlt⟩)
        exact Nat.find_min hEx (Nat.sub_lt hk1 zero_lt_one)
          ⟨i + 1, Nat.le_add_left 1 i, hin_lt, by omega, hNext⟩
  have hRight : ∀ w : E, γ ≤ w → w ≤ e_n ∨ e_n < w := fun w hγw ↦
    (hAbove w hγw).elim (fun ⟨_, _, hin, hEq⟩ ↦ Or.inl (show (w : T) ≤ irrUpperMeet^[n] t from
      hEq ▸ irrUpperMeet_iterate_monotone t hin)) Or.inr
  have hLeft : ∀ w : E, w ≤ e_n → w < γ ∨ γ ≤ w := fun w hwe ↦ by
    by_cases hγw : γ ≤ w
    · exact Or.inr hγw
    · refine Or.inl ?_
      let Q : ℕ → Prop := fun i ↦ 1 ≤ i ∧ i ≤ n ∧ (w : T) ≤ irrUpperMeet^[i] t
      have hEx : ∃ i : ℕ, Q i := ⟨n, hn1, le_rfl, hwe⟩
      have hSpec := Nat.find_spec hEx
      set i := Nat.find hEx
      rcases hSpec with ⟨hi1, hin, hwi⟩
      rcases eq_or_lt_of_le hi1 with hi_eq | hi1_lt
      · rw [← hi_eq] at hwi
        exact lt_of_le_of_ne hwi (fun hEq ↦ hγw hEq.ge)
      · exfalso
        obtain ⟨j, hj⟩ : ∃ j, i = j + 1 :=
          ⟨i - 1, (Nat.succ_pred_eq_of_pos (lt_trans zero_lt_one hi1_lt)).symm⟩
        rw [hj] at hi1 hin hwi hi1_lt
        have hj1 : 1 ≤ j := Nat.lt_succ_iff.mp hi1_lt
        have hjn : j < n := hin
        have hNotQj : ¬ Q j := Nat.find_min hEx (show j < Nat.find hEx by change j < i; omega)
        have hNe : (w : T) ≠ irrUpperMeet^[j + 1] t := fun hEq ↦
          hγw ((irrUpperMeet_iterate_monotone t hi1).trans hEq.ge)
        have hIrr := irrUpperMeet_iterate_mem_joinIrreducibleSet_of_mem_germHatLatticeSet ht hi1 hin
        have hLeLow := le_irrLowerJoin_of_lt hIrr (lt_of_le_of_ne hwi hNe)
        rw [irrLowerJoin_irrUpperMeet_iterate_of_mem_germHatLatticeSet ht hjn] at hLeLow
        exact hNotQj ⟨hj1, hjn.le, hLeLow⟩
  have hChain : IsChain (· ≤ ·) (Set.Icc γ e_n) := fun w₁ hw₁ w₂ hw₂ _ ↦ by
    rcases hAbove w₁ hw₁.1 with ⟨i₁, _, _, hEq₁⟩ | hlt₁
    · rcases hAbove w₂ hw₂.1 with ⟨i₂, _, _, hEq₂⟩ | hlt₂
      · exact (le_total i₁ i₂).elim
          (fun hi ↦ Or.inl (show (w₁ : T) ≤ (w₂ : T) from
            hEq₁ ▸ hEq₂ ▸ irrUpperMeet_iterate_monotone t hi))
          (fun hi ↦ Or.inr (show (w₂ : T) ≤ (w₁ : T) from
            hEq₂ ▸ hEq₁ ▸ irrUpperMeet_iterate_monotone t hi))
      · exact absurd hw₂.2 (not_le_of_gt hlt₂)
    · exact absurd hw₁.2 (not_le_of_gt hlt₁)
  have hγGerm : IsGerm γ :=
    isGerm_iff.mpr ⟨e_n, isGermPair_iff.mpr ⟨hγ_le_en, hLUB, hGLB, hRight, hLeft, hChain⟩⟩
  refine mem_germClosureImage_iff.mpr ⟨⟨LowerSet.Iio γ, Iio_mem_germClosureSet hγGerm⟩, ?_⟩
  rw [germJoinMap_Iio]
  have hSupEq : ({u : E | u < γ}.toFinite.toFinset).sup Subtype.val =
      irrLowerJoin (irrUpperMeet^[1] t) := by
    rw [irrLowerJoin_def]
    refine le_antisymm (Finset.sup_le fun u hu ↦ ?_) (Finset.sup_le fun e he ↦ ?_)
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hu
      exact Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr ⟨u.2, hu⟩)
    · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at he
      exact Finset.le_sup (f := (Subtype.val : E → T)) (b := ⟨e, he.1⟩)
        ((Set.Finite.mem_toFinset _).mpr he.2)
  rw [hSupEq, ← zero_add 1, irrLowerJoin_irrUpperMeet_iterate_of_mem_germHatLatticeSet ht hn1,
    Function.iterate_zero_apply]

/-- Identification of the germ closure image of `E = \mathrm{Irr}(T)`:
`\overline{G}(\mathrm{Irr}(T)) = G_T` in every finite bounded lattice `T`. -/
theorem germClosureImage_joinIrreducible_eq :
    germClosureImage (joinIrreducibleSet T) = germLatticeSet T := by
  classical
  ext t
  refine ⟨fun ht ↦ ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := mem_germClosureImage_iff.mp ht
    have hs := s.2
    rw [mem_germClosureSet_iff, mem_germLambdaSet_iff, mem_germHatSet_iff] at hs
    rcases hs with ⟨B, hB⟩ | ⟨g, hg, hgEq⟩
    · rw [show s = ⟨lowerConeIn B, lowerConeIn_mem_germClosureSet B⟩ from Subtype.ext hB,
        germJoinMap_joinIrreducible_lowerConeIn]
      refine irrMeetClosure_subset_germLatticeSet (irrMeetClosure_iff_exists_subset.mpr
        ⟨Subtype.val '' B, fun _ ⟨b, _, hbEq⟩ ↦ hbEq ▸ b.2, ?_⟩)
      have hFin : (Subtype.val '' B).toFinite.toFinset =
          B.toFinite.toFinset.image Subtype.val := by
        ext x
        simp only [Set.Finite.mem_toFinset, Set.mem_image, Finset.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right]
      rw [hFin, Finset.inf_image]; rfl
    · rw [show s = ⟨LowerSet.Iio g, hgEq ▸ s.2⟩ from Subtype.ext hgEq, mem_germLatticeSet_iff]
      exact Or.inr (mem_germHatLatticeSet_iff.mp
        (germJoinMap_joinIrreducible_Iio_mem g (hgEq ▸ s.2) hg)).1
  · rw [germLatticeSet_eq_union]
    rintro (htL | htHat)
    · let B : Set (joinIrreducibleSet T) := {e : joinIrreducibleSet T | t ≤ (e : T)}
      refine mem_germClosureImage_iff.mpr ⟨⟨lowerConeIn B, lowerConeIn_mem_germClosureSet B⟩, ?_⟩
      rw [germJoinMap_joinIrreducible_lowerConeIn]
      have hFin : B.toFinite.toFinset.image Subtype.val =
          ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset) := by
        ext x
        simp only [Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Subtype.exists,
          exists_and_right, exists_eq_right, exists_prop, B]
      calc (B.toFinite.toFinset).inf Subtype.val
          = (B.toFinite.toFinset.image Subtype.val).inf id :=
            (Finset.inf_image (s := B.toFinite.toFinset) (f := Subtype.val) (g := id)).symm
        _ = ({e : T | e ∈ joinIrreducibleSet T ∧ t ≤ e}.toFinite.toFinset).inf id := by rw [hFin]
        _ = t := mem_irrMeetClosure_iff.mp htL
    · exact mem_germClosureImage_joinIrreducible_of_mem_germHatLatticeSet htHat

end JoinIrreducibleImage

section JoinIrreducibleIso

/-- In a finite bounded lattice `T`, `E = \mathrm{Irr}(T)` is germ extensible and
`\overline{G}(E) = G_T`. -/
theorem joinIrreducible_isGermExtensible_and_image_eq (T : Type*) [Lattice T] [BoundedOrder T]
    [Finite T] :
    IsGermExtensible (joinIrreducibleSet T) ∧
      germClosureImage (joinIrreducibleSet T) = germLatticeSet T :=
  ⟨isGermExtensible_joinIrreducible, germClosureImage_joinIrreducible_eq⟩

private lemma exists_boundedOrder_of_nonempty (T : Type*) [Lattice T] [Finite T] [Nonempty T] :
    Nonempty (BoundedOrder T) := by
  obtain ⟨topVal, _, hTopMax⟩ := wellFounded_gt.has_min (Set.univ : Set T) Set.univ_nonempty
  obtain ⟨botVal, _, hBotMin⟩ := wellFounded_lt.has_min (Set.univ : Set T) Set.univ_nonempty
  exact ⟨{ top := topVal
           le_top := fun x ↦ (eq_of_le_of_not_lt le_sup_left
             fun h ↦ hTopMax (topVal ⊔ x) trivial h) ▸ le_sup_right
           bot := botVal
           bot_le := fun x ↦ (eq_of_le_of_not_lt inf_le_left
             fun h ↦ hBotMin (botVal ⊓ x) trivial h) ▸ inf_le_right }⟩

/-- In any nonempty finite lattice `T` without an explicit `BoundedOrder` binder,
`\mathrm{Irr}(T)` is germ extensible in `T`. -/
theorem joinIrreducible_isGermExtensible_of_nonempty (T : Type*) [Lattice T] [Finite T]
    [Nonempty T] : IsGermExtensibleOfNonempty (joinIrreducibleSet T) := by
  let _ : BoundedOrder T := Classical.choice (exists_boundedOrder_of_nonempty T)
  exact (isGermExtensibleOfNonempty_iff _).mpr isGermExtensible_joinIrreducible

/-- Canonical order isomorphism `G(\mathrm{Irr}(T)) ≃o G_T` for any finite bounded lattice `T`. -/
noncomputable def germClosureJoinIrreducibleIso (T : Type*) [Lattice T] [BoundedOrder T]
    [Finite T] : GermClosure ↥(joinIrreducibleSet T) ≃o ↥(germLatticeSet T) :=
  (germClosureImageIso isGermExtensible_joinIrreducible).trans
    (Set.orderIsoOfEq _ _ germClosureImage_joinIrreducible_eq)

/-- Explicit inverse order homomorphism `\alpha : G_T →o G(\mathrm{Irr}(T))` sending `t ∈ G_T`
to `{e ∈ \mathrm{Irr}(T) | e ≤ t}`. -/
noncomputable def joinIrreducibleAlpha (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    ↥(germLatticeSet T) →o GermClosure ↥(joinIrreducibleSet T) :=
  (germClosureJoinIrreducibleIso T).symm.toOrderEmbedding.toOrderHom

/-- Underlying set of `\alpha(t)` for `t ∈ G_T`: `{e ∈ \mathrm{Irr}(T) | e ≤ t}`. -/
@[simp]
theorem coe_joinIrreducibleAlpha_apply {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    (t : ↥(germLatticeSet T)) :
    ((joinIrreducibleAlpha T t).1 : Set ↥(joinIrreducibleSet T)) =
      {e : joinIrreducibleSet T | (e : T) ≤ (t : T)} := by
  change (((germClosureImageIso isGermExtensible_joinIrreducible).symm
    ((Set.orderIsoOfEq _ _ germClosureImage_joinIrreducible_eq).symm t)).1 :
      Set ↥(joinIrreducibleSet T)) = _
  rw [coe_germClosureImageIso_symm_apply, principalLowerIn_def]; rfl

/-- Forward evaluation of `germClosureJoinIrreducibleIso`. -/
@[simp]
theorem germClosureJoinIrreducibleIso_apply {T : Type*} [Lattice T] [BoundedOrder T] [Finite T]
    (s : GermClosure ↥(joinIrreducibleSet T)) :
    ((germClosureJoinIrreducibleIso T s : ↥(germLatticeSet T)) : T) =
      germJoinMap (joinIrreducibleSet T) s :=
  coe_germClosureImageIso_apply isGermExtensible_joinIrreducible s

/-- Inverse evaluation of `germClosureJoinIrreducibleIso` in terms of `joinIrreducibleAlpha`. -/
@[simp]
theorem germClosureJoinIrreducibleIso_symm_apply {T : Type*} [Lattice T] [BoundedOrder T]
    [Finite T] (t : ↥(germLatticeSet T)) :
    (germClosureJoinIrreducibleIso T).symm t = joinIrreducibleAlpha T t := by rfl

/-- Two-sided inverse specification between `germJoinMap (joinIrreducibleSet T)` and
`joinIrreducibleAlpha T`. -/
theorem joinIrreducibleAlpha_spec (T : Type*) [Lattice T] [BoundedOrder T] [Finite T] :
    (∀ s : GermClosure ↥(joinIrreducibleSet T),
      joinIrreducibleAlpha T (germClosureJoinIrreducibleIso T s) = s) ∧
      (∀ t : ↥(germLatticeSet T),
        germJoinMap (joinIrreducibleSet T) (joinIrreducibleAlpha T t) = (t : T)) :=
  ⟨fun s ↦ (germClosureJoinIrreducibleIso T).symm_apply_apply s, fun t ↦ by
    rw [← germClosureJoinIrreducibleIso_apply, ← germClosureJoinIrreducibleIso_symm_apply,
      (germClosureJoinIrreducibleIso T).apply_symm_apply]⟩

end JoinIrreducibleIso

section LowerSetGermClosure

/-- In the lattice `LowerSet U` of lower subsets of a finite poset `U`, the join-irreducible
(`SupIrred`) elements are precisely the principal lower sets `LowerSet.Iic u` for `u : U`. -/
theorem supIrred_lowerSet_iff {U : Type*} [PartialOrder U] [Finite U] (s : LowerSet U) :
    SupIrred s ↔ ∃ u : U, s = LowerSet.Iic u :=
  LowerSet.supIrred_iff_of_finite.trans (exists_congr fun _ ↦ eq_comm)

/-- Identification of `U` with `\mathrm{Irr}(I_\downarrow(U))` via `u ↦ ]., u]_U` for any
finite poset `U`. -/
noncomputable def lowerSet_supIrred_iso (U : Type*) [PartialOrder U] [Finite U] :
    U ≃o ↥(joinIrreducibleSet (LowerSet U)) :=
  OrderIso.ofSurjective
    { toFun := fun u ↦
        ⟨LowerSet.Iic u, mem_joinIrreducibleSet_iff.mpr ((supIrred_lowerSet_iff _).mpr ⟨u, rfl⟩)⟩
      inj' := fun _ _ h ↦ LowerSet.Iic_injective (Subtype.mk.inj h)
      map_rel_iff' := LowerSet.Iic_le.trans LowerSet.mem_Iic_iff }
    fun ⟨s, hs⟩ ↦ ((supIrred_lowerSet_iff s).mp (mem_joinIrreducibleSet_iff.mp hs)).imp
      fun _ h ↦ Subtype.ext h.symm

/-- Evaluation of `lowerSet_supIrred_iso`: `u : U` maps to `LowerSet.Iic u`. -/
@[simp]
theorem coe_lowerSet_supIrred_iso_apply {U : Type*} [PartialOrder U] [Finite U] (u : U) :
    ((lowerSet_supIrred_iso U u : ↥(joinIrreducibleSet (LowerSet U))) : LowerSet U) =
      LowerSet.Iic u := by rfl

private lemma mem_finset_inf_lowerSet_iff {U : Type*} [PartialOrder U]
    (F : Finset (LowerSet U)) (x : U) :
    x ∈ F.inf id ↔ ∀ y ∈ F, x ∈ y := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a F _ ih =>
    rw [Finset.inf_insert, LowerSet.mem_inf_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]; rfl

private lemma mem_finset_sup_lowerSet_iff {ι U : Type*} [PartialOrder U]
    (F : Finset ι) (f : ι → LowerSet U) (u : U) :
    u ∈ F.sup f ↔ ∃ i ∈ F, u ∈ f i := by
  induction F using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sup_cons, LowerSet.mem_sup_iff, ih]
    exact ⟨fun h ↦ h.elim (fun ha ↦ ⟨a, Finset.mem_cons_self _ _, ha⟩)
      (fun ⟨b, hb, hub⟩ ↦ ⟨b, Finset.mem_cons_of_mem hb, hub⟩),
      fun ⟨i, hi, hui⟩ ↦ (Finset.mem_cons.mp hi).elim (fun h ↦ Or.inl (h ▸ hui))
        (fun hi' ↦ Or.inr ⟨i, hi', hui⟩)⟩

/-- Coincidence of `\Lambda(U)` with `\Lambda(\mathrm{Irr}(I_\downarrow(U)))` in `LowerSet U`
for any finite poset `U`. -/
theorem germLambda_eq_irrMeetClosure_lowerSet (U : Type*) [PartialOrder U] [Finite U] :
    germLambdaSet U = irrMeetClosure (LowerSet U) := by
  classical
  ext s
  rw [mem_germLambdaSet_iff, irrMeetClosure_iff_exists_subset]
  refine ⟨fun ⟨B, hB⟩ ↦ ⟨LowerSet.Iic '' B, ?_, ?_⟩,
    fun ⟨B', hB', hInf⟩ ↦ ⟨LowerSet.Iic ⁻¹' B', ?_⟩⟩
  · rintro _ ⟨b, _, rfl⟩
    exact mem_joinIrreducibleSet_iff.mpr ((supIrred_lowerSet_iff _).mpr ⟨b, rfl⟩)
  · rw [hB]; ext u
    simp only [SetLike.mem_coe, mem_finset_inf_lowerSet_iff, mem_lowerConeIn_iff,
      Set.Finite.mem_toFinset, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, LowerSet.mem_Iic_iff]
  · rw [← hInf]; ext u
    simp only [SetLike.mem_coe, mem_finset_inf_lowerSet_iff, mem_lowerConeIn_iff,
      Set.Finite.mem_toFinset, Set.mem_preimage]
    refine ⟨fun h b hb ↦ LowerSet.mem_Iic_iff.mp (h (LowerSet.Iic b) hb), fun h y hy ↦ ?_⟩
    obtain ⟨b, rfl⟩ := (supIrred_lowerSet_iff y).mp (mem_joinIrreducibleSet_iff.mp (hB' hy))
    exact LowerSet.mem_Iic_iff.mpr (h b hy)

/-- Coincidence of the germ closure `G(U)` of a finite poset `U` with the canonical lattice
germ set `G_{I_\downarrow(U)}` in `LowerSet U`: `germClosureSet U = germLatticeSet (LowerSet U)`. -/
theorem germClosure_eq_germLatticeSet_lowerSet (U : Type*) [PartialOrder U] [Finite U] :
    germClosureSet U = germLatticeSet (LowerSet U) := by
  let e : U ≃o joinIrreducibleSet (LowerSet U) := lowerSet_supIrred_iso U
  have hJoin : ∀ x : GermClosure U,
      germJoinMap (joinIrreducibleSet (LowerSet U)) (germClosureMap e x) = x.1 := fun x ↦ by
    rw [germJoinMap_apply]
    refine LowerSet.ext (Set.ext fun u ↦ ?_)
    rw [SetLike.mem_coe, mem_finset_sup_lowerSet_iff]
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe, coe_germClosureMap_apply, Set.mem_image,
      Subtype.exists]
    refine ⟨fun ⟨s, _, ⟨w, hw, hws⟩, hus⟩ ↦ ?_, fun hu ↦ ⟨LowerSet.Iic u,
      mem_joinIrreducibleSet_iff.mpr ((supIrred_lowerSet_iff _).mpr ⟨u, rfl⟩),
      ⟨u, hu, rfl⟩, le_rfl⟩⟩
    have hws' : LowerSet.Iic w = s := congrArg Subtype.val hws
    exact x.1.lower (LowerSet.mem_Iic_iff.mp (hws' ▸ hus)) hw
  rw [← germClosureImage_joinIrreducible_eq (T := LowerSet U)]
  ext s
  rw [mem_germClosureImage_iff]
  refine ⟨fun hs ↦ ⟨germClosureMap e ⟨s, hs⟩, hJoin ⟨s, hs⟩⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  rw [← (germClosureMap e).apply_symm_apply y, hJoin] at hy
  exact hy ▸ ((germClosureMap e).symm y).2

/-- Coincidence of `\widehat{G}(U)` with `\widehat{G}_{I_\downarrow(U)}` in `LowerSet U` for
any finite poset `U`. -/
theorem germHat_eq_germHatLatticeSet_lowerSet (U : Type*) [PartialOrder U] [Finite U] :
    germHatSet U = germHatLatticeSet (LowerSet U) := by
  have h1 : germHatSet U = germClosureSet U \ germLambdaSet U := by
    rw [germClosureSet_def, Set.union_sdiff_left,
      (disjoint_germLambdaSet_germHatSet U).symm.sdiff_eq_left]
  have h2 : germHatLatticeSet (LowerSet U) =
      germLatticeSet (LowerSet U) \ irrMeetClosure (LowerSet U) := by
    rw [germLatticeSet_eq_union, Set.union_sdiff_left,
      (disjoint_irrMeetClosure_germHatLatticeSet (T := LowerSet U)).symm.sdiff_eq_left]
  rw [h1, h2, germClosure_eq_germLatticeSet_lowerSet U, germLambda_eq_irrMeetClosure_lowerSet U]

private lemma Iic_lt_Iic_iff {U : Type*} [PartialOrder U] {a b : U} :
    LowerSet.Iic a < LowerSet.Iic b ↔ a < b := by
  rw [lt_iff_le_not_ge, lt_iff_le_not_ge, LowerSet.Iic_le, LowerSet.mem_Iic_iff,
    LowerSet.Iic_le, LowerSet.mem_Iic_iff]

/-- In `LowerSet U`, the lower join-irreducible step operator sends every principal lower set
`]., u]_U` to the strict principal lower set `]., u[_U`. -/
theorem irrLowerJoin_Iic_lowerSet {U : Type*} [PartialOrder U] [Finite U] (u : U) :
    irrLowerJoin (LowerSet.Iic u) = LowerSet.Iio u := by
  rw [irrLowerJoin_def]
  ext x
  rw [SetLike.mem_coe, mem_finset_sup_lowerSet_iff, SetLike.mem_coe, LowerSet.mem_Iio_iff]
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, mem_joinIrreducibleSet_iff, id_eq]
  refine ⟨fun ⟨s, ⟨hsIrr, hsLt⟩, hxs⟩ ↦ ?_, fun hxu ↦ ⟨LowerSet.Iic x,
    ⟨(supIrred_lowerSet_iff _).mpr ⟨x, rfl⟩, Iic_lt_Iic_iff.mpr hxu⟩,
    LowerSet.mem_Iic_iff.mpr le_rfl⟩⟩
  obtain ⟨w, rfl⟩ := (supIrred_lowerSet_iff s).mp hsIrr
  exact (LowerSet.mem_Iic_iff.mp hxs).trans_lt (Iic_lt_Iic_iff.mp hsLt)

private lemma mem_irrUpperMeet_lowerSet_iff {U : Type*} [PartialOrder U] [Finite U]
    (s : LowerSet U) (x : U) :
    x ∈ irrUpperMeet s ↔ ∀ w : U, s < LowerSet.Iic w → x ≤ w := by
  classical
  rw [irrUpperMeet_def]
  simp only [mem_finset_inf_lowerSet_iff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    mem_joinIrreducibleSet_iff]
  refine ⟨fun h w hw ↦ LowerSet.mem_Iic_iff.mp
    (h (LowerSet.Iic w) ⟨(supIrred_lowerSet_iff _).mpr ⟨w, rfl⟩, hw⟩), fun h e ⟨heIrr, heLt⟩ ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (supIrred_lowerSet_iff e).mp heIrr
  exact LowerSet.mem_Iic_iff.mpr (h w heLt)

/-- For any germ `u` of a finite poset `U`, the stabilization limit `\sigma^\infty(]., u[_U)`
in `LowerSet U` equals `]., \mathrm{cogerm}(u)]_U`. -/
theorem irrUpperMeetLimit_Iio_cogerm {U : Type*} [PartialOrder U] [Finite U]
    {u : U} (hu : IsGerm u) :
    irrUpperMeetLimit (LowerSet.Iio u) = LowerSet.Iic (cogerm hu) := by
  set u_hat := cogerm hu
  have huPair : IsGermPair u u_hat := cogerm_spec hu
  have hStepIio : irrUpperMeet (LowerSet.Iio u) = LowerSet.Iic u := by
    ext x
    rw [SetLike.mem_coe, mem_irrUpperMeet_lowerSet_iff, SetLike.mem_coe, LowerSet.mem_Iic_iff]
    refine ⟨fun h ↦ h u (lt_of_le_of_ne (fun _ hy ↦ hy.le) fun hEq ↦ ?_), fun hxu w hw ↦
      hxu.trans (huPair.isLUB_Iio.2 fun y hy ↦ LowerSet.mem_Iic_iff.mp (hw.le hy))⟩
    have huMem : u ∈ LowerSet.Iio u := hEq ▸ LowerSet.mem_Iic_iff.mpr le_rfl
    exact lt_irrefl u huMem
  have hInd : ∀ x : U, u ≤ x → x ≤ u_hat →
      irrUpperMeetLimit (LowerSet.Iic x) = LowerSet.Iic u_hat := by
    intro x
    induction x using WellFoundedGT.induction with
    | ind x ih =>
      intro hux hxu
      rcases eq_or_lt_of_le hxu with rfl | hxu_lt
      · refine irrUpperMeetLimit_of_eq (LowerSet.ext (Set.ext fun y ↦ ?_))
        rw [SetLike.mem_coe, mem_irrUpperMeet_lowerSet_iff, SetLike.mem_coe, LowerSet.mem_Iic_iff]
        exact ⟨fun h ↦ huPair.isGLB_Ioi.2 fun w hw ↦ h w (Iic_lt_Iic_iff.mpr hw),
          fun hyu w hw ↦ hyu.trans (Iic_lt_Iic_iff.mp hw).le⟩
      · obtain ⟨y, hyMem, hyMin⟩ :=
          wellFounded_lt.has_min (Set.Ioc x u_hat) ⟨u_hat, hxu_lt, le_rfl⟩
        have hyLeast : ∀ z ∈ Set.Ioc x u_hat, y ≤ z := fun z hz ↦
          huPair.isChain_Icc.le_of_not_gt ⟨hux.trans hz.1.le, hz.2⟩
            ⟨hux.trans hyMem.1.le, hyMem.2⟩ (fun hzy ↦ hyMin z hz hzy)
        have hStepX : irrUpperMeet (LowerSet.Iic x) = LowerSet.Iic y := by
          ext z
          rw [SetLike.mem_coe, mem_irrUpperMeet_lowerSet_iff, SetLike.mem_coe, LowerSet.mem_Iic_iff]
          refine ⟨fun h ↦ h y (Iic_lt_Iic_iff.mpr hyMem.1), fun hzy w hw ↦ hzy.trans ?_⟩
          have hxw : x < w := Iic_lt_Iic_iff.mp hw
          exact (huPair.le_or_gt_of_le (hux.trans hxw.le)).elim
            (fun hwu ↦ hyLeast w ⟨hxw, hwu⟩) (fun huw ↦ hyMem.2.trans huw.le)
        rw [← irrUpperMeetLimit_irrUpperMeet, hStepX]
        exact ih y hyMem.1 (hux.trans hyMem.1.le) hyMem.2
  rw [← irrUpperMeetLimit_irrUpperMeet, hStepIio]
  exact hInd u le_rfl huPair.le

/-- Canonical order isomorphism `G(U) ≃o G_{I_\downarrow(U)}` for any finite poset `U`. -/
noncomputable def germClosureIsoGermLatticeSetLowerSet
    (U : Type*) [PartialOrder U] [Finite U] :
    GermClosure U ≃o ↥(germLatticeSet (LowerSet U)) :=
  Set.orderIsoOfEq _ _ (germClosure_eq_germLatticeSet_lowerSet U)

end LowerSetGermClosure

section NonVacuity

private lemma fin2Prod_cases (x : Fin 2 × Fin 2) :
    x = (0, 0) ∨ x = (0, 1) ∨ x = (1, 0) ∨ x = (1, 1) := by
  have hAll : ∀ y : Fin 2 × Fin 2, y = (0, 0) ∨ y = (0, 1) ∨ y = (1, 0) ∨ y = (1, 1) := by decide
  exact hAll x

private lemma fin2Prod_supIrred_iff (x : Fin 2 × Fin 2) :
    SupIrred x ↔ x = (1, 0) ∨ x = (0, 1) := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases fin2Prod_cases x with rfl | rfl | rfl | rfl
    · exact absurd hx.not_isMin (not_not.mpr isMin_bot)
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exfalso
      have hSup : ((1, 0) : Fin 2 × Fin 2) ⊔ (0, 1) = (1, 1) := by decide
      rcases hx.2 hSup with hEq | hEq <;> exact absurd hEq (by decide)
  · rintro (rfl | rfl) <;>
    · refine ⟨fun hMin ↦ absurd (hMin bot_le) (by decide), fun b c hbc ↦ ?_⟩
      rcases fin2Prod_cases b with rfl | rfl | rfl | rfl <;>
        rcases fin2Prod_cases c with rfl | rfl | rfl | rfl <;>
        revert hbc <;> decide

private lemma fin2Prod_germLatticeSet_eq_univ :
    germLatticeSet (Fin 2 × Fin 2) = Set.univ := by
  let E := joinIrreducibleSet (Fin 2 × Fin 2)
  let e₁ : E :=
    ⟨(1, 0), mem_joinIrreducibleSet_iff.mpr ((fin2Prod_supIrred_iff _).mpr (Or.inl rfl))⟩
  let e₂ : E :=
    ⟨(0, 1), mem_joinIrreducibleSet_iff.mpr ((fin2Prod_supIrred_iff _).mpr (Or.inr rfl))⟩
  have hImg : germClosureImage E = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun t ↦ mem_germClosureImage_iff.mpr ?_
    rcases fin2Prod_cases t with rfl | rfl | rfl | rfl
    · exact ⟨⊥, germJoinMap_bot E⟩
    · exact ⟨germEmbed E e₂, germJoinMap_germEmbed E e₂⟩
    · exact ⟨germEmbed E e₁, germJoinMap_germEmbed E e₁⟩
    · refine ⟨⊤, le_antisymm le_top ?_⟩
      have h10 : ((1, 0) : Fin 2 × Fin 2) ≤ germJoinMap E ⊤ := by
        simpa using (germJoinMap E).monotone (le_top (a := germEmbed E e₁))
      have h01 : ((0, 1) : Fin 2 × Fin 2) ≤ germJoinMap E ⊤ := by
        simpa using (germJoinMap E).monotone (le_top (a := germEmbed E e₂))
      exact (by decide : ((1, 0) : Fin 2 × Fin 2) ⊔ (0, 1) = (1, 1)) ▸ sup_le h10 h01
  exact germClosureImage_joinIrreducible_eq.symm.trans hImg

private lemma not_isGermExtensible_fin2Prod_chain :
    ¬ IsGermExtensible ({(0, 0), (1, 0)} : Set (Fin 2 × Fin 2)) := by
  intro hExt
  let U₂ : Set (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
  let u₀ : U₂ := ⟨(0, 0), Or.inl rfl⟩
  let u₁ : U₂ := ⟨(1, 0), Or.inr rfl⟩
  have hu₀Pair : IsGermPair u₀ u₁ := by
    refine isGermPair_iff.mpr ⟨by decide,
      ⟨fun _ hx ↦ hx.le, fun w _ ↦ Subtype.mk_le_mk.mpr (bot_le : ((0, 0) : Fin 2 × Fin 2) ≤ w.1)⟩,
      ⟨fun _ hx ↦ hx.le, fun w _ ↦ ?_⟩, fun w _ ↦ ?_,
      fun w _ ↦ Or.inr (Subtype.mk_le_mk.mpr (bot_le : ((0, 0) : Fin 2 × Fin 2) ≤ w.1)),
      fun x _ y _ _ ↦ ?_⟩
    · rcases w with ⟨w, rfl | rfl⟩ <;> decide
    · rcases w with ⟨w, rfl | rfl⟩ <;> exact Or.inl (by decide)
    · rcases x with ⟨x, rfl | rfl⟩ <;> rcases y with ⟨y, rfl | rfl⟩ <;> decide
  exact not_le_of_gt (isGermExtensible_iff.mp hExt u₀ (isGerm_iff.mpr ⟨u₁, hu₀Pair⟩)) bot_le

/-- Non-vacuity check on the four-element Boolean lattice `T = Fin 2 × Fin 2`:
`U₁ = {(1, 0), (0, 1)}` is germ extensible with `\overline{G}(U₁) = Set.univ`,
`U₂ = {(0, 0), (1, 0)}` is not germ extensible, `germExtensibleBase {(1, 0), (0, 1), (1, 1)} = U₁`,
the intervals `[∅, \overline{G}(∅)]` and `[U₁, \overline{G}(U₁)]` are disjoint,
`\mathrm{Irr}(T) = U₁`, `\overline{G}(\mathrm{Irr}(T)) = G_T = Set.univ`, and
`G(T) = G_{I_\downarrow(T)}`. -/
theorem nonVacuity_fin2Prod :
    let U₁ : Set (Fin 2 × Fin 2) := {(1, 0), (0, 1)}
    let U₂ : Set (Fin 2 × Fin 2) := {(0, 0), (1, 0)}
    IsGermExtensible U₁ ∧ germClosureImage U₁ = Set.univ ∧ ¬ IsGermExtensible U₂ ∧
      germExtensibleBase {(1, 0), (0, 1), (1, 1)} = U₁ ∧
      Disjoint (Set.Icc (∅ : Set (Fin 2 × Fin 2)) (germClosureImage ∅))
        (Set.Icc U₁ (germClosureImage U₁)) ∧
      joinIrreducibleSet (Fin 2 × Fin 2) = U₁ ∧ germLatticeSet (Fin 2 × Fin 2) = Set.univ ∧
      germClosureSet (Fin 2 × Fin 2) = germLatticeSet (LowerSet (Fin 2 × Fin 2)) ∧
      Nonempty (GermClosure (Fin 2 × Fin 2) ≃o ↥(germLatticeSet (LowerSet (Fin 2 × Fin 2)))) := by
  intro U₁ U₂
  have hIrrEq : joinIrreducibleSet (Fin 2 × Fin 2) = U₁ :=
    Set.ext fun x ↦ (mem_joinIrreducibleSet_iff.trans (fin2Prod_supIrred_iff x))
  obtain ⟨hExtIrr, hImgIrr⟩ := joinIrreducible_isGermExtensible_and_image_eq (Fin 2 × Fin 2)
  rw [hIrrEq] at hExtIrr hImgIrr
  have hGtUniv : germLatticeSet (Fin 2 × Fin 2) = Set.univ := fin2Prod_germLatticeSet_eq_univ
  have hImgU₁ : germClosureImage U₁ = Set.univ := hImgIrr.trans hGtUniv
  have hU₁S : U₁ ⊆ ({(1, 0), (0, 1), (1, 1)} : Set (Fin 2 × Fin 2)) := by
    rintro x (rfl | rfl) <;> simp
  have hBaseEq : germExtensibleBase {(1, 0), (0, 1), (1, 1)} = U₁ :=
    (germExtensibleBase_unique hExtIrr hU₁S (hImgU₁ ▸ Set.subset_univ _)).symm
  have hNe : (∅ : Set (Fin 2 × Fin 2)) ≠ U₁ := fun h ↦ by
    have hMem : ((1, 0) : Fin 2 × Fin 2) ∈ (∅ : Set (Fin 2 × Fin 2)) := h ▸ Or.inl rfl
    exact Set.notMem_empty _ hMem
  exact ⟨hExtIrr, hImgU₁, not_isGermExtensible_fin2Prod_chain, hBaseEq,
    powerSet_interval_disjoint (isGermExtensible_iff.mpr fun r ↦ r.2.elim) hExtIrr hNe, hIrrEq,
    hGtUniv, germClosure_eq_germLatticeSet_lowerSet (Fin 2 × Fin 2),
    ⟨germClosureIsoGermLatticeSetLowerSet (Fin 2 × Fin 2)⟩⟩

/-- Non-vacuity check on the lower-set lattice `T = LowerSet V` of the three-element V-poset
`V = {x : Fin 2 × Fin 2 // x ≠ (0, 0)}`: all three components of the disjoint union
`G_T = E \sqcup (\Lambda E \setminus E) \sqcup \widehat{G}_T` are nonempty, and `E` is germ
extensible in `T` with `\overline{G}(E) = G_T`. -/
theorem nonVacuity_lowerSetVPoset :
    let V := {x : Fin 2 × Fin 2 // x ≠ (0, 0)}
    (joinIrreducibleSet (LowerSet V)).Nonempty ∧
      (irrMeetClosure (LowerSet V) \ joinIrreducibleSet (LowerSet V)).Nonempty ∧
      (germHatLatticeSet (LowerSet V)).Nonempty ∧
      IsGermExtensible (joinIrreducibleSet (LowerSet V)) ∧
      germClosureImage (joinIrreducibleSet (LowerSet V)) = germLatticeSet (LowerSet V) := by
  intro V
  let a : V := ⟨(1, 0), by decide⟩
  let b : V := ⟨(0, 1), by decide⟩
  let c : V := ⟨(1, 1), by decide⟩
  have hLUB : IsLUB (Set.Iio c) c := ⟨fun _ hx ↦ hx.le, fun u hu ↦
    show ((1, 0) : Fin 2 × Fin 2) ⊔ (0, 1) ≤ u.1 from sup_le
      (hu (show a < c from lt_iff_le_not_ge.mpr (by decide : a ≤ c ∧ ¬c ≤ a)))
      (hu (show b < c from lt_iff_le_not_ge.mpr (by decide : b ≤ c ∧ ¬c ≤ b)))⟩
  have hcGerm : IsGerm c := isGerm_of_isLUB_isGLB hLUB
    ⟨fun _ hx ↦ hx.le, fun u _ ↦ show u.1 ≤ (1, 1) from le_top⟩
  have hBotEq : (⊥ : LowerSet V) = lowerConeIn Set.univ := by
    ext ⟨u, hu⟩
    simp only [LowerSet.notMem_bot, SetLike.mem_coe, mem_lowerConeIn_iff, Set.mem_univ,
      forall_true_left, false_iff, not_forall]
    rcases fin2Prod_cases u with rfl | rfl | rfl | rfl
    · exact absurd rfl hu
    · exact ⟨a, Subtype.mk_le_mk.not.mpr (by decide)⟩
    · exact ⟨b, Subtype.mk_le_mk.not.mpr (by decide)⟩
    · exact ⟨a, Subtype.mk_le_mk.not.mpr (by decide)⟩
  have hSd : (⊥ : LowerSet V) ∈ irrMeetClosure (LowerSet V) \ joinIrreducibleSet (LowerSet V) :=
    ⟨(germLambda_eq_irrMeetClosure_lowerSet V) ▸ mem_germLambdaSet_iff.mpr ⟨Set.univ, hBotEq⟩,
      fun h ↦ (mem_joinIrreducibleSet_iff.mp h).not_isMin isMin_bot⟩
  obtain ⟨hExt, hImg⟩ := joinIrreducible_isGermExtensible_and_image_eq (LowerSet V)
  exact ⟨⟨LowerSet.Iic c, mem_joinIrreducibleSet_iff.mpr ((supIrred_lowerSet_iff _).mpr ⟨c, rfl⟩)⟩,
    ⟨⊥, hSd⟩, ⟨LowerSet.Iio c, (germHat_eq_germHatLatticeSet_lowerSet V) ▸
      mem_germHatSet_iff.mpr ⟨c, hcGerm, rfl⟩⟩, hExt, hImg⟩

end NonVacuity

end Papers.arxiv_2012_05171
