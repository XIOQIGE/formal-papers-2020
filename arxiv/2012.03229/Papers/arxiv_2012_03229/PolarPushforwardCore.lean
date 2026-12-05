module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Speleers, Deepesh Toshniwal, "A
   general class of $C^1$ smooth rational splines: Application to construction of exact ellipses
   and ellipsoids", arXiv:2012.03229, https://arxiv.org/abs/2012.03229. Original paper copyright
   (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03229.PolarTopMap

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Generic Polar Pushforward Away-From-Pole Calculus

Provides the unified preimage selector `genPreimage`, pushforward `genPushforward`, pullback
identity `genPushforward_eq_tpCombExt`, and away-from-pole Fréchet differentiability and derivative
continuity lemma `away_from_pole_hasFDerivWithinAt_and_continuous` shared by both single- and
double-pole pushforwards in `arXiv:2012.03229v1`.

## Source correspondence (`arXiv:2012.03229v1`)

* Section 3.1–3.2 (`conics_3d.tex:90-265`): `genPreimage`, `genPushforward`,
  `genPushforward_eq_tpCombExt`, `away_from_pole_hasFDerivWithinAt_and_continuous`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_03229

open Filter Set
open scoped Topology

/-! ### 1. Unified Pushforward Definitions and Pullback Compatibility -/

/-- Canonical preimage selector on `tpCombExt ... '' tpDomain segS segT` returning `(0, tPole)`
at `0`. -/
noncomputable def genPreimage {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2))
    (tPole : ℝ) (uv : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := by
  classical
  exact if uv = 0 then (0, tPole)
  else if h : uv ∈ tpCombExt segS segT hms Fctrl '' tpDomain segS segT then h.choose
  else (0, tPole)

theorem genPreimage_zero {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2)) (tPole : ℝ) :
    genPreimage segS segT hms Fctrl tPole 0 = (0, tPole) := by
  rw [genPreimage, ite_eq_left rfl]

theorem genPreimage_spec {ms mt : ℕ} (segS : Fin ms → NurbsSegment)
    (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2)) (tPole : ℝ)
    (htPole : tPole ∈ composedDomain segT 0) (hLs : 0 ≤ composedEnd segS 0)
    (hF0 : tpCombExt segS segT hms Fctrl (0, tPole) = 0)
    {uv : EuclideanSpace ℝ (Fin 2)}
    (hmem : uv ∈ tpCombExt segS segT hms Fctrl '' tpDomain segS segT) :
    genPreimage segS segT hms Fctrl tPole uv ∈ tpDomain segS segT ∧
      tpCombExt segS segT hms Fctrl (genPreimage segS segT hms Fctrl tPole uv) = uv := by
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 := (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, hLs⟩
  by_cases hy0 : uv = 0
  · subst hy0
    rw [genPreimage_zero]
    exact ⟨(mem_tpDomain_iff _ _ _).mpr ⟨h0S, htPole⟩, hF0⟩
  · classical
    rw [genPreimage, ite_eq_right hy0, dite_eq_left hmem]
    exact hmem.choose_spec

/-- Unified pushforward of tensor-product spline coefficients `c` along `tpCombExt ... Fctrl`,
vanishing outside the image of `tpDomain segS segT`. -/
noncomputable def genPushforward {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2))
    (tPole : ℝ) (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V)
    (uv : EuclideanSpace ℝ (Fin 2)) : V := by
  classical
  exact if uv ∈ tpCombExt segS segT hms Fctrl '' tpDomain segS segT then
    tpCombExt segS segT hms c (genPreimage segS segT hms Fctrl tPole uv)
  else 0

theorem genPushforward_def {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2))
    (tPole : ℝ) (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V)
    (uv : EuclideanSpace ℝ (Fin 2)) :
    genPushforward segS segT hms Fctrl tPole c uv =
      by
        classical
        exact if uv ∈ tpCombExt segS segT hms Fctrl '' tpDomain segS segT then
          tpCombExt segS segT hms c (genPreimage segS segT hms Fctrl tPole uv)
        else 0 := by
  classical
  rfl

theorem genPushforward_of_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2))
    (tPole : ℝ) (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V)
    {uv : EuclideanSpace ℝ (Fin 2)}
    (hmem : uv ∈ tpCombExt segS segT hms Fctrl '' tpDomain segS segT) :
    genPushforward segS segT hms Fctrl tPole c uv =
      tpCombExt segS segT hms c (genPreimage segS segT hms Fctrl tPole uv) := by
  rw [genPushforward, ite_eq_left hmem]

theorem genPushforward_of_not_mem {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2))
    (tPole : ℝ) (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V)
    {uv : EuclideanSpace ℝ (Fin 2)}
    (hmem : uv ∉ tpCombExt segS segT hms Fctrl '' tpDomain segS segT) :
    genPushforward segS segT hms Fctrl tPole c uv = 0 := by
  rw [genPushforward, ite_eq_right hmem]

theorem genPushforward_eq_tpCombExt {V : Type*} [AddCommGroup V] [Module ℝ V] {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms)
    (hsegS : ∀ i, (segS i).IsC1)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2))
    (tPole : ℝ) (htPole : tPole ∈ composedDomain segT 0)
    (hF0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms Fctrl (s, tPole) = 0)
    (hseam : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
      tpCombExt segS segT hms Fctrl st₁ = tpCombExt segS segT hms Fctrl st₂ →
        (st₁.2 = tPole ∧ st₂.2 = tPole) ∨
          (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
            (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
            (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0))))
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) {α : V}
    (hc_pole : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms c (s, tPole) = α)
    {s t : ℝ} (hs : s ∈ Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0))
    (ht : t ∈ composedDomain segT 0) :
    genPushforward segS segT hms Fctrl tPole c (tpCombExt segS segT hms Fctrl (s, t)) =
      tpCombExt segS segT hms c (s, t) := by
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  let F := tpCombExt segS segT hms Fctrl
  let C := tpCombExt segS segT hms c
  have hred : ∃ s' ∈ composedDomain segS 0,
      F (s, t) = F (s', t) ∧ C (s, t) = C (s', t) := by
    by_cases hneg : s < 0
    · refine ⟨s + composedEnd segS 0, (mem_composedDomain_iff _ _ _).mpr
        ⟨by linarith [hs.1], by linarith⟩, ?_, ?_⟩
      · exact (tpCombExt_add_period segS segT hms hsegS Fctrl
          ⟨hs.1.le, by linarith [hneg, hLs]⟩ t).symm
      · exact (tpCombExt_add_period segS segT hms hsegS c
          ⟨hs.1.le, by linarith [hneg, hLs]⟩ t).symm
    · by_cases hle : s ≤ composedEnd segS 0
      · exact ⟨s, (mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩, rfl, rfl⟩
      · refine ⟨s - composedEnd segS 0, (mem_composedDomain_iff _ _ _).mpr
          ⟨by linarith, by linarith [hs.2]⟩, ?_, ?_⟩
        · conv_lhs => rw [← sub_add_cancel s (composedEnd segS 0)]
          exact tpCombExt_add_period segS segT hms hsegS Fctrl
            ⟨by linarith [hs.1], by linarith [hs.2]⟩ t
        · conv_lhs => rw [← sub_add_cancel s (composedEnd segS 0)]
          exact tpCombExt_add_period segS segT hms hsegS c
            ⟨by linarith [hs.1], by linarith [hs.2]⟩ t
  obtain ⟨s', hs', hFs, hCs⟩ := hred
  have hst' : (s', t) ∈ tpDomain segS segT := (mem_tpDomain_iff _ _ _).mpr ⟨hs', ht⟩
  have hmem : F (s, t) ∈ F '' tpDomain segS segT := ⟨(s', t), hst', hFs.symm⟩
  rw [genPushforward_of_mem segS segT hms Fctrl tPole c hmem]
  have h0S : (0 : ℝ) ∈ composedDomain segS 0 :=
    (mem_composedDomain_iff _ _ _).mpr ⟨le_rfl, hLs.le⟩
  have hpre_mem := genPreimage_spec segS segT hms Fctrl tPole htPole hLs.le (hF0 0 h0S) hmem
  dsimp only [C] at hCs
  rcases hpre_eq : genPreimage segS segT hms Fctrl tPole (F (s, t)) with ⟨s₁, t₁⟩
  rw [hpre_eq] at hpre_mem
  rcases hseam _ hpre_mem.1 _ hst' (hpre_mem.2.trans hFs) with ⟨h2a, h2b⟩ | ⟨ht_eq, hs_case⟩
  · have hp1 : s₁ ∈ composedDomain segS 0 := ((mem_tpDomain_iff _ _ _).mp hpre_mem.1).1
    dsimp at h2a h2b
    subst h2a; subst h2b
    rw [hc_pole s₁ hp1, hCs, hc_pole s' hs']
  · dsimp at ht_eq hs_case
    subst ht_eq
    rw [hCs]
    rcases hs_case with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · simpa only [zero_add] using
        (tpCombExt_add_period segS segT hms hsegS c (s := 0) ⟨by linarith, hLs.le⟩ t₁).symm
    · simpa only [zero_add] using
        tpCombExt_add_period segS segT hms hsegS c (s := 0) ⟨by linarith, hLs.le⟩ t₁

theorem continuousOn_tpCombExt_box {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ms mt : ℕ} (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment)
    (hms : 0 < ms) (hmt : 0 < mt) (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → V) :
    ContinuousOn (tpCombExt segS segT hms c)
      (Set.Ioo (-(composedEnd segS 0)) (2 * composedEnd segS 0) ×ˢ composedDomain segT 0) :=
  fun _ h ↦ (tpCombExt_hasFDerivWithinAt segS segT hms hmt hsegS hsegT c h.1 h.2).continuousWithinAt

/-! ### 2. Away-From-Pole Derivative and Continuity -/

/-- Away-from-pole Fréchet differentiability and continuity of `fderivWithin` for
`genPushforward`. -/
theorem away_from_pole_hasFDerivWithinAt_and_continuous {ms mt : ℕ}
    (segS : Fin ms → NurbsSegment) (segT : Fin mt → NurbsSegment) (hms : 0 < ms) (hmt : 0 < mt)
    (hsegS : ∀ i, (segS i).IsC1) (hsegT : ∀ j, (segT j).IsC1)
    (Fctrl : Fin (etaTotal segS) × Fin (mdbDim segT) → EuclideanSpace ℝ (Fin 2))
    (tPole : ℝ) (htPole : tPole ∈ composedDomain segT 0)
    (hF0 : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms Fctrl (s, tPole) = 0)
    (hseam : ∀ st₁ ∈ tpDomain segS segT, ∀ st₂ ∈ tpDomain segS segT,
      tpCombExt segS segT hms Fctrl st₁ = tpCombExt segS segT hms Fctrl st₂ →
        (st₁.2 = tPole ∧ st₂.2 = tPole) ∨
          (st₁.2 = st₂.2 ∧ (st₁.1 = st₂.1 ∨
            (st₁.1 = 0 ∧ st₂.1 = composedEnd segS 0) ∨
            (st₁.1 = composedEnd segS 0 ∧ st₂.1 = 0))))
    (hdet_pos : ∀ s ∈ composedDomain segS 0, ∀ t ∈ composedDomain segT 0, t ≠ tPole →
      polarDet (tpCombDerivS segS segT hms Fctrl (s, t))
        (tpCombDerivT segS segT hms Fctrl (s, t)) ≠ 0)
    (hUd : UniqueDiffOn ℝ (tpCombExt segS segT hms Fctrl '' tpDomain segS segT))
    (c : Fin (etaTotal segS) × Fin (mdbDim segT) → ℝ) {α : ℝ}
    (hc_pole : ∀ s ∈ composedDomain segS 0, tpCombExt segS segT hms c (s, tPole) = α)
    {s₀ t₀ : ℝ} (hs₀ : s₀ ∈ composedDomain segS 0) (ht₀ : t₀ ∈ composedDomain segT 0)
    (tIcc tOpen : Set ℝ) (htIcc_sub : tIcc ⊆ composedDomain segT 0) (htIcc_cp : IsCompact tIcc)
    (htOpen_op : IsOpen tOpen) (ht₀_open : t₀ ∈ tOpen)
    (ht_inter : composedDomain segT 0 ∩ tOpen ⊆ tIcc) (htIcc_ne : ∀ t ∈ tIcc, t ≠ tPole) :
    HasFDerivWithinAt (genPushforward segS segT hms Fctrl tPole c)
        ((polarJacobianMap (tpCombDerivS segS segT hms c (s₀, t₀))
            (tpCombDerivT segS segT hms c (s₀, t₀))).comp
          (polarJacobianInv (tpCombDerivS segS segT hms Fctrl (s₀, t₀))
            (tpCombDerivT segS segT hms Fctrl (s₀, t₀))))
        (tpCombExt segS segT hms Fctrl '' tpDomain segS segT)
        (tpCombExt segS segT hms Fctrl (s₀, t₀)) ∧
      ContinuousWithinAt
        (fderivWithin ℝ (genPushforward segS segT hms Fctrl tPole c)
          (tpCombExt segS segT hms Fctrl '' tpDomain segS segT))
        (tpCombExt segS segT hms Fctrl '' tpDomain segS segT)
        (tpCombExt segS segT hms Fctrl (s₀, t₀)) := by
  classical
  have hLs := origin_lt_composedEnd segS 0 hms hsegS
  let L := composedEnd segS 0
  let F := tpCombExt segS segT hms Fctrl
  let Ωhat := F '' tpDomain segS segT
  let D_ext : Set (ℝ × ℝ) := Set.Ioo (-L) (2 * L) ×ˢ composedDomain segT 0
  let sIcc := Set.Icc (s₀ - L / 3) (s₀ + L / 3)
  let sOpen := Set.Ioo (s₀ - L / 3) (s₀ + L / 3)
  let K : Set (ℝ × ℝ) := sIcc ×ˢ tIcc
  let U : Set (ℝ × ℝ) := sOpen ×ˢ tOpen
  have hs₀_vals := (mem_composedDomain_iff _ _ _).mp hs₀
  have hK_sub_D : K ⊆ D_ext := by
    rintro ⟨s, t⟩ ⟨⟨hs1, hs2⟩, ht⟩
    refine ⟨⟨?_, ?_⟩, htIcc_sub ht⟩
    · linarith [hs₀_vals.1]
    · linarith [hs₀_vals.2]
  have hK_cp : IsCompact K := isCompact_Icc.prod htIcc_cp
  have hp₀_mem_K : (s₀, t₀) ∈ K :=
    ⟨⟨by linarith, by linarith⟩, ht_inter ⟨ht₀, ht₀_open⟩⟩
  have hshift_period : ∀ st ∈ K, ∃ s' ∈ composedDomain segS 0,
      F st = F (s', st.2) ∧
      ((st.1 ∈ Set.Ioo (-L) 0 ∧ s' = st.1 + L) ∨
       (st.1 ∈ composedDomain segS 0 ∧ s' = st.1) ∨
       (st.1 ∈ Set.Ioo L (2 * L) ∧ s' = st.1 - L)) := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    have hD := hK_sub_D ⟨hs, ht⟩
    by_cases hneg : s < 0
    · have hs' : s + L ∈ composedDomain segS 0 := by
        rw [mem_composedDomain_iff]; exact ⟨by linarith [hD.1.1], by linarith⟩
      refine ⟨s + L, hs', (tpCombExt_add_period segS segT hms hsegS Fctrl
        ⟨hD.1.1.le, by linarith [hneg, hLs]⟩ t).symm, Or.inl ⟨⟨hD.1.1, hneg⟩, rfl⟩⟩
    · by_cases hle : s ≤ L
      · have hs' : s ∈ composedDomain segS 0 :=
          (mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩
        exact ⟨s, hs', rfl, Or.inr (Or.inl ⟨hs', rfl⟩)⟩
      · have hs' : s - L ∈ composedDomain segS 0 := by
          rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hD.1.2]⟩
        refine ⟨s - L, hs', ?_, Or.inr (Or.inr ⟨⟨not_le.mp hle, hD.1.2⟩, rfl⟩)⟩
        conv_lhs => rw [← sub_add_cancel s L]
        exact tpCombExt_add_period segS segT hms hsegS Fctrl
          ⟨by linarith [hD.1.1], by linarith [hD.1.2]⟩ t
  have hK_inj : Set.InjOn F K := by
    rintro ⟨s₁, t₁⟩ h1 ⟨s₂, t₂⟩ h2 hFeq
    obtain ⟨s₁', hs₁', hF1, hc1⟩ := hshift_period (s₁, t₁) h1
    obtain ⟨s₂', hs₂', hF2, hc2⟩ := hshift_period (s₂, t₂) h2
    have h1D := (mem_tpDomain_iff segS segT (s₁', t₁)).mpr ⟨hs₁', htIcc_sub h1.2⟩
    have h2D := (mem_tpDomain_iff segS segT (s₂', t₂)).mpr ⟨hs₂', htIcc_sub h2.2⟩
    rcases hseam _ h1D _ h2D (hF1.symm.trans (hFeq.trans hF2)) with ⟨ha, _⟩ | ⟨ht_eq, hs_case⟩
    · exact absurd ha (htIcc_ne t₁ h1.2)
    · dsimp at ht_eq hs_case
      have hdist_s : |s₁ - s₂| ≤ (2 / 3) * L := by
        have hb1 := h1.1; have hb2 := h2.1
        rw [abs_le]; constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
      have hs_eq : s₁ = s₂ := by
        rcases hs_case with hsame | ⟨h0, hL⟩ | ⟨hL, h0⟩
        · rcases hc1 with ⟨⟨_, _⟩, rfl⟩ | ⟨_, rfl⟩ | ⟨⟨_, _⟩, rfl⟩ <;>
            rcases hc2 with ⟨⟨_, _⟩, rfl⟩ | ⟨_, rfl⟩ | ⟨⟨_, _⟩, rfl⟩ <;>
            linarith [abs_le.mp hdist_s]
        · exfalso
          rcases hc1 with ⟨⟨h1a, h1b⟩, h1e⟩ | ⟨_, rfl⟩ | ⟨⟨h1a, h1b⟩, h1e⟩ <;>
            rcases hc2 with ⟨⟨h2a, h2b⟩, h2e⟩ | ⟨_, rfl⟩ | ⟨⟨h2a, h2b⟩, h2e⟩ <;>
            linarith [abs_le.mp hdist_s]
        · exfalso
          rcases hc1 with ⟨⟨h1a, h1b⟩, h1e⟩ | ⟨_, rfl⟩ | ⟨⟨h1a, h1b⟩, h1e⟩ <;>
            rcases hc2 with ⟨⟨h2a, h2b⟩, h2e⟩ | ⟨_, rfl⟩ | ⟨⟨h2a, h2b⟩, h2e⟩ <;>
            linarith [abs_le.mp hdist_s]
      exact Prod.ext hs_eq ht_eq
  let M : Set (ℝ × ℝ) := {st ∈ tpDomain segS segT |
    st ∉ U ∧ (st.1 + L, st.2) ∉ U ∧ (st.1 - L, st.2) ∉ U}
  have hM_cp : IsCompact M := by
    have htp_cp : IsCompact (tpDomain segS segT) := by
      rw [tpDomain_def, composedDomain_def, composedDomain_def]
      exact isCompact_Icc.prod isCompact_Icc
    have hU_open : IsOpen U := isOpen_Ioo.prod htOpen_op
    have hcl0 : IsClosed Uᶜ := hU_open.isClosed_compl
    have hcl1 : IsClosed ((fun st : ℝ × ℝ ↦ (st.1 + L, st.2)) ⁻¹' Uᶜ) :=
      hcl0.preimage ((continuous_fst.add continuous_const).prodMk continuous_snd)
    have hcl2 : IsClosed ((fun st : ℝ × ℝ ↦ (st.1 - L, st.2)) ⁻¹' Uᶜ) :=
      hcl0.preimage ((continuous_fst.sub continuous_const).prodMk continuous_snd)
    exact htp_cp.of_isClosed_subset
      (htp_cp.isClosed.inter (hcl0.inter (hcl1.inter hcl2)))
      (fun st hst ↦ hst.1)
  have hF_cont_D : ContinuousOn F D_ext :=
    continuousOn_tpCombExt_box segS segT hms hmt hsegS hsegT Fctrl
  have hF_cont_tp : ContinuousOn F (tpDomain segS segT) :=
    hF_cont_D.mono fun _ h ↦ by
      rw [mem_tpDomain_iff, mem_composedDomain_iff] at h
      exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩
  have hFM_closed : IsClosed (F '' M) :=
    (hM_cp.image_of_continuousOn (hF_cont_tp.mono fun _ h ↦ h.1)).isClosed
  have hsub_K : Ωhat ∩ (F '' M)ᶜ ⊆ F '' K := by
    rintro y ⟨⟨⟨s, t⟩, hst, rfl⟩, hyM⟩
    have hnotM : ¬ ((s, t) ∈ M) := fun h ↦ hyM ⟨(s, t), h, rfl⟩
    have hn : ¬ ((s, t) ∉ U ∧ (s + L, t) ∉ U ∧ (s - L, t) ∉ U) := fun h ↦ hnotM ⟨hst, h⟩
    rw [mem_tpDomain_iff] at hst
    by_cases h0 : (s, t) ∈ U
    · exact ⟨(s, t), ⟨⟨h0.1.1.le, h0.1.2.le⟩, ht_inter ⟨hst.2, h0.2⟩⟩, rfl⟩
    · by_cases h1 : (s + L, t) ∈ U
      · have hs1 : s ∈ Set.Icc (-L) L := by
          rw [mem_composedDomain_iff] at hst; exact ⟨by linarith [hst.1.1], hst.1.2⟩
        refine ⟨(s + L, t), ⟨⟨h1.1.1.le, h1.1.2.le⟩, ht_inter ⟨hst.2, h1.2⟩⟩, ?_⟩
        exact tpCombExt_add_period segS segT hms hsegS Fctrl hs1 t
      · have h2 : (s - L, t) ∈ U := by tauto
        have hs1 : s - L ∈ Set.Icc (-L) L := by
          rw [mem_composedDomain_iff] at hst; exact ⟨by linarith [hst.1.1], by linarith [hst.1.2]⟩
        refine ⟨(s - L, t), ⟨⟨h2.1.1.le, h2.1.2.le⟩, ht_inter ⟨hst.2, h2.2⟩⟩, ?_⟩
        conv_rhs => rw [← sub_add_cancel s L]
        exact (tpCombExt_add_period segS segT hms hsegS Fctrl hs1 t).symm
  have havoid_M : ∀ st ∈ U ∩ D_ext, F st ∉ F '' M := by
    rintro ⟨s, t⟩ ⟨⟨hsU, htU⟩, ⟨hsD, htD⟩⟩ ⟨⟨s', t'⟩, ⟨hst', ⟨hn0, hn1, hn2⟩⟩, hFeq⟩
    have hs_pos : s ∈ Set.Ioo (-L) (2 * L) := hsD
    have hred1 : ∃ s₁ ∈ composedDomain segS 0, F (s, t) = F (s₁, t) ∧
        ((s < 0 ∧ s₁ = s + L) ∨ (0 ≤ s ∧ s ≤ L ∧ s₁ = s) ∨ (L < s ∧ s₁ = s - L)) := by
      by_cases hneg : s < 0
      · have hs1 : s + L ∈ composedDomain segS 0 := by
          rw [mem_composedDomain_iff]; exact ⟨by linarith [hs_pos.1], by linarith⟩
        exact ⟨s + L, hs1, (tpCombExt_add_period segS segT hms hsegS Fctrl
          ⟨hs_pos.1.le, by linarith [hneg, hLs]⟩ t).symm, Or.inl ⟨hneg, rfl⟩⟩
      · by_cases hle : s ≤ L
        · exact ⟨s, (mem_composedDomain_iff _ _ _).mpr ⟨not_lt.mp hneg, hle⟩,
            rfl, Or.inr (Or.inl ⟨not_lt.mp hneg, hle, rfl⟩)⟩
        · have hs1 : s - L ∈ composedDomain segS 0 := by
            rw [mem_composedDomain_iff]; exact ⟨by linarith, by linarith [hs_pos.2]⟩
          refine ⟨s - L, hs1, ?_, Or.inr (Or.inr ⟨not_le.mp hle, rfl⟩)⟩
          conv_lhs => rw [← sub_add_cancel s L]
          exact tpCombExt_add_period segS segT hms hsegS Fctrl
            ⟨by linarith [hs_pos.1], by linarith [hs_pos.2]⟩ t
    obtain ⟨s₁, hs₁, hF1, hc1⟩ := hred1
    have ht_icc : t ∈ tIcc := ht_inter ⟨htD, htU⟩
    rcases hseam (s', t') hst' (s₁, t) ((mem_tpDomain_iff _ _ _).mpr ⟨hs₁, htD⟩)
        (hFeq.trans hF1) with ⟨_, hb⟩ | ⟨ht_eq, hs_case⟩
    · exact absurd hb (htIcc_ne t ht_icc)
    · dsimp at ht_eq hs_case
      rw [ht_eq] at hn0 hn1 hn2
      rcases hs_case with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hc1 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩
        · exact hn2 ⟨⟨by linarith [hsU.1], by linarith [hsU.2]⟩, htU⟩
        · exact hn0 ⟨hsU, htU⟩
        · exact hn1 ⟨⟨by linarith [hsU.1], by linarith [hsU.2]⟩, htU⟩
      · rcases hc1 with ⟨hs_neg, h1⟩ | ⟨_, _, rfl⟩ | ⟨_, h1⟩
        · linarith [hs_pos.1]
        · exact hn1 ⟨⟨by linarith [hsU.1], by linarith [hsU.2]⟩, htU⟩
        · linarith [hs_pos.2]
      · rcases hc1 with ⟨hs_neg, h1⟩ | ⟨_, _, rfl⟩ | ⟨hs_gt, h1⟩
        · linarith [hs_pos.1]
        · exact hn2 ⟨⟨by linarith [hsU.1], by linarith [hsU.2]⟩, htU⟩
        · linarith
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun y ↦
    if h : y ∈ F '' K then h.choose else (0, tPole)
  have hψ_spec : ∀ y ∈ F '' K, ψ y ∈ K ∧ F (ψ y) = y := fun y hy ↦ by
    dsimp only [ψ]; rw [dite_eq_left hy]; exact hy.choose_spec
  have hψ_eq_of_mem : ∀ st ∈ K, ψ (F st) = st := fun st hst ↦
    hK_inj (hψ_spec (F st) ⟨st, hst, rfl⟩).1 hst (hψ_spec (F st) ⟨st, hst, rfl⟩).2
  have hψ_cont : ContinuousOn ψ (F '' K) := by
    intro y hy
    obtain ⟨p, hp, rfl⟩ := hy
    rw [ContinuousWithinAt, hψ_eq_of_mem p hp, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let K_out := K \ Metric.ball p ε
    have hK_out_cp : IsCompact K_out := hK_cp.diff Metric.isOpen_ball
    have hFK_out_cl : IsClosed (F '' K_out) :=
      (hK_out_cp.image_of_continuousOn (hF_cont_D.mono fun _ h ↦ hK_sub_D h.1)).isClosed
    have hy_not_out : F p ∉ F '' K_out := by
      rintro ⟨q, ⟨hqK, hq_out⟩, hFq⟩
      have hqp : q = p := hK_inj hqK hp hFq
      subst hqp
      exact hq_out (Metric.mem_ball_self hε)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hFK_out_cl.isOpen_compl (F p) hy_not_out
    refine ⟨δ, hδ, fun y' hy' hdist ↦ ?_⟩
    have hy'_not : y' ∉ F '' K_out := hball (Metric.mem_ball.mpr hdist)
    have hψ_mem := hψ_spec y' hy'
    by_contra hnot_ball
    rw [not_lt] at hnot_ball
    exact hy'_not ⟨ψ y', ⟨hψ_mem.1, fun hm ↦ not_lt_of_ge hnot_ball (Metric.mem_ball.mp hm)⟩,
      hψ_mem.2⟩
  have hnhd_FK : ∀ y ∈ Ωhat ∩ (F '' M)ᶜ, F '' K ∈ 𝓝[Ωhat] y := fun y hy ↦
    mem_nhdsWithin.mpr ⟨(F '' M)ᶜ, hFM_closed.isOpen_compl, hy.2, fun _ h ↦ hsub_K ⟨h.2, h.1⟩⟩
  have hdet_K : ∀ st ∈ K, polarDet (tpCombDerivS segS segT hms Fctrl st)
      (tpCombDerivT segS segT hms Fctrl st) ≠ 0 := by
    rintro ⟨s, t⟩ hst
    have ht_ne : t ≠ tPole := htIcc_ne t hst.2
    obtain ⟨s', hs', _, hc'⟩ := hshift_period (s, t) hst
    have hd := hdet_pos s' hs' t (htIcc_sub hst.2) ht_ne
    rcases hc' with ⟨⟨h1, h2⟩, rfl⟩ | ⟨_, rfl⟩ | ⟨⟨h1, h2⟩, rfl⟩
    · rwa [← tpCombDerivS_add_period segS segT hms hsegS Fctrl ⟨h1, by linarith [h2, hLs]⟩ t,
        ← tpCombDerivT_add_period segS segT hms hsegS Fctrl ⟨h1.le, by linarith [h2, hLs]⟩ t]
    · exact hd
    · have hI : s - L ∈ Set.Ioo (-L) L := ⟨by linarith, by linarith [h2]⟩
      have hIc : s - L ∈ Set.Icc (-L) L := ⟨hI.1.le, hI.2.le⟩
      have hS := tpCombDerivS_add_period segS segT hms hsegS Fctrl hI t
      have hT := tpCombDerivT_add_period segS segT hms hsegS Fctrl hIc t
      rw [sub_add_cancel] at hS hT
      rwa [hS, hT]
  have hf_on_FK : ∀ y ∈ Ωhat ∩ (F '' M)ᶜ,
      HasFDerivWithinAt (genPushforward segS segT hms Fctrl tPole c)
        ((polarJacobianMap (tpCombDerivS segS segT hms c (ψ y))
            (tpCombDerivT segS segT hms c (ψ y))).comp
          (polarJacobianInv (tpCombDerivS segS segT hms Fctrl (ψ y))
            (tpCombDerivT segS segT hms Fctrl (ψ y))))
        Ωhat y := by
    intro y hy
    have hyFK : y ∈ F '' K := hsub_K hy
    have hψy := hψ_spec y hyFK
    have hψD := hK_sub_D hψy.1
    have hFd : HasFDerivWithinAt F
        (polarJacobianMap (tpCombDerivS segS segT hms Fctrl (ψ y))
          (tpCombDerivT segS segT hms Fctrl (ψ y)))
        D_ext (ψ y) :=
      tpCombExt_hasFDerivWithinAt segS segT hms hmt hsegS hsegT Fctrl hψD.1 hψD.2
    have hψ_deriv_FK : HasFDerivWithinAt ψ
        (polarJacobianInv (tpCombDerivS segS segT hms Fctrl (ψ y))
          (tpCombDerivT segS segT hms Fctrl (ψ y)))
        (F '' K) y :=
      hasFDerivWithinAt_of_continuousWithinAt_leftInverse hψy.2 rfl
        (polarJacobianInv_comp_map (hdet_K (ψ y) hψy.1)) hFd
        (hψ_cont y hyFK)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun y' hy' ↦
          ⟨hK_sub_D (hψ_spec y' hy').1, (hψ_spec y' hy').2⟩)
    have hCd : HasFDerivWithinAt (tpCombExt segS segT hms c)
        (polarJacobianMap (tpCombDerivS segS segT hms c (ψ y))
          (tpCombDerivT segS segT hms c (ψ y)))
        D_ext (ψ y) :=
      tpCombExt_hasFDerivWithinAt segS segT hms hmt hsegS hsegT c hψD.1 hψD.2
    have hcomp_FK := hCd.comp y hψ_deriv_FK fun y' hy' ↦ hK_sub_D (hψ_spec y' hy').1
    have hcongr_FK : (fun y' ↦ tpCombExt segS segT hms c (ψ y')) =ᶠ[𝓝[F '' K] y]
        genPushforward segS segT hms Fctrl tPole c := by
      refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun y' hy' ↦ ?_
      have hψy' := hψ_spec y' hy'
      have hψD' := hK_sub_D hψy'.1
      conv_rhs => rw [← hψy'.2]
      exact (genPushforward_eq_tpCombExt segS segT hms hsegS Fctrl tPole htPole hF0
        hseam c hc_pole hψD'.1 hψD'.2).symm
    have hcomp_congr := hcomp_FK.congr_of_eventuallyEq hcongr_FK.symm (by
      conv_lhs => rw [← hψy.2]
      exact genPushforward_eq_tpCombExt segS segT hms hsegS Fctrl tPole htPole hF0
        hseam c hc_pole hψD.1 hψD.2)
    exact hcomp_congr.mono_of_mem_nhdsWithin (hnhd_FK y hy)
  have hp₀_U : (s₀, t₀) ∈ U ∩ D_ext :=
    ⟨⟨⟨by linarith, by linarith⟩, ht₀_open⟩, hK_sub_D hp₀_mem_K⟩
  have hy₀_mem : F (s₀, t₀) ∈ Ωhat ∩ (F '' M)ᶜ :=
    ⟨⟨(s₀, t₀), (mem_tpDomain_iff _ _ _).mpr ⟨hs₀, ht₀⟩, rfl⟩, havoid_M (s₀, t₀) hp₀_U⟩
  have hd_y₀ := hf_on_FK (F (s₀, t₀)) hy₀_mem
  rw [hψ_eq_of_mem (s₀, t₀) hp₀_mem_K] at hd_y₀
  refine ⟨hd_y₀, ?_⟩
  let G : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun st ↦
    (polarJacobianMap (tpCombDerivS segS segT hms c st) (tpCombDerivT segS segT hms c st)).comp
      (polarJacobianInv (tpCombDerivS segS segT hms Fctrl st)
        (tpCombDerivT segS segT hms Fctrl st))
  have hG_cont : ContinuousOn G K := by
    have hS_c := (continuousOn_tpCombDerivS segS segT hms hmt hsegS hsegT c).mono hK_sub_D
    have hT_c := (continuousOn_tpCombDerivT segS segT hms hmt hsegS hsegT c).mono hK_sub_D
    have hS_F := (continuousOn_tpCombDerivS segS segT hms hmt hsegS hsegT Fctrl).mono hK_sub_D
    have hT_F := (continuousOn_tpCombDerivT segS segT hms hmt hsegS hsegT Fctrl).mono hK_sub_D
    have hInv := continuousOn_polarJacobianInv_comp hS_F hT_F hdet_K
    have hMap := continuousOn_polarJacobianMap hS_c hT_c
    exact (ContinuousLinearMap.compL ℝ
      (EuclideanSpace ℝ (Fin 2)) (ℝ × ℝ) ℝ).continuous₂.comp_continuousOn (hMap.prodMk hInv)
  have hcomp_cont : ContinuousWithinAt (fun y ↦ G (ψ y)) Ωhat (F (s₀, t₀)) := by
    have hG_at := hG_cont (ψ (F (s₀, t₀))) (hψ_spec (F (s₀, t₀)) (hsub_K hy₀_mem)).1
    exact (hG_at.comp (hψ_cont (F (s₀, t₀)) (hsub_K hy₀_mem))
      fun y' hy' ↦ (hψ_spec y' hy').1).mono_of_mem_nhdsWithin (hnhd_FK (F (s₀, t₀)) hy₀_mem)
  have hev_fderiv : fderivWithin ℝ (genPushforward segS segT hms Fctrl tPole c) Ωhat =ᶠ[𝓝[Ωhat]
      (F (s₀, t₀))] fun y ↦ G (ψ y) := by
    filter_upwards [mem_nhdsWithin.mpr ⟨(F '' M)ᶜ, hFM_closed.isOpen_compl, hy₀_mem.2,
      fun _ h ↦ h⟩] with y hy
    exact (hf_on_FK y ⟨hy.2, hy.1⟩).fderivWithin (hUd y hy.2)
  exact hcomp_cont.congr_of_eventuallyEq hev_fderiv
    ((hf_on_FK (F (s₀, t₀)) hy₀_mem).fderivWithin (hUd (F (s₀, t₀)) hy₀_mem.1))

end Papers.arxiv_2012_03229
