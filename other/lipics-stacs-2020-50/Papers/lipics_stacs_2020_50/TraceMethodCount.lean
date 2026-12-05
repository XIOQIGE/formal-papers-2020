module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhanth Mohanty, Ryan O'Donnell, and Pedro
   Paredes, "The SDP Value for Random Two-Eigenvalue CSPs", lipics-stacs-2020-50, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2020.50. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2020_50.TraceMethodBlocks

/-!
# Trace Method: Linkage Counting Bound (Lemma 83)

This module proves **Lemma 83** (`card_linkages_le`) by combining canonicalization
(`Proposition 86`), fixed-length block-skeleton decomposition, and prefix-fiber induction over
fresh, boundary, and stale blocks.
-/

public section

namespace Papers.lipics_stacs_2020_50

open scoped BigOperators
open Matrix SimpleGraph Filter Topology

/-- **Lemma 83**: For any loopless atoms `A`, `1 ≤ k`, `1 ≤ ℓ`, `4k(ℓ + 1) < n`, and any `C₀ ≥ 1`,
`ρhat ≥ 1` with `∀ s, deltaCount A s ≤ C₀ * ρhat ^ s`, the number of valid, internally
`ℓ`-tangle-free, singleton-free linkages with `f` fresh steps and `b` boundary steps is at most
`n ^ (f + 1) * r * (12 * (M + 1) ^ 2 * K_fresh) ^ (4 * k + 3 * b) * ρhat ^ ((f : ℝ) / 2)`,
where `M = 4 * k * (ℓ + 1)` and `K_fresh = C₀ * (r + c + 1) ^ 3`. -/
theorem card_linkages_le {r c n k ℓ : ℕ} {A : Fin c → Matrix (Fin r) (Fin r) ℝ}
    (hdiag : ∀ j i, A j i i = 0) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hsmall : 4 * k * (ℓ + 1) < n)
    {C₀ ρhat : ℝ} (hC₀ : 1 ≤ C₀) (hρ : 1 ≤ ρhat)
    (hdelta : ∀ s : ℕ, deltaCount A s ≤ C₀ * ρhat ^ s) (f b : ℕ) :
    ((@Finset.filter _ (fun C : Linkage A n k ℓ ↦
      C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree ∧
      C.freshCount hk = f ∧ C.boundaryCount hk = b)
      (Classical.decPred _) Finset.univ).card : ℝ) ≤
    ((n : ℝ) ^ (f + 1)) * (r : ℝ) *
      ((((12 * (4 * k * (ℓ + 1) + 1) ^ 2 : ℕ) : ℝ) *
        (C₀ * (((r + c + 1 : ℕ) : ℝ) ^ 3))) ^ (4 * k + 3 * b)) *
      ρhat ^ ((f : ℝ) / 2) := by
  classical
  let M := 4 * k * (ℓ + 1)
  let segLen := 2 * (ℓ + 1)
  let Bmax := 4 * k + 3 * b
  let K_fresh : ℝ := C₀ * (((r + c + 1 : ℕ) : ℝ) ^ 3)
  have hK_ge1 : 1 ≤ K_fresh := by
    have hrc : (1 : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r + c + 1)
    have hpow : (1 : ℝ) ≤ ((r + c + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hrc
    dsimp [K_fresh]; nlinarith
  have hρ_pos : 0 < ρhat := by linarith
  let Lkgs := Finset.univ.filter fun C : Linkage A n k ℓ ↦
    C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree ∧
    C.freshCount hk = f ∧ C.boundaryCount hk = b
  let LkgsC := Finset.univ.filter fun C : Linkage A n k ℓ ↦
    C.IsCanonical hk ∧ C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree ∧
    C.freshCount hk = f ∧ C.boundaryCount hk = b
  -- Step 1 (Proposition 86): `Lkgs.card ≤ n ^ (f + 1) * LkgsC.card`.
  have hprop86 : Lkgs.card ≤ n ^ (f + 1) * LkgsC.card := by
    have hmaps : ∀ C ∈ Lkgs, C.canonicalize hk hsmall ∈ LkgsC := by
      intro C hC
      obtain ⟨hval, htf, hsf, hf, hb⟩ := (Finset.mem_filter.mp hC).2
      obtain ⟨hcan, _, _, hv', ht', hs', hf', hb'⟩ := C.canonicalize_preserves hk hsmall
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcan, hv' hval, ht' htf, hs' hsf,
        hf'.trans hf, hb'.trans hb⟩
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := Lkgs) (t := LkgsC)
      (g := fun C ↦ C.canonicalize hk hsmall)
    have hfilt : Lkgs.filter (fun C ↦ C.canonicalize hk hsmall ∈ LkgsC) = Lkgs :=
      Finset.filter_true_of_mem hmaps
    rw [hfilt] at hfib
    rw [← hfib]
    calc ∑ C₀ ∈ LkgsC, (Lkgs.filter fun C ↦ C.canonicalize hk hsmall = C₀).card
        ≤ ∑ C₀ ∈ LkgsC, n ^ (f + 1) := by
          refine Finset.sum_le_sum fun C₀ hC₀ ↦ ?_
          have hsub : Lkgs.filter (fun C ↦ C.canonicalize hk hsmall = C₀) ⊆
              Finset.univ.filter (fun C ↦ C.canonicalize hk hsmall = C₀) :=
            Finset.filter_subset_filter _ (Finset.subset_univ _)
          have hV_eq : C₀.vertSet.card = f + 1 := by
            have hf0 := (Finset.mem_filter.mp hC₀).2.2.2.2.2.1
            have hcf := C₀.card_fresh_eq hk
            have hVpos : 1 ≤ C₀.vertSet.card := Finset.card_pos.mpr
              ⟨C₀.walkVert hk 0, C₀.walkVert_mem_vertSet hk 0⟩
            omega
          exact (Finset.card_le_card hsub).trans
            (hV_eq ▸ card_fiber_canonicalize_le hk hsmall C₀)
      _ = n ^ (f + 1) * LkgsC.card := by simp [Finset.sum_const, mul_comm]
  -- Step 2: Construct the skeleton map `LkgsC → LinkageSkeleton r M Bmax` and bound each fiber!
  have hcan_bound : (LkgsC.card : ℝ) ≤ (r : ℝ) *
      ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ Bmax) * ρhat ^ ((f : ℝ) / 2) := by
    by_cases hLkgsC_emp : LkgsC = ∅
    · rw [hLkgsC_emp, Finset.card_empty, Nat.cast_zero]; positivity
    have hM_pos : 0 < M := by dsimp [M]; positivity
    -- Extract block starts & skeleton for any `C ∈ LkgsC`.
    let startSet (C : Linkage A n k ℓ) : Finset (Fin M) :=
      Finset.univ.filter fun m : Fin M ↦ C.isBlockStart hk m
    have h0_mem : ∀ C : Linkage A n k ℓ, (⟨0, hM_pos⟩ : Fin M) ∈ startSet C := fun C ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (C.isBlockStart_iff hk ⟨0, hM_pos⟩).mpr (Or.inl (Nat.zero_mod _))⟩
    have hB_le : ∀ C ∈ LkgsC, (startSet C).card ≤ Bmax := fun C hC ↦ by
      have hbC := (Finset.mem_filter.mp hC).2.2.2.2.2.2
      exact (C.card_isBlockStart_le hdiag hk).trans (by dsimp [Bmax]; omega)
    let blockPt (C : Linkage A n k ℓ) (j : ℕ) : ℕ :=
      if h : j < (startSet C).card then ((startSet C).orderEmbOfFin rfl ⟨j, h⟩).1 else M
    have hblockPt_0 : ∀ C : Linkage A n k ℓ, blockPt C 0 = 0 := fun C ↦ by
      have hpos : 0 < (startSet C).card := Finset.card_pos.mpr ⟨⟨0, hM_pos⟩, h0_mem C⟩
      simp only [blockPt, hpos, ↓reduceDIte]
      have hmem_range : (⟨0, hM_pos⟩ : Fin M) ∈ Set.range ((startSet C).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr (h0_mem C)
      obtain ⟨idx, hidx⟩ := hmem_range
      have hle := ((startSet C).orderEmbOfFin rfl).monotone
        (show (⟨0, hpos⟩ : Fin (startSet C).card) ≤ idx from Nat.zero_le idx.1)
      rw [hidx] at hle
      have hle0 : ((startSet C).orderEmbOfFin rfl ⟨0, hpos⟩).1 ≤ 0 := hle
      omega
    have hblockPt_strict : ∀ (C : Linkage A n k ℓ) (j : ℕ), j < (startSet C).card →
        blockPt C j < blockPt C (j + 1) := by
      intro C j hj
      simp only [blockPt, hj, ↓reduceDIte]
      by_cases hj1 : j + 1 < (startSet C).card
      · simp only [hj1, ↓reduceDIte]
        exact ((startSet C).orderEmbOfFin rfl).strictMono (show (⟨j, hj⟩ : Fin _) < ⟨j + 1, hj1⟩
          from by simp [Fin.lt_def])
      · simp only [hj1, ↓reduceDIte]
        exact ((startSet C).orderEmbOfFin rfl ⟨j, hj⟩).isLt
    have hblockPt_leM : ∀ (C : Linkage A n k ℓ) (j : ℕ), blockPt C j ≤ M := fun C j ↦ by
      unfold blockPt; split_ifs with h
      · exact ((startSet C).orderEmbOfFin rfl ⟨j, h⟩).isLt.le
      · exact le_rfl
    -- Between `blockPt C j` and `blockPt C (j + 1)`, NO position strictly above `blockPt C j` is
    -- in `startSet C`!
    have hno_start_between : ∀ (C : Linkage A n k ℓ) (j : ℕ) (hj : j < (startSet C).card)
        (m : Fin M), blockPt C j < m.1 → m.1 < blockPt C (j + 1) → m ∉ startSet C := by
      intro C j hj m h1 h2 hmem
      let e := (startSet C).orderEmbOfFin rfl
      have hmem_range : m ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hmem
      obtain ⟨i, rfl⟩ := hmem_range
      have hj_lt_i : j < i.1 := by
        by_contra hle
        have hle' : i ≤ ⟨j, hj⟩ := by simp [Fin.le_def]; omega
        have hmono := e.monotone hle'
        simp only [blockPt, hj, ↓reduceDIte] at h1
        exact not_le_of_gt h1 hmono
      have hi_lt : i.1 < (startSet C).card := i.isLt
      have hj1_lt : j + 1 < (startSet C).card := by omega
      simp only [blockPt, hj1_lt, ↓reduceDIte] at h2
      have hge : (⟨j + 1, hj1_lt⟩ : Fin (startSet C).card) ≤ i := by simp [Fin.le_def]; omega
      have hmono := e.monotone hge
      exact not_le_of_gt h2 hmono
    -- Uniform `StepKind`, single-segment, and boundary-length-1 properties on each block!
    have hblock_props : ∀ (C : Linkage A n k ℓ) (j : ℕ) (hj : j < (startSet C).card),
        let p := blockPt C j
        let q := blockPt C (j + 1)
        let k_j := C.stepKind hk ⟨p, lt_of_lt_of_le (hblockPt_strict C j hj) (hblockPt_leM C _)⟩
        (∀ t : ℕ, (ht : t < q - p) →
          (p + t) / segLen = p / segLen ∧
          C.stepKind hk ⟨p + t, by
            have := hblockPt_strict C j hj; have := hblockPt_leM C (j + 1); omega⟩ = k_j) ∧
        q - p ≤ segLen ∧
        (k_j = .boundary → q = p + 1) := by
      intro C j hj
      dsimp only
      set p := blockPt C j
      set q := blockPt C (j + 1)
      have hpq : p < q := hblockPt_strict C j hj
      have hqM : q ≤ M := hblockPt_leM C (j + 1)
      have hseg_pos : 0 < segLen := by dsimp [segLen]; omega
      have hmain : ∀ t : ℕ, (ht : t < q - p) →
          (p + t) / segLen = p / segLen ∧
          C.stepKind hk ⟨p + t, by omega⟩ = C.stepKind hk ⟨p, by omega⟩ := by
        intro t
        induction t with
        | zero => intro _; exact ⟨rfl, rfl⟩
        | succ t ih =>
            intro ht
            have ih' := ih (by omega)
            let m : Fin M := ⟨p + (t + 1), by omega⟩
            have hnot : m ∉ startSet C :=
              hno_start_between C j hj m (by dsimp [m]; omega) (by dsimp [m]; omega)
            have hnot_s : ¬ C.isBlockStart hk m := fun h ↦
              hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            have hmod : m.1 % segLen ≠ 0 := fun h ↦
              hnot_s ((C.isBlockStart_iff hk m).mpr (Or.inl h))
            have hsame_k : C.stepKind hk ⟨m.1 - 1, by omega⟩ = C.stepKind hk m := by
              by_contra hne
              exact hnot_s ((C.isBlockStart_iff hk m).mpr
                (Or.inr (Or.inr ⟨by dsimp [m]; omega, hne⟩)))
            have hdiv : (p + (t + 1)) / segLen = (p + t) / segLen := by
              have hdm := Nat.div_add_mod (p + t) segLen
              have hrem_lt := Nat.mod_lt (p + t) hseg_pos
              have hrem1 : (p + t) % segLen + 1 < segLen := by
                by_contra hge
                have heq : p + (t + 1) = segLen * ((p + t) / segLen + 1) := by
                  rw [mul_add, mul_one]; omega
                exact hmod (by dsimp [m]; rw [heq, Nat.mul_mod_right])
              have heq2 : p + (t + 1) = segLen * ((p + t) / segLen) + ((p + t) % segLen + 1) := by
                omega
              rw [heq2, Nat.mul_add_div hseg_pos, Nat.div_eq_of_lt hrem1, add_zero]
            have hfin_eq : (⟨m.1 - 1, by omega⟩ : Fin M) = ⟨p + t, by omega⟩ :=
              Fin.ext (by dsimp [m])
            rw [hfin_eq] at hsame_k
            exact ⟨hdiv.trans ih'.1, hsame_k.symm.trans ih'.2⟩
      refine ⟨hmain, ?_, ?_⟩
      · have hlast := (hmain (q - p - 1) (by omega)).1
        have hdm1 := Nat.div_add_mod p segLen
        have hdm2 := Nat.div_add_mod (p + (q - p - 1)) segLen
        rw [hlast] at hdm2
        have hlt2 := Nat.mod_lt (p + (q - p - 1)) hseg_pos
        omega
      · intro hbd
        by_contra hne
        have hlt : p + 1 < q := by omega
        let m : Fin M := ⟨p + 1, by omega⟩
        have hnot : m ∉ startSet C :=
          hno_start_between C j hj m (by dsimp [m]; omega) hlt
        have hnot_s : ¬ C.isBlockStart hk m := fun h ↦
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hstep1 := (hmain 1 (by omega)).2
        rw [hbd] at hstep1
        exact hnot_s ((C.isBlockStart_iff hk m).mpr (Or.inr (Or.inl hstep1)))
    -- Build the skeleton of any `C : Linkage A n k ℓ` (with `B ≤ Bmax`).
    let mkSkel (C : Linkage A n k ℓ) : LinkageSkeleton r M Bmax :=
      let B := (startSet C).card
      if hB : B ≤ Bmax then
        ((C.varVert ⟨0, by omega⟩ 0).1,
         ⟨B, by omega⟩,
         fun j : Fin Bmax ↦
           if hj : j.1 < B then
             let p := blockPt C j.1
             let q := blockPt C (j.1 + 1)
             have hpq : p < q := hblockPt_strict C j.1 hj
             have hqM : q ≤ M := hblockPt_leM C (j.1 + 1)
             let kind := C.stepKind hk ⟨p, by omega⟩
             let tgt : Fin (M + 1) :=
               if kind = .fresh then 0
               else ⟨C.firstVisitTime hk (C.walkVert hk ⟨q, by omega⟩), by
                 have hv := C.walkVert_mem_vertSet hk ⟨q, by omega⟩
                 have hle := (C.firstVisitTime_lt_iff hk hv q).mpr
                   ((C.mem_visitedVertsBefore_iff hk q _).mpr ⟨⟨q, by omega⟩, le_rfl, rfl⟩)
                 omega⟩
             let sbit : Fin 2 :=
               if hst_kind : kind = .stale then
                 if htfC : C.isInternallyTangleFree then
                   let hp := hblock_props C j.1 hj
                   let w := staleSubwalk hdiag hk C p (q - p) (by omega)
                     (fun t ht ↦ (hp.1 t ht).1)
                     (fun t ht ↦ ((hp.1 t ht).2).trans hst_kind)
                   let u := C.walkVert hk ⟨p, by omega⟩
                   let v := C.walkVert hk ⟨q, by omega⟩
                   have hL4 : q - p ≤ 4 * ℓ := by have := hp.2.1; dsimp [segLen] at this; omega
                   have htfP := isVertexTangleFree_prefixGraph C hk htfC p u
                     (C.walkVert_mem_vertSet hk ⟨p, by omega⟩)
                   ⟨staleWalkIndex (C.walkVert hk) p (q - p) u v w,
                    staleWalkIndex_lt_two (C.walkVert hk) p (q - p) ℓ u v htfP hL4 w⟩
                 else 0
               else 0
             (⟨p, by omega⟩, kind, tgt, sbit)
           else (0, .fresh, 0, 0))
      else (⟨0, by
        obtain ⟨Cw, _⟩ := Finset.nonempty_iff_ne_empty.mpr hLkgsC_emp
        exact Nat.zero_lt_of_lt (Cw.varVert ⟨0, by omega⟩ 0).1.isLt⟩, 0, fun _ ↦ (0, .fresh, 0, 0))
    -- Fiber bound for a fixed skeleton `S : LinkageSkeleton r M Bmax`!
    have hfiber_bound : ∀ S : LinkageSkeleton r M Bmax,
        ((LkgsC.filter fun C ↦ mkSkel C = S).card : ℝ) ≤
          K_fresh ^ Bmax * ρhat ^ ((f : ℝ) / 2) := by
      intro S
      let LS := LkgsC.filter fun C ↦ mkSkel C = S
      by_cases hne : LS.Nonempty
      · obtain ⟨Cw, hCw⟩ := hne
        have hCwC : Cw ∈ LkgsC := (Finset.mem_filter.mp hCw).1
        have hCwS : mkSkel Cw = S := (Finset.mem_filter.mp hCw).2
        have hBCw : (startSet Cw).card ≤ Bmax := hB_le Cw hCwC
        have hS_B : S.2.1.1 = (startSet Cw).card := by
          rw [← hCwS]; simp [mkSkel, hBCw]
        have hS_pos : ∀ j : ℕ, skelPos S j = blockPt Cw j := fun j ↦ by
          rw [skelPos_eq]
          dsimp only [blockPt]
          by_cases hj : j < (startSet Cw).card
          · have hj' : j < S.2.1.1 := by omega
            simp only [hj, hj', ↓reduceDIte]
            have hdesc := congr_arg (fun X : LinkageSkeleton r M Bmax ↦
              (X.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).1.1) hCwS
            simp only [mkSkel, hBCw, ↓reduceDIte, hj, blockPt] at hdesc
            exact hdesc.symm
          · have hj' : ¬ j < S.2.1.1 := by omega
            simp only [hj, hj', ↓reduceDIte]
        -- For EVERY `C ∈ LS`, `blockPt C j = skelPos S j` and block descriptors match `S`!
        have hC_match : ∀ C ∈ LS,
            (startSet C).card = S.2.1.1 ∧
            (C.varVert ⟨0, by omega⟩ 0).1 = S.1 ∧
            ∀ j : ℕ, blockPt C j = skelPos S j := by
          intro C hC
          have hCC := (Finset.mem_filter.mp hC).1
          have hCS := (Finset.mem_filter.mp hC).2
          have hBC := hB_le C hCC
          have hBeq : (startSet C).card = S.2.1.1 := by
            rw [← hCS]; simp [mkSkel, hBC]
          have hIeq : (C.varVert ⟨0, by omega⟩ 0).1 = S.1 := by
            rw [← hCS]; simp [mkSkel, hBC]
          refine ⟨hBeq, hIeq, fun j ↦ ?_⟩
          rw [skelPos_eq]
          dsimp only [blockPt]
          by_cases hj : j < (startSet C).card
          · have hj' : j < S.2.1.1 := by omega
            simp only [hj, hj', ↓reduceDIte]
            have hdesc := congr_arg (fun X : LinkageSkeleton r M Bmax ↦
              (X.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).1.1) hCS
            simp only [mkSkel, hBC, ↓reduceDIte, hj, blockPt] at hdesc
            exact hdesc
          · have hj' : ¬ j < S.2.1.1 := by omega
            simp only [hj, hj', ↓reduceDIte]
        let B := S.2.1.1
        let kindOf (j : ℕ) : StepKind :=
          if h : j < B then (S.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.1 else .fresh
        let freshSum (j : ℕ) : ℕ :=
          ∑ i ∈ Finset.range j, if kindOf i = .fresh then skelPos S (i + 1) - skelPos S i else 0
        let freshBlocks (j : ℕ) : ℕ :=
          (Finset.range j).filter (fun i ↦ kindOf i = .fresh) |>.card
        -- Prefix images `Pref j := LS.image (fun C ↦ C.truncWalk hk (skelPos S j))`.
        let Pref (j : ℕ) : Finset (Fin (M + 1) → ConstraintVertex r c n) :=
          LS.image fun C ↦ C.truncWalk hk (skelPos S j)
        have hpref_ind : ∀ j : ℕ, j ≤ B →
            ((Pref j).card : ℝ) ≤ K_fresh ^ (freshBlocks j) * ρhat ^ ((freshSum j : ℝ) / 2) := by
          intro j hj
          induction j with
          | zero =>
              have hcard1 : (Pref 0).card ≤ 1 := by
                refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦ ?_
                obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hg₁
                obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hg₂
                have hcan1 := ((C₁.isCanonical_iff hk).mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hC₁).1).2.1).1
                have hcan2 := ((C₂.isCanonical_iff hk).mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp hC₂).1).2.1).1
                have hi1 := (hC_match C₁ hC₁).2.1
                have hi2 := (hC_match C₂ hC₂).2.1
                have hw0 : C₁.walkVert hk 0 = C₂.walkVert hk 0 := by
                  have h1 : C₁.walkVert hk 0 = Sum.inl (C₁.varVert ⟨0, by omega⟩ 0) := by
                    simpa using C₁.walkVert_seg hk ⟨0, by omega⟩ 0 (by omega)
                  have h2 : C₂.walkVert hk 0 = Sum.inl (C₂.varVert ⟨0, by omega⟩ 0) := by
                    simpa using C₂.walkVert_seg hk ⟨0, by omega⟩ 0 (by omega)
                  rw [h1, h2]
                  rw [h1] at hcan1; rw [h2] at hcan2
                  simp only [copyCoord_inl] at hcan1 hcan2
                  exact congr_arg Sum.inl (Prod.ext (hi1.trans hi2.symm)
                    (Fin.ext (hcan1.trans hcan2.symm)))
                funext i
                simp only [Linkage.truncWalk_apply, hS_pos 0, hblockPt_0 Cw]
                split_ifs with h0
                · have : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero h0)
                  rwa [this]
                · exact hw0
              have hcardR : ((Pref 0).card : ℝ) ≤ 1 := by exact_mod_cast hcard1
              simpa [freshBlocks, freshSum] using hcardR
          | succ j ih =>
              have hjB : j < B := by omega
              have ih' := ih (by omega)
              set p := skelPos S j with hp_def
              set q := skelPos S (j + 1) with hq_def
              have hpq : p < q := by
                dsimp [p, q]; rw [hS_pos j, hS_pos (j + 1)]; exact hblockPt_strict Cw j (hS_B ▸ hjB)
              have hqM : q ≤ M := by
                dsimp [q]; rw [hS_pos (j + 1)]; exact hblockPt_leM Cw (j + 1)
              let restr (g : Fin (M + 1) → ConstraintVertex r c n) :
                  Fin (M + 1) → ConstraintVertex r c n :=
                fun i ↦ if i.1 ≤ p then g i else g 0
              have hrestr_eq : ∀ C ∈ LS,
                  restr (C.truncWalk hk q) = C.truncWalk hk p := fun C _ ↦ by
                funext i
                simp only [restr, Linkage.truncWalk_apply]
                by_cases hi : i.1 ≤ p
                · have hiq : i.1 ≤ q := by omega
                  simp [hi, hiq]
                · simp [hi]
              have hmaps_r : ∀ g ∈ Pref (j + 1), restr g ∈ Pref j := by
                intro g hg
                obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hg
                exact Finset.mem_image.mpr ⟨C, hC, (hrestr_eq C hC).symm⟩
              have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := Pref (j + 1))
                (t := Pref j) (g := restr)
              have hfilt : (Pref (j + 1)).filter (fun g ↦ restr g ∈ Pref j) = Pref (j + 1) :=
                Finset.filter_true_of_mem hmaps_r
              rw [hfilt] at hfib
              -- Split on `kindOf j`!
              have hkind_C : ∀ C ∈ LS,
                  C.stepKind hk ⟨p, by omega⟩ = kindOf j := fun C hC ↦ by
                have hCS := (Finset.mem_filter.mp hC).2
                have hBC := hB_le C (Finset.mem_filter.mp hC).1
                have hBeq := (hC_match C hC).1
                have hjC : j < (startSet C).card := by omega
                have hpeq : blockPt C j = p := (hC_match C hC).2.2 j
                have hdesc := congr_arg (fun X : LinkageSkeleton r M Bmax ↦
                  (X.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.1) hCS
                simp only [mkSkel, hBC, ↓reduceDIte, hjC, hpeq] at hdesc
                simp only [kindOf, hjB, ↓reduceDIte, ← hdesc]
              have hstep_fib : ∀ g ∈ Pref j,
                  (((Pref (j + 1)).filter fun g' ↦ restr g' = g).card : ℝ) ≤
                    (if kindOf j = .fresh then K_fresh else 1) *
                    ρhat ^ ((if kindOf j = .fresh then ((q - p : ℕ) : ℝ) else 0) / 2) := by
                intro g hg
                cases hk_val : kindOf j with
                | boundary =>
                    simp only [reduceCtorEq, ↓reduceIte, zero_div, Real.rpow_zero, mul_one]
                    have hle1 : ((Pref (j + 1)).filter fun g' ↦ restr g' = g).card ≤ 1 := by
                      refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦ ?_
                      obtain ⟨hg₁P, hr₁⟩ := Finset.mem_filter.mp hg₁
                      obtain ⟨hg₂P, hr₂⟩ := Finset.mem_filter.mp hg₂
                      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hg₁P
                      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hg₂P
                      have hpre : C₁.truncWalk hk p = C₂.truncWalk hk p := by
                        rw [← hrestr_eq C₁ hC₁, ← hrestr_eq C₂ hC₂, hr₁, hr₂]
                      have hq_eq : q = p + 1 := by
                        have hp1 := (hblock_props Cw j (show j < (startSet Cw).card by omega)).2.2
                        have hkcw := hkind_C Cw hCw
                        rw [hk_val] at hkcw
                        have hpCw : blockPt Cw j = p := (hS_pos j).symm
                        have hqCw : blockPt Cw (j + 1) = q := (hS_pos (j + 1)).symm
                        have hfin : (⟨p, by omega⟩ : Fin M) =
                            ⟨blockPt Cw j, lt_of_lt_of_le (hblockPt_strict Cw j (by omega))
                              (hblockPt_leM Cw _)⟩ := Fin.ext hpCw.symm
                        rw [hfin] at hkcw
                        have := hp1 hkcw
                        omega
                      -- Target vertex `walkVert q` equals `walkVert targetIdx`, with
                      -- `targetIdx ≤ p`!
                      have hvt_eq : ∀ C ∈ LS,
                          let tIdx := (S.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.2.1
                          tIdx.1 ≤ p ∧ C.walkVert hk ⟨q, by omega⟩ = C.walkVert hk tIdx := by
                        intro C hC
                        have hCS := (Finset.mem_filter.mp hC).2
                        have hBC := hB_le C (Finset.mem_filter.mp hC).1
                        have hBeq := (hC_match C hC).1
                        have hjC : j < (startSet C).card := by omega
                        have hpeq : blockPt C j = p := (hC_match C hC).2.2 j
                        have hqeq : blockPt C (j + 1) = q := (hC_match C hC).2.2 (j + 1)
                        have hkc := hkind_C C hC; rw [hk_val] at hkc
                        have ht_eq := congr_arg (fun X : LinkageSkeleton r M Bmax ↦
                          (X.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.2.1) hCS
                        simp only [mkSkel, hBC, ↓reduceDIte, hjC, hpeq, hqeq, hkc,
                          reduceCtorEq, ↓reduceIte] at ht_eq
                        have hbd := (C.stepKind_eq_boundary_iff hk ⟨p, by omega⟩).mp hkc
                        have hmem_vis :
                            C.walkVert hk ⟨q, by omega⟩ ∈ C.visitedVertsBefore hk p := by
                          have hsucc_eq : (⟨p, by omega⟩ : Fin M).succ = ⟨q, by omega⟩ :=
                            Fin.ext (by dsimp; omega)
                          rw [← hsucc_eq]; exact hbd.1
                        have hvV := C.walkVert_mem_vertSet hk ⟨q, by omega⟩
                        have hle_p : C.firstVisitTime hk (C.walkVert hk ⟨q, by omega⟩) ≤ p :=
                          (C.firstVisitTime_lt_iff hk hvV p).mpr hmem_vis
                        refine ⟨by rw [← ht_eq]; exact hle_p, ?_⟩
                        rw [← ht_eq]
                        have hmem_fvt := (C.firstVisitTime_lt_iff hk hvV _).mp le_rfl
                        obtain ⟨i₀, hi₀_le, hi₀_eq⟩ :=
                          (C.mem_visitedVertsBefore_iff hk _ _).mp hmem_fvt
                        have hi₀_ge : C.firstVisitTime hk (C.walkVert hk ⟨q, by omega⟩) ≤ i₀.1 :=
                          (C.firstVisitTime_lt_iff hk hvV i₀.1).mpr
                            ((C.mem_visitedVertsBefore_iff hk i₀.1 _).mpr ⟨i₀, le_rfl, hi₀_eq⟩)
                        have hi₀_fin : i₀ = ⟨C.firstVisitTime hk (C.walkVert hk ⟨q, by omega⟩),
                            by have := i₀.isLt; omega⟩ := Fin.ext (le_antisymm hi₀_le hi₀_ge)
                        rw [hi₀_fin] at hi₀_eq
                        exact hi₀_eq.symm
                      obtain ⟨htle, hvt1⟩ := hvt_eq C₁ hC₁
                      obtain ⟨_, hvt2⟩ := hvt_eq C₂ hC₂
                      funext i
                      simp only [Linkage.truncWalk_apply, ← hq_def]
                      by_cases hip : i.1 ≤ p
                      · have hiq : i.1 ≤ q := by omega
                        simp only [hiq, ↓reduceIte]
                        have hi1 := congr_fun hpre i
                        simpa [Linkage.truncWalk_apply, ← hp_def, hip] using hi1
                      · by_cases hiq : i.1 ≤ q
                        · have hieq : i = ⟨q, by omega⟩ := Fin.ext (by dsimp; omega)
                          simp only [hiq, ↓reduceIte]
                          rw [hieq, hvt1, hvt2]
                          have ht1 := congr_fun hpre
                            (S.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.2.1
                          simpa [Linkage.truncWalk_apply, ← hp_def, htle] using ht1
                        · simp only [hiq, ↓reduceIte]
                          have h0 := congr_fun hpre 0
                          simpa [Linkage.truncWalk_apply, ← hp_def] using h0
                    exact_mod_cast hle1
                | stale =>
                    simp only [reduceCtorEq, ↓reduceIte, zero_div, Real.rpow_zero, mul_one]
                    have hle1 : ((Pref (j + 1)).filter fun g' ↦ restr g' = g).card ≤ 1 := by
                      refine Finset.card_le_one.mpr fun g₁ hg₁ g₂ hg₂ ↦ ?_
                      obtain ⟨hg₁P, hr₁⟩ := Finset.mem_filter.mp hg₁
                      obtain ⟨hg₂P, hr₂⟩ := Finset.mem_filter.mp hg₂
                      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hg₁P
                      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hg₂P
                      have hpre : C₁.truncWalk hk p = C₂.truncWalk hk p := by
                        rw [← hrestr_eq C₁ hC₁, ← hrestr_eq C₂ hC₂, hr₁, hr₂]
                      have hu_eq : C₁.walkVert hk ⟨p, by omega⟩ = C₂.walkVert hk ⟨p, by omega⟩ := by
                        have := congr_fun hpre ⟨p, by omega⟩
                        simpa [Linkage.truncWalk_apply] using this
                      -- Target vertex `walkVert q` equals `walkVert targetIdx`, with
                      -- `targetIdx ≤ p`!
                      have hvt_eq : ∀ C ∈ LS,
                          let tIdx := (S.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.2.1
                          tIdx.1 ≤ p ∧ C.walkVert hk ⟨q, by omega⟩ = C.walkVert hk tIdx := by
                        intro C hC
                        have hCS := (Finset.mem_filter.mp hC).2
                        have hBC := hB_le C (Finset.mem_filter.mp hC).1
                        have hBeq := (hC_match C hC).1
                        have hjC : j < (startSet C).card := by omega
                        have hpeq : blockPt C j = p := (hC_match C hC).2.2 j
                        have hqeq : blockPt C (j + 1) = q := (hC_match C hC).2.2 (j + 1)
                        have hkc := hkind_C C hC; rw [hk_val] at hkc
                        have ht_eq := congr_arg (fun X : LinkageSkeleton r M Bmax ↦
                          (X.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.2.1) hCS
                        simp only [mkSkel, hBC, ↓reduceDIte, hjC, hpeq, hqeq, hkc,
                          reduceCtorEq, ↓reduceIte] at ht_eq
                        -- Since all steps in `[p, q)` are stale, `visitedEdgesBefore q =
                        -- visitedEdgesBefore p`, so `walkVert q ∈ visitedVertsBefore p`!
                        have hpC := hblock_props C j hjC
                        have hvis_eq : ∀ t : ℕ, t ≤ q - p →
                            C.visitedEdgesBefore (p + t) = C.visitedEdgesBefore p := by
                          intro t ht
                          induction t with
                          | zero => simp
                          | succ t ih' =>
                              have hstep := C.visitedEdgesBefore_step ⟨p + t, by omega⟩
                              have hst_t : C.stepKind hk ⟨p + t, by omega⟩ = .stale := by
                                have h1 := (hpC.1 t (by omega)).2
                                simp only [hpeq] at h1
                                exact h1.trans hkc
                              have hmem_e := (C.stepKind_eq_stale_iff hk ⟨p + t, by omega⟩).mp hst_t
                              dsimp only at hstep hmem_e
                              rw [show p + (t + 1) = p + t + 1 by omega, hstep,
                                Finset.insert_eq_of_mem hmem_e, ih' (by omega)]
                        have hlast_st : C.stepKind hk ⟨q - 1, by omega⟩ = .stale := by
                          have h1 := (hpC.1 (q - p - 1) (by omega)).2
                          simp only [hpeq] at h1
                          have hfin : (⟨p + (q - p - 1), by omega⟩ : Fin M) = ⟨q - 1, by omega⟩ :=
                            Fin.ext (by dsimp; omega)
                          rw [hfin] at h1; exact h1.trans hkc
                        have hlast_e := (C.stepKind_eq_stale_iff hk ⟨q - 1, by omega⟩).mp hlast_st
                        dsimp only at hlast_e
                        have hvis_q : C.visitedEdgesBefore (q - 1) = C.visitedEdgesBefore p := by
                          have hqm1 : p + (q - p - 1) = q - 1 := by omega
                          rw [← hqm1]; exact hvis_eq (q - p - 1) (by omega)
                        rw [hvis_q] at hlast_e
                        have hend := C.endpoints_mem_visitedVertsBefore hk hlast_e
                        have hmem_vis :
                            C.walkVert hk ⟨q, by omega⟩ ∈ C.visitedVertsBefore hk p := by
                          have hep := C.walkVert_step_endpoints hk ⟨q - 1, by omega⟩
                          have hsq : (⟨q - 1, by omega⟩ : Fin M).succ = ⟨q, by omega⟩ :=
                            Fin.ext (by dsimp; omega)
                          rw [hsq] at hep
                          rcases hep with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2]
                          · exact hend.2
                          · exact hend.1
                        have hvV := C.walkVert_mem_vertSet hk ⟨q, by omega⟩
                        have hle_p : C.firstVisitTime hk (C.walkVert hk ⟨q, by omega⟩) ≤ p :=
                          (C.firstVisitTime_lt_iff hk hvV p).mpr hmem_vis
                        refine ⟨by rw [← ht_eq]; exact hle_p, ?_⟩
                        rw [← ht_eq]
                        have hmem_fvt := (C.firstVisitTime_lt_iff hk hvV _).mp le_rfl
                        obtain ⟨i₀, hi₀_le, hi₀_eq⟩ :=
                          (C.mem_visitedVertsBefore_iff hk _ _).mp hmem_fvt
                        have hi₀_ge : C.firstVisitTime hk (C.walkVert hk ⟨q, by omega⟩) ≤ i₀.1 :=
                          (C.firstVisitTime_lt_iff hk hvV i₀.1).mpr
                            ((C.mem_visitedVertsBefore_iff hk i₀.1 _).mpr ⟨i₀, le_rfl, hi₀_eq⟩)
                        have hi₀_fin : i₀ = ⟨C.firstVisitTime hk (C.walkVert hk ⟨q, by omega⟩),
                            by have := i₀.isLt; omega⟩ := Fin.ext (le_antisymm hi₀_le hi₀_ge)
                        rw [hi₀_fin] at hi₀_eq
                        exact hi₀_eq.symm
                      obtain ⟨htle, hvt1⟩ := hvt_eq C₁ hC₁
                      obtain ⟨_, hvt2⟩ := hvt_eq C₂ hC₂
                      have hv_eq : C₁.walkVert hk ⟨q, by omega⟩ = C₂.walkVert hk ⟨q, by omega⟩ := by
                        rw [hvt1, hvt2]
                        have := congr_fun hpre (S.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.2.1
                        simpa [Linkage.truncWalk_apply, ← hp_def, htle] using this
                      -- Extract both stale subwalks and compare their `staleWalkIndex` in the SAME
                      -- `prefixGraph (C₁.truncWalk hk p) p`!
                      have hmkW : ∀ C ∈ LS,
                          ∃ w : NBWalk (prefixGraph (C.truncWalk hk p) p) (q - p),
                            (∀ t : Fin (q - p + 1), w.vert t = C.walkVert hk ⟨p + t.1, by omega⟩) ∧
                            staleWalkIndex (C.truncWalk hk p) p (q - p)
                              (C.walkVert hk ⟨p, by omega⟩) (C.walkVert hk ⟨q, by omega⟩) w =
                            ((S.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.2.2).1 := by
                        intro C hC
                        have hCS := (Finset.mem_filter.mp hC).2
                        have hBC := hB_le C (Finset.mem_filter.mp hC).1
                        have hBeq := (hC_match C hC).1
                        have hjC : j < (startSet C).card := by omega
                        have hpeq : blockPt C j = p := (hC_match C hC).2.2 j
                        have hqeq : blockPt C (j + 1) = q := (hC_match C hC).2.2 (j + 1)
                        have hkc := hkind_C C hC; rw [hk_val] at hkc
                        have htfC := (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2.2.2.1
                        have hpC := hblock_props C j hjC
                        let w0 := staleSubwalk hdiag hk C p (q - p) (by omega)
                          (fun t ht ↦ by have h := (hpC.1 t (by omega)).1; simpa [hpeq] using h)
                          (fun t ht ↦ by
                            have h := (hpC.1 t (by omega)).2; simp only [hpeq] at h
                            exact h.trans hkc)
                        let w : NBWalk (prefixGraph (C.truncWalk hk p) p) (q - p) :=
                          { vert := w0.vert
                            adj := fun t ↦ (prefixGraph_truncWalk_eq C hk p).symm ▸ w0.adj t
                            noBacktrack := w0.noBacktrack }
                        refine ⟨w, fun t ↦ staleSubwalk_vert hdiag hk C p (q - p) _ _ _ t, ?_⟩
                        have hsb := congr_arg (fun X : LinkageSkeleton r M Bmax ↦
                          ((X.2.2 ⟨j, by have := S.2.1.isLt; omega⟩).2.2.2).1) hCS
                        have hkc_b : C.stepKind hk ⟨blockPt C j,
                            lt_of_lt_of_le (hblockPt_strict C j hjC) (hblockPt_leM C _)⟩ =
                            .stale := by
                          have hfin : (⟨blockPt C j,
                              lt_of_lt_of_le (hblockPt_strict C j hjC) (hblockPt_leM C _)⟩ :
                              Fin M) = ⟨p, by omega⟩ := Fin.ext hpeq
                          rw [hfin]; exact hkc
                        simp only [mkSkel, hBC, ↓reduceDIte, hjC, hkc_b, htfC] at hsb
                        rw [← hsb]
                        have hidx_eq : ∀ (p' q' : ℕ) (hp' : p' = p) (hq' : q' = q)
                            (hp'M : p' < M + 1) (hq'M : q' < M + 1)
                            (w' : NBWalk (prefixGraph (C.walkVert hk) p') (q' - p')),
                            (∀ t : Fin (q' - p' + 1),
                              w'.vert t = C.walkVert hk ⟨p' + t.1, by have := t.isLt; omega⟩) →
                            staleWalkIndex (C.truncWalk hk p) p (q - p)
                              (C.walkVert hk ⟨p, by omega⟩) (C.walkVert hk ⟨q, by omega⟩) w =
                            staleWalkIndex (C.walkVert hk) p' (q' - p')
                              (C.walkVert hk ⟨p', hp'M⟩) (C.walkVert hk ⟨q', hq'M⟩) w' := by
                          rintro _ _ rfl rfl _ _ w' hw'
                          exact staleWalkIndex_congr (prefixGraph_truncWalk_eq C hk p) rfl rfl w w'
                            fun t ↦ (staleSubwalk_vert hdiag hk C p (q - p) _ _ _ t).trans
                              (hw' t).symm
                        exact hidx_eq (blockPt C j) (blockPt C (j + 1)) hpeq hqeq _ _ _
                          (fun t ↦ staleSubwalk_vert hdiag hk C _ _ _ _ _ t)
                      obtain ⟨w₁, hw₁_v, hw₁_idx⟩ := hmkW C₁ hC₁
                      obtain ⟨w₂, hw₂_v, hw₂_idx⟩ := hmkW C₂ hC₂
                      have hGp_eq : prefixGraph (C₁.truncWalk hk p) p =
                          prefixGraph (C₂.truncWalk hk p) p :=
                        congr_arg (fun g ↦ prefixGraph g p) hpre
                      let w₂' : NBWalk (prefixGraph (C₁.truncWalk hk p) p) (q - p) :=
                        { vert := w₂.vert
                          adj := fun t ↦
                            Eq.mp (congr_arg
                              (fun G : SimpleGraph (ConstraintVertex r c n) ↦
                                G.Adj (w₂.vert t.castSucc) (w₂.vert t.succ))
                              hGp_eq.symm) (w₂.adj t)
                          noBacktrack := w₂.noBacktrack }
                      have hw₂'_idx : staleWalkIndex (C₁.truncWalk hk p) p (q - p)
                          (C₁.walkVert hk ⟨p, by omega⟩) (C₁.walkVert hk ⟨q, by omega⟩) w₂' =
                          staleWalkIndex (C₂.truncWalk hk p) p (q - p)
                            (C₂.walkVert hk ⟨p, by omega⟩) (C₂.walkVert hk ⟨q, by omega⟩) w₂ :=
                        staleWalkIndex_congr hGp_eq hu_eq hv_eq w₂' w₂ (fun _ ↦ rfl)
                      have hsame_w : w₁ = w₂' := staleWalkIndex_inj (C₁.truncWalk hk p) p (q - p)
                        (C₁.walkVert hk ⟨p, by omega⟩) (C₁.walkVert hk ⟨q, by omega⟩)
                        ⟨by rw [hw₁_v 0]; rfl,
                         by rw [hw₁_v]; congr 1; exact Fin.ext (by dsimp; omega)⟩
                        ⟨by change w₂.vert 0 = _; rw [hw₂_v 0, hu_eq]; rfl,
                         by change w₂.vert _ = _; rw [hw₂_v, hv_eq]; congr 1;
                            exact Fin.ext (by dsimp; omega)⟩
                        (hw₁_idx.trans (hw₂_idx.symm.trans hw₂'_idx.symm))
                      funext i
                      simp only [Linkage.truncWalk_apply, ← hq_def]
                      by_cases hip : i.1 ≤ p
                      · have hiq : i.1 ≤ q := by omega
                        simp only [hiq, ↓reduceIte]
                        have := congr_fun hpre i
                        simpa [Linkage.truncWalk_apply, ← hp_def, hip] using this
                      · by_cases hiq : i.1 ≤ q
                        · simp only [hiq, ↓reduceIte]
                          have htv := congr_arg (fun w ↦ w.vert ⟨i.1 - p, by omega⟩) hsame_w
                          have h1 := hw₁_v ⟨i.1 - p, by omega⟩
                          have h2 := hw₂_v ⟨i.1 - p, by omega⟩
                          have hi_eq : (⟨p + (i.1 - p), by omega⟩ : Fin (M + 1)) = i :=
                            Fin.ext (by dsimp; omega)
                          rw [hi_eq] at h1 h2
                          exact h1.symm.trans (htv.trans h2)
                        · simp only [hiq, ↓reduceIte]
                          have h0 := congr_fun hpre 0
                          simpa [Linkage.truncWalk_apply, ← hp_def] using h0
                    exact_mod_cast hle1
                | fresh =>
                    simp only [↓reduceIte]
                    -- Map each extension `g' ∈ fiber g` to its base-coordinate sequence
                    -- `t ↦ baseCoord (g' (p + t))` in `IsBaseNBWalk A (q - p) (baseCoord (g p))`!
                    let Fg := (Pref (j + 1)).filter fun g' ↦ restr g' = g
                    let b₀ : Fin r ⊕ Fin c := baseCoord (g ⟨p, by omega⟩)
                    let BaseW := Finset.univ.filter fun w : Fin (q - p + 1) → Fin r ⊕ Fin c ↦
                      IsBaseNBWalk A (q - p) b₀ w
                    let toBase (g' : Fin (M + 1) → ConstraintVertex r c n) :
                        Fin (q - p + 1) → Fin r ⊕ Fin c :=
                      fun t ↦ baseCoord (g' ⟨p + t.1, by omega⟩)
                    have hmaps_b : ∀ g' ∈ Fg, toBase g' ∈ BaseW := by
                      intro g' hg'
                      obtain ⟨hg'P, hrg'⟩ := Finset.mem_filter.mp hg'
                      obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hg'P
                      have hBeq := (hC_match C hC).1
                      have hpeq := (hC_match C hC).2.2 j
                      have hqeq := (hC_match C hC).2.2 (j + 1)
                      have hpC := hblock_props C j (show j < (startSet C).card by omega)
                      have hbw := isBaseNBWalk_block hk C p (q - p) (by omega)
                        (fun t ht ↦ by have h := (hpC.1 t (by omega)).1; simpa [hpeq] using h)
                      have hgp : g ⟨p, by omega⟩ = C.walkVert hk ⟨p, by omega⟩ := by
                        rw [← hrg', hrestr_eq C hC]
                        simp [Linkage.truncWalk_apply]
                      have hfun_eq : toBase (C.truncWalk hk q) =
                          fun t : Fin (q - p + 1) ↦
                            baseCoord (C.walkVert hk ⟨p + t.1, by have := t.isLt; omega⟩) := by
                        funext t
                        simp only [toBase, Linkage.truncWalk_apply,
                          show p + t.1 ≤ q by have := t.isLt; omega, ↓reduceIte]
                      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                      rw [hfun_eq]; dsimp [b₀]; rw [hgp]; exact hbw
                    have hinj_b' : Set.InjOn toBase (Fg : Set _) := by
                      intro g₁ hg₁ g₂ hg₂ heq
                      obtain ⟨hg₁P, hr₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg₁)
                      obtain ⟨hg₂P, hr₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hg₂)
                      obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp hg₁P
                      obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp hg₂P
                      have hpre : C₁.truncWalk hk p = C₂.truncWalk hk p := by
                        rw [← hrestr_eq C₁ hC₁, ← hrestr_eq C₂ hC₂, hr₁, hr₂]
                      have hcan1 := ((C₁.isCanonical_iff hk).mp
                        (Finset.mem_filter.mp (Finset.mem_filter.mp hC₁).1).2.1).2
                      have hcan2 := ((C₂.isCanonical_iff hk).mp
                        (Finset.mem_filter.mp (Finset.mem_filter.mp hC₂).1).2.1).2
                      have hBeq1 := (hC_match C₁ hC₁).1
                      have hBeq2 := (hC_match C₂ hC₂).1
                      have hpeq1 := (hC_match C₁ hC₁).2.2 j
                      have hpeq2 := (hC_match C₂ hC₂).2.2 j
                      have hqeq1 := (hC_match C₁ hC₁).2.2 (j + 1)
                      have hqeq2 := (hC_match C₂ hC₂).2.2 (j + 1)
                      have hpC1 := hblock_props C₁ j (show j < (startSet C₁).card by omega)
                      have hpC2 := hblock_props C₂ j (show j < (startSet C₂).card by omega)
                      have hkc1 := hkind_C C₁ hC₁; rw [hk_val] at hkc1
                      have hkc2 := hkind_C C₂ hC₂; rw [hk_val] at hkc2
                      have hstep_all : ∀ t : ℕ, (ht : t ≤ q - p) →
                          ∀ s : ℕ, (hs : s ≤ p + t) →
                            C₁.walkVert hk ⟨s, by omega⟩ = C₂.walkVert hk ⟨s, by omega⟩ := by
                        intro t
                        induction t with
                        | zero =>
                            intro _ s hs
                            have := congr_fun hpre ⟨s, by omega⟩
                            simpa [Linkage.truncWalk_apply, show s ≤ p by omega] using this
                        | succ t iht =>
                            intro ht s hs
                            have hprev := iht (by omega)
                            by_cases hspt : s ≤ p + t
                            · exact hprev s hspt
                            · have hseq : s = p + (t + 1) := by omega
                              subst hseq
                              have hbase_eq :
                                  baseCoord (C₁.walkVert hk ⟨p + (t + 1), by omega⟩) =
                                  baseCoord (C₂.walkVert hk ⟨p + (t + 1), by omega⟩) := by
                                have h := congr_fun heq ⟨t + 1, by omega⟩
                                simpa [toBase, Linkage.truncWalk_apply, ← hq_def,
                                  show p + (t + 1) ≤ q by omega] using h
                              have hvis_same : C₁.visitedVertsBefore hk (p + t) =
                                  C₂.visitedVertsBefore hk (p + t) := by
                                ext v
                                simp only [Linkage.mem_visitedVertsBefore_iff]
                                constructor <;> rintro ⟨i, hi, rfl⟩
                                · exact ⟨i, hi, (hprev i.1 hi).symm⟩
                                · exact ⟨i, hi, hprev i.1 hi⟩
                              have hf1 : C₁.stepKind hk ⟨p + t, by omega⟩ = .fresh := by
                                have h := (hpC1.1 t (by omega)).2; simp only [hpeq1] at h
                                exact h.trans hkc1
                              have hf2 : C₂.stepKind hk ⟨p + t, by omega⟩ = .fresh := by
                                have h := (hpC2.1 t (by omega)).2; simp only [hpeq2] at h
                                exact h.trans hkc2
                              have hcopy1 := hcan1 ⟨p + t, by omega⟩ hf1
                              have hcopy2 := hcan2 ⟨p + t, by omega⟩ hf2
                              have hsucc_eq : (⟨p + t, by omega⟩ : Fin M).succ =
                                  ⟨p + (t + 1), by omega⟩ := Fin.ext (by dsimp; omega)
                              rw [hsucc_eq] at hcopy1 hcopy2
                              have hcopy_eq :
                                  copyCoord (C₁.walkVert hk ⟨p + (t + 1), by omega⟩) =
                                  copyCoord (C₂.walkVert hk ⟨p + (t + 1), by omega⟩) :=
                                Fin.ext (by rw [hcopy1, hcopy2, hvis_same, hbase_eq])
                              exact constraintVertex_ext hbase_eq hcopy_eq
                      funext i
                      simp only [Linkage.truncWalk_apply, ← hq_def]
                      by_cases hiq : i.1 ≤ q
                      · simp only [hiq, ↓reduceIte]
                        exact hstep_all (q - p) le_rfl i.1 (by omega)
                      · simp only [hiq, ↓reduceIte]
                        have h0 := congr_fun hpre 0
                        simpa [Linkage.truncWalk_apply, ← hp_def] using h0
                    have hcard_le : Fg.card ≤ BaseW.card :=
                      Finset.card_le_card_of_injOn toBase (fun x hx ↦ hmaps_b x hx) hinj_b'
                    have hcardR : (Fg.card : ℝ) ≤ (BaseW.card : ℝ) := by exact_mod_cast hcard_le
                    exact hcardR.trans (card_baseNBWalk_le A hC₀ hρ hdelta (q - p) b₀)
              -- Sum the fiber bound over `g ∈ Pref j`!
              have hsum_bound : ((Pref (j + 1)).card : ℝ) ≤
                  ((Pref j).card : ℝ) *
                    ((if kindOf j = .fresh then K_fresh else 1) *
                     ρhat ^ ((if kindOf j = .fresh then ((q - p : ℕ) : ℝ) else 0) / 2)) := by
                rw [← hfib, Nat.cast_sum]
                calc ∑ g ∈ Pref j, (((Pref (j + 1)).filter fun g' ↦ restr g' = g).card : ℝ)
                    ≤ ∑ _g ∈ Pref j,
                        ((if kindOf j = .fresh then K_fresh else 1) *
                         ρhat ^ ((if kindOf j = .fresh then ((q - p : ℕ) : ℝ) else 0) / 2)) :=
                      Finset.sum_le_sum fun g hg ↦ hstep_fib g hg
                  _ = ((Pref j).card : ℝ) * _ := by simp [Finset.sum_const]
              have hfb_step : freshBlocks (j + 1) =
                  freshBlocks j + if kindOf j = .fresh then 1 else 0 := by
                simp only [freshBlocks, Finset.range_add_one, Finset.filter_insert]
                split_ifs with hf
                · rw [Finset.card_insert_of_notMem (by simp)]
                · rfl
              have hfs_step : freshSum (j + 1) =
                  freshSum j + if kindOf j = .fresh then q - p else 0 := by
                simp only [freshSum, Finset.sum_range_succ, p, q]
              calc ((Pref (j + 1)).card : ℝ)
                  ≤ (K_fresh ^ (freshBlocks j) * ρhat ^ ((freshSum j : ℝ) / 2)) *
                    ((if kindOf j = .fresh then K_fresh else 1) *
                     ρhat ^ ((if kindOf j = .fresh then ((q - p : ℕ) : ℝ) else 0) / 2)) :=
                    hsum_bound.trans (mul_le_mul_of_nonneg_right ih' (by positivity))
                _ = (K_fresh ^ (freshBlocks j) * (if kindOf j = .fresh then K_fresh else 1)) *
                    (ρhat ^ ((freshSum j : ℝ) / 2) *
                     ρhat ^ ((if kindOf j = .fresh then ((q - p : ℕ) : ℝ) else 0) / 2)) := by ring
                _ = K_fresh ^ (freshBlocks (j + 1)) *
                    ρhat ^ ((freshSum (j + 1) : ℝ) / 2) := by
                    congr 1
                    · rw [hfb_step]; split_ifs <;> simp [pow_succ]
                    · rw [← Real.rpow_add hρ_pos, hfs_step]
                      congr 1
                      split_ifs <;> push_cast <;> ring
        -- At `j = B`, `skelPos S B = M`, `Pref B` bijects with `LS`, and `freshSum B = f`!
        have hPrefB_eq : LS.card = (Pref B).card := by
          refine (Finset.card_image_of_injOn ?_).symm
          intro C₁ _ C₂ _ heq
          apply Linkage.ext_of_walkVert_eq hk
          funext i
          have hi := congr_fun heq i
          have hposB : skelPos S B = M := by simp [skelPos_eq, B]
          simpa [Linkage.truncWalk_apply, hposB, show i.1 ≤ M by omega] using hi
        have hfreshSum_eq : freshSum B = f := by
          have hfCw : Cw.freshCount hk = f := (Finset.mem_filter.mp hCwC).2.2.2.2.2.1
          rw [← hfCw, Linkage.freshCount_eq]
          -- Partition `Fin M` into the `B` blocks `[skelPos S i, skelPos S (i + 1))`!
          let blockOf (m : Fin M) : Fin B :=
            let T := (Finset.range B).filter fun i ↦ skelPos S i ≤ m.1
            have hBpos : 0 < B := by
              dsimp only [B]; rw [hS_B]; exact Finset.card_pos.mpr ⟨_, h0_mem Cw⟩
            have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hBpos,
               by rw [hS_pos 0, hblockPt_0 Cw]; exact Nat.zero_le _⟩⟩
            ⟨T.max' hTne, Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem T hTne)).1⟩
          have hblockOf_iff : ∀ (m : Fin M) (i : Fin B),
              blockOf m = i ↔ skelPos S i.1 ≤ m.1 ∧ m.1 < skelPos S (i.1 + 1) := by
            intro m i
            let T := (Finset.range B).filter fun j ↦ skelPos S j ≤ m.1
            have hBpos : 0 < B := by
              dsimp only [B]; rw [hS_B]; exact Finset.card_pos.mpr ⟨_, h0_mem Cw⟩
            have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hBpos,
               by rw [hS_pos 0, hblockPt_0 Cw]; exact Nat.zero_le _⟩⟩
            have hmono : ∀ a b : ℕ, a ≤ b → b ≤ B → skelPos S a ≤ skelPos S b := by
              intro a b hab hb
              induction b with
              | zero =>
                  have ha : a = 0 := by omega
                  subst ha; exact le_rfl
              | succ b ihb =>
                  by_cases hlt : a ≤ b
                  · exact (ihb hlt (by omega)).trans
                      (by rw [hS_pos b, hS_pos (b + 1)]; exact (hblockPt_strict Cw b (by omega)).le)
                  · have ha : a = b + 1 := by omega
                    subst ha; exact le_rfl
            constructor
            · intro heq
              have hval : T.max' hTne = i.1 := congr_arg Fin.val heq
              have hmem := (Finset.mem_filter.mp (Finset.max'_mem T hTne)).2
              rw [hval] at hmem
              refine ⟨hmem, ?_⟩
              by_cases hi1 : i.1 + 1 < B
              · by_contra hge
                have hmem1 : i.1 + 1 ∈ T := Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr hi1, not_lt.mp hge⟩
                have hle := Finset.le_max' T (i.1 + 1) hmem1
                omega
              · have hB_eq : skelPos S (i.1 + 1) = M := by
                  have hnot : ¬ i.1 + 1 < S.2.1.1 := by dsimp only [B] at hi1; omega
                  simp [skelPos_eq, hnot]
                rw [hB_eq]; exact m.isLt
            · rintro ⟨h1, h2⟩
              apply Fin.ext
              change T.max' hTne = i.1
              have hiT : i.1 ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.isLt, h1⟩
              have hge : i.1 ≤ T.max' hTne := Finset.le_max' T i.1 hiT
              have hle : T.max' hTne ≤ i.1 := by
                by_contra hgt
                have hmemM := Finset.mem_filter.mp (Finset.max'_mem T hTne)
                have hltB := Finset.mem_range.mp hmemM.1
                have hleM := hmono (i.1 + 1) (T.max' hTne) (by omega) hltB.le
                omega
              omega
          let FreshSet := Finset.univ.filter fun m : Fin M ↦ Cw.stepKind hk m = .fresh
          have hfibF := Finset.sum_card_fiberwise_eq_card_filter (s := FreshSet) (t := Finset.univ)
            (g := blockOf)
          simp only [Finset.mem_univ, Finset.filter_true] at hfibF
          rw [← hfibF]
          dsimp only [freshSum]
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hiCw : i.1 < (startSet Cw).card := by have := i.isLt; dsimp only [B] at this; omega
          have hpCw := hblock_props Cw i.1 hiCw
          have hki : Cw.stepKind hk ⟨skelPos S i.1, by
              rw [hS_pos i.1]
              exact lt_of_lt_of_le (hblockPt_strict Cw i.1 hiCw)
                (hblockPt_leM Cw _)⟩ = kindOf i.1 := by
            have hCS := hCwS
            have hdesc := congr_arg (fun X : LinkageSkeleton r M Bmax ↦
              (X.2.2 ⟨i.1, by have := S.2.1.isLt; omega⟩).2.1) hCS
            simp only [mkSkel, hBCw, ↓reduceDIte, hiCw] at hdesc
            simp only [kindOf, i.isLt, ↓reduceDIte, ← hdesc, hS_pos i.1]
          by_cases hkf : kindOf i.1 = .fresh
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkf h)]
            have hbij : (FreshSet.filter fun m ↦ blockOf m = i).card =
                (Finset.univ : Finset (Fin (skelPos S (i.1 + 1) - skelPos S i.1))).card := by
              refine Finset.card_bij
                (fun m hm ↦ ⟨m.1 - skelPos S i.1, by
                  have h := (hblockOf_iff m i).mp (Finset.mem_filter.mp hm).2
                  omega⟩) ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro m₁ hm₁ m₂ hm₂ heq
                have h1 := (hblockOf_iff m₁ i).mp (Finset.mem_filter.mp hm₁).2
                have h2 := (hblockOf_iff m₂ i).mp (Finset.mem_filter.mp hm₂).2
                have hv := congr_arg Fin.val heq
                dsimp at hv
                exact Fin.ext (by omega)
              · intro t _
                have hqle : skelPos S (i.1 + 1) ≤ M := by
                  rw [hS_pos (i.1 + 1)]; exact hblockPt_leM Cw (i.1 + 1)
                let m : Fin M := ⟨skelPos S i.1 + t.1, by have := t.isLt; omega⟩
                have hm_in : m ∈ FreshSet.filter fun m ↦ blockOf m = i := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                    (hblockOf_iff m i).mpr ⟨by dsimp [m]; omega,
                      by have := t.isLt; dsimp [m]; omega⟩⟩
                  have hst := (hpCw.1 t.1 (by
                    have := t.isLt; rw [← hS_pos i.1, ← hS_pos (i.1 + 1)]; exact this)).2
                  have hfin : (⟨blockPt Cw i.1 + t.1, by
                      have := t.isLt; rw [← hS_pos i.1]; omega⟩ : Fin M) = m :=
                    Fin.ext (congr_arg (· + t.1) (hS_pos i.1).symm)
                  rw [hfin] at hst
                  rw [hst]
                  have hfin0 : (⟨blockPt Cw i.1, by
                      rw [← hS_pos i.1]; have := t.isLt; omega⟩ : Fin M) =
                    ⟨skelPos S i.1, by
                      rw [hS_pos i.1]
                      exact lt_of_lt_of_le (hblockPt_strict Cw i.1 hiCw)
                        (hblockPt_leM Cw _)⟩ := Fin.ext (by dsimp; exact (hS_pos i.1).symm)
                  rw [hfin0, hki, hkf]
                exact ⟨m, hm_in, Fin.ext (by dsimp [m]; omega)⟩
            simpa using hbij.symm
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkf)]
            symm
            refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun m hm ↦ ?_)
            obtain ⟨hmF, hmb⟩ := Finset.mem_filter.mp hm
            obtain ⟨h1, h2⟩ := (hblockOf_iff m i).mp hmb
            have hm_fresh : Cw.stepKind hk m = .fresh := (Finset.mem_filter.mp hmF).2
            have hst := hpCw.1 (m.1 - skelPos S i.1) (by
              rw [← hS_pos i.1, ← hS_pos (i.1 + 1)]; omega)
            have hfin : (⟨blockPt Cw i.1 + (m.1 - skelPos S i.1), by
                have := hblockPt_leM Cw (i.1 + 1); rw [← hS_pos (i.1 + 1)] at this
                rw [← hS_pos i.1]; omega⟩ : Fin M) = m :=
              Fin.ext (by dsimp; rw [← hS_pos i.1]; omega)
            have heq_k : Cw.stepKind hk m = kindOf i.1 := by
              have h := hst.2; rw [hfin] at h; rw [h, ← hki]
              congr 1; exact Fin.ext (by dsimp; exact (hS_pos i.1).symm)
            exact hkf (heq_k.symm.trans hm_fresh)
        have hfb_le : freshBlocks B ≤ Bmax := by
          calc freshBlocks B ≤ (Finset.range B).card := Finset.card_filter_le _ _
            _ = B := Finset.card_range B
            _ ≤ Bmax := by omega
        calc (LS.card : ℝ) = ((Pref B).card : ℝ) := by exact_mod_cast hPrefB_eq
          _ ≤ K_fresh ^ (freshBlocks B) * ρhat ^ ((freshSum B : ℝ) / 2) := hpref_ind B le_rfl
          _ = K_fresh ^ (freshBlocks B) * ρhat ^ ((f : ℝ) / 2) := by rw [hfreshSum_eq]
          _ ≤ K_fresh ^ Bmax * ρhat ^ ((f : ℝ) / 2) := by
              gcongr
      · dsimp only [LS] at hne
        rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        positivity
    -- Sum `hfiber_bound` over all `S : LinkageSkeleton r M Bmax`!
    have hfib_all := Finset.sum_card_fiberwise_eq_card_filter (s := LkgsC) (t := Finset.univ)
      (g := mkSkel)
    simp only [Finset.mem_univ, Finset.filter_true] at hfib_all
    rw [← hfib_all, Nat.cast_sum]
    calc ∑ S : LinkageSkeleton r M Bmax, ((LkgsC.filter fun C ↦ mkSkel C = S).card : ℝ)
        ≤ ∑ _S : LinkageSkeleton r M Bmax, (K_fresh ^ Bmax * ρhat ^ ((f : ℝ) / 2)) :=
          Finset.sum_le_sum fun S _ ↦ hfiber_bound S
      _ = (Fintype.card (LinkageSkeleton r M Bmax) : ℝ) *
            (K_fresh ^ Bmax * ρhat ^ ((f : ℝ) / 2)) := by simp [Finset.sum_const]
      _ ≤ ((r * (12 * (M + 1) ^ 2) ^ Bmax : ℕ) : ℝ) *
            (K_fresh ^ Bmax * ρhat ^ ((f : ℝ) / 2)) := by
          gcongr; exact_mod_cast card_linkageSkeleton_le r M Bmax
      _ = (r : ℝ) * ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ Bmax) *
            ρhat ^ ((f : ℝ) / 2) := by
          rw [Nat.cast_mul, Nat.cast_pow, mul_pow]; ring
  have hLkgs_eq : (@Finset.filter _ (fun C : Linkage A n k ℓ ↦
      C.isValid ∧ C.isInternallyTangleFree ∧ C.isSingletonFree ∧
      C.freshCount hk = f ∧ C.boundaryCount hk = b) (Classical.decPred _) Finset.univ) = Lkgs := by
    ext C; simp [Lkgs]
  rw [hLkgs_eq]
  calc (Lkgs.card : ℝ) ≤ ((n ^ (f + 1) * LkgsC.card : ℕ) : ℝ) := by exact_mod_cast hprop86
    _ = ((n : ℝ) ^ (f + 1)) * (LkgsC.card : ℝ) := by push_cast; rfl
    _ ≤ ((n : ℝ) ^ (f + 1)) *
          ((r : ℝ) * ((((12 * (M + 1) ^ 2 : ℕ) : ℝ) * K_fresh) ^ Bmax) *
            ρhat ^ ((f : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hcan_bound (by positivity)
    _ = ((n : ℝ) ^ (f + 1)) * (r : ℝ) *
          ((((12 * (4 * k * (ℓ + 1) + 1) ^ 2 : ℕ) : ℝ) *
            (C₀ * (((r + c + 1 : ℕ) : ℝ) ^ 3))) ^ (4 * k + 3 * b)) *
          ρhat ^ ((f : ℝ) / 2) := by ring


end Papers.lipics_stacs_2020_50
