module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Vladimir Belavin, Gleb
   Koshevoy, "Periods of the multiple Berglund–Hübsch–Krawitz mirrors", arXiv:2012.03320
   (arXiv:2012.03320v2), https://arxiv.org/abs/2012.03320, DOI:
   https://doi.org/10.1007/s11005-021-01439-5. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_03320.MirrorBijectionForward

/-!
# Loop–Chain Mirror Backward Map and Mutually Inverse Bijection

Backward coordinate-preserving map `chainToLoopMirrorExponent` and mutual-inverse identities
establishing the canonical bijection between `mirrorLoopChiralExponents` and
`mirrorChainChiralExponents` for odd $n \ge 5$, formalized from `arXiv:2012.03320v2`
(`revised_version.tex`, Sections 3--4) under standard Lean axioms.

## Main declarations

- `mirrorTransformedCoord_chainToLoopMirrorExponent`,
  `chainToLoopMirrorExponent_mem_mirrorLoopChiralExponents`,
  `chainToLoopMirrorExponent_loopToChainMirrorExponent`,
  `loopToChainMirrorExponent_chainToLoopMirrorExponent`.
-/

public section

namespace Papers.arxiv_2012_03320

open Matrix MvPolynomial

section LoopChainMirrorBijection

private lemma mirrorTransformedCoord_chain_bounds {n : ℕ} (hn : 4 ≤ n)
    {aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    {T' : Fin n → ℕ} (hT' : ∀ i : Fin n, T' i < aC i) :
    0 ≤ mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨n - 1, by omega⟩ ∧
      mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨n - 1, by omega⟩ < 1 ∧
      ∀ i : Fin n,
        -1 < mirrorTransformedCoord (chainExponentMatrix aC) T' i ∧
          mirrorTransformedCoord (chainExponentMatrix aC) T' i < 1 := by
  obtain ⟨y, hy_def⟩ : ∃ y : Fin n → ℚ, y = mirrorTransformedCoord (chainExponentMatrix aC) T' :=
    ⟨_, rfl⟩
  simp only [← hy_def]
  have hd_ge := d_pos_of_four_le hn hk_pos hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  have hlast_eq : (d : ℚ) * y ⟨n - 1, by omega⟩ = (T' ⟨n - 1, by omega⟩ : ℚ) := by
    have h := chainExponentMatrix_mul_mirrorTransformedCoord_last (by omega) haC T'
    rw [← hy_def, aC_last_eq (by omega) hk_last hC] at h
    exact h
  have hlast_lt_d : (T' ⟨n - 1, by omega⟩ : ℚ) < (d : ℚ) := by
    have hlt := hT' ⟨n - 1, by omega⟩
    rw [aC_last_eq (by omega) hk_last hC] at hlt
    exact Nat.cast_lt.mpr hlt
  have hlast_nonneg : 0 ≤ y ⟨n - 1, by omega⟩ := by
    have h0 : (0 : ℚ) ≤ (T' ⟨n - 1, by omega⟩ : ℚ) := Nat.cast_nonneg _
    nlinarith
  have hlast_lt_one : y ⟨n - 1, by omega⟩ < 1 := by nlinarith
  have hdown : ∀ (s : ℕ) (hs : s < n),
      -1 < y ⟨n - 1 - s, by omega⟩ ∧ y ⟨n - 1 - s, by omega⟩ < 1 := by
    intro s
    induction s with
    | zero =>
      intro _
      have h0 : (⟨n - 1 - 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
      rw [h0]
      exact ⟨by linarith, hlast_lt_one⟩
    | succ s ih =>
      intro hs
      obtain ⟨hprev_gt, hprev_lt⟩ := ih (by omega)
      have hstep := chainExponentMatrix_mul_mirrorTransformedCoord_of_lt haC T'
        (t := n - 1 - (s + 1)) (by omega)
      rw [← hy_def] at hstep
      have hsucc : (⟨n - 1 - (s + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - s, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hsucc] at hstep
      have ha_ge : (2 : ℚ) ≤ (aC ⟨n - 1 - (s + 1), by omega⟩ : ℚ) :=
        Nat.cast_le.mpr (haC ⟨n - 1 - (s + 1), by omega⟩)
      have ha_pos : (0 : ℚ) < (aC ⟨n - 1 - (s + 1), by omega⟩ : ℚ) := by linarith
      have hT_nonneg : (0 : ℚ) ≤ (T' ⟨n - 1 - (s + 1), by omega⟩ : ℚ) := Nat.cast_nonneg _
      have hT_le : (T' ⟨n - 1 - (s + 1), by omega⟩ : ℚ) ≤
          (aC ⟨n - 1 - (s + 1), by omega⟩ : ℚ) - 1 := by
        have hlt : T' ⟨n - 1 - (s + 1), by omega⟩ + 1 ≤ aC ⟨n - 1 - (s + 1), by omega⟩ :=
          hT' ⟨n - 1 - (s + 1), by omega⟩
        have hq : ((T' ⟨n - 1 - (s + 1), by omega⟩ + 1 : ℕ) : ℚ) ≤
            (aC ⟨n - 1 - (s + 1), by omega⟩ : ℚ) := Nat.cast_le.mpr hlt
        push_cast at hq; linarith
      refine ⟨?_, ?_⟩
      · have hprod : -(aC ⟨n - 1 - (s + 1), by omega⟩ : ℚ) <
            (aC ⟨n - 1 - (s + 1), by omega⟩ : ℚ) * y ⟨n - 1 - (s + 1), by omega⟩ := by
          nlinarith
        nlinarith
      · have hprod : (aC ⟨n - 1 - (s + 1), by omega⟩ : ℚ) * y ⟨n - 1 - (s + 1), by omega⟩ <
            (aC ⟨n - 1 - (s + 1), by omega⟩ : ℚ) := by
          nlinarith
        nlinarith
  refine ⟨hlast_nonneg, hlast_lt_one, fun i ↦ ?_⟩
  have hi_eq : i = ⟨n - 1 - (n - 1 - i.1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hi_eq]
  exact hdown (n - 1 - i.1) (by omega)

private lemma isChainMilnorExponent_odd_last_lt :
    ∀ (m : ℕ) (b μ : Fin (2 * m + 1) → ℕ),
      IsChainMilnorExponent b μ →
      (∀ (s : ℕ) (hs : s < m), μ ⟨2 * s, by omega⟩ + 1 = b ⟨2 * s, by omega⟩) →
      μ ⟨2 * m, by omega⟩ + 1 < b ⟨2 * m, by omega⟩
  | 0, b, μ, hμ, _ => (isChainMilnorExponent_one b μ).mp hμ
  | m + 1, b, μ, hμ, heq => by
    have hmem : (∀ i : Fin (2 * m + 3), μ i < b i) ∧ (μ 0 + 1 < b 0 ∨
        (μ 0 + 1 = b 0 ∧ μ 1 = 0 ∧
          IsChainMilnorExponent (fun i : Fin (2 * m + 1) ↦ b i.succ.succ)
            (fun i : Fin (2 * m + 1) ↦ μ i.succ.succ))) :=
      (isChainMilnorExponent_add_two b μ).mp hμ
    have h0 : μ 0 + 1 = b 0 := by
      have hz : (⟨2 * 0, by omega⟩ : Fin (2 * m + 3)) = 0 := Fin.ext rfl
      simpa only [hz] using heq 0 (by omega)
    rcases hmem.2 with hlt | ⟨_, _, htail⟩
    · exact False.elim (by omega)
    · have hrec := isChainMilnorExponent_odd_last_lt m
        (fun i : Fin (2 * m + 1) ↦ b i.succ.succ)
        (fun i : Fin (2 * m + 1) ↦ μ i.succ.succ) htail fun s hs ↦ by
          have hi : (⟨2 * s, by omega⟩ : Fin (2 * m + 1)).succ.succ =
              ⟨2 * (s + 1), by omega⟩ := Fin.ext (by simp; omega)
          change μ (⟨2 * s, by omega⟩ : Fin (2 * m + 1)).succ.succ + 1 =
            b (⟨2 * s, by omega⟩ : Fin (2 * m + 1)).succ.succ
          rw [hi]
          exact heq (s + 1) (by omega)
      have hm : (⟨2 * m, by omega⟩ : Fin (2 * m + 1)).succ.succ =
          ⟨2 * (m + 1), by omega⟩ := Fin.ext (by simp; omega)
      change μ (⟨2 * m, by omega⟩ : Fin (2 * m + 1)).succ.succ + 1 <
        b (⟨2 * m, by omega⟩ : Fin (2 * m + 1)).succ.succ at hrec
      rwa [hm] at hrec

private lemma isChainMilnorExponent_rev_zero_lt_of_all_even_eq {n : ℕ} (hn_odd : Odd n)
    {aC T' : Fin n → ℕ} (hchain : IsChainMilnorExponent (aC ∘ Fin.rev) (T' ∘ Fin.rev))
    (heven : ∀ (s : ℕ) (hs : 2 * s < n),
      T' ⟨n - 1 - 2 * s, by omega⟩ + 1 = aC ⟨n - 1 - 2 * s, by omega⟩) :
    False := by
  obtain ⟨m, hm⟩ := hn_odd
  subst hm
  have hlt := isChainMilnorExponent_odd_last_lt m (aC ∘ Fin.rev) (T' ∘ Fin.rev) hchain
    fun s hs ↦ by
      have hrev : Fin.rev (⟨2 * s, by omega⟩ : Fin (2 * m + 1)) =
          ⟨2 * m + 1 - 1 - 2 * s, by omega⟩ := by
        ext; simp [Fin.rev]
      dsimp only [Function.comp_apply]
      rw [hrev]
      exact heven s (by omega)
  have hrev_m : Fin.rev (⟨2 * m, by omega⟩ : Fin (2 * m + 1)) =
      ⟨2 * m + 1 - 1 - 2 * m, by omega⟩ := by
    ext; simp [Fin.rev]
  dsimp only [Function.comp_apply] at hlt
  rw [hrev_m] at hlt
  have heq_m := heven m (by omega)
  omega

private lemma chainToLoopMirrorExponent_last_props {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    {T' : Fin n → ℕ} (hchain : IsChainMilnorExponent (aC ∘ Fin.rev) (T' ∘ Fin.rev))
    (hint : ∀ v ∈ weightDivLattice k d,
      ∃ z : ℤ, ∑ i : Fin n, (v i : ℚ) * mirrorTransformedCoord (chainExponentMatrix aC) T' i =
        (z : ℚ)) :
    (chainToLoopMirrorExponent aL aC T' ⟨n - 1, by omega⟩ : ℚ) =
      (aL ⟨n - 1, by omega⟩ : ℚ) *
        mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨n - 1, by omega⟩ +
        mirrorTransformedCoord (chainExponentMatrix aC) T' ⟨0, by omega⟩ ∧
      chainToLoopMirrorExponent aL aC T' ⟨n - 1, by omega⟩ < aL ⟨n - 1, by omega⟩ := by
  let y := mirrorTransformedCoord (chainExponentMatrix aC) T'
  have hT'_lt : ∀ i : Fin n, T' i < aC i := fun i ↦ by
    simpa only [Function.comp_apply, Fin.rev_rev] using hchain.lt i.rev
  obtain ⟨hy_last_nonneg, hy_last_lt, hy_bounds⟩ :=
    mirrorTransformedCoord_chain_bounds hn hk_pos hk_last hd haC hC hT'_lt
  obtain ⟨_, hka⟩ := forall_weightDivLattice_integrality_props hn hk_last T' hint
  obtain ⟨z0, hz0⟩ := hka ⟨0, by omega⟩
  have hlast_eq : (d : ℚ) * y ⟨n - 1, by omega⟩ = (T' ⟨n - 1, by omega⟩ : ℚ) := by
    have h := chainExponentMatrix_mul_mirrorTransformedCoord_last (by omega) haC T'
    rwa [aC_last_eq (by omega) hk_last hC] at h
  have haL_last : (aL ⟨n - 1, by omega⟩ : ℚ) = (d : ℚ) - (k ⟨0, by omega⟩ : ℚ) := by
    have h := aL_last_add_k_zero_eq (by omega) hk_last hL
    have hq : ((aL ⟨n - 1, by omega⟩ + k ⟨0, by omega⟩ : ℕ) : ℚ) = (d : ℚ) := by exact_mod_cast h
    push_cast at hq; linarith
  let zlast : ℤ := (T' ⟨n - 1, by omega⟩ : ℤ) + z0
  have hzlast_eq : (aL ⟨n - 1, by omega⟩ : ℚ) * y ⟨n - 1, by omega⟩ + y ⟨0, by omega⟩ =
      (zlast : ℚ) := by
    rw [haL_last]
    push_cast [zlast]
    linarith
  have hzlast_nonneg : 0 ≤ zlast := by
    have haL_nonneg : (0 : ℚ) ≤ (aL ⟨n - 1, by omega⟩ : ℚ) := Nat.cast_nonneg _
    have hmul_nonneg : 0 ≤ (aL ⟨n - 1, by omega⟩ : ℚ) * y ⟨n - 1, by omega⟩ :=
      mul_nonneg haL_nonneg hy_last_nonneg
    have h0_gt : -1 < y ⟨0, by omega⟩ := (hy_bounds ⟨0, by omega⟩).1
    have hq : (-1 : ℚ) < (zlast : ℚ) := by linarith
    have hi : (-1 : ℤ) < zlast := Int.cast_lt.mp hq
    omega
  have hT_last_cast : (chainToLoopMirrorExponent aL aC T' ⟨n - 1, by omega⟩ : ℚ) =
      (aL ⟨n - 1, by omega⟩ : ℚ) * y ⟨n - 1, by omega⟩ + y ⟨0, by omega⟩ := by
    rw [chainToLoopMirrorExponent_last (by omega), hzlast_eq, Int.floor_intCast]
    exact_mod_cast Int.toNat_of_nonneg hzlast_nonneg
  refine ⟨hT_last_cast, ?_⟩
  have hzlast_le : zlast ≤ (aL ⟨n - 1, by omega⟩ : ℤ) := by
    have haL_pos : (0 : ℚ) < (aL ⟨n - 1, by omega⟩ : ℚ) := by
      have := haL ⟨n - 1, by omega⟩; exact_mod_cast (show 0 < aL ⟨n - 1, by omega⟩ by omega)
    have hmul_lt : (aL ⟨n - 1, by omega⟩ : ℚ) * y ⟨n - 1, by omega⟩ <
        (aL ⟨n - 1, by omega⟩ : ℚ) :=
      mul_lt_of_lt_one_right haL_pos hy_last_lt
    have h0_lt : y ⟨0, by omega⟩ < 1 := (hy_bounds ⟨0, by omega⟩).2
    have hq : (zlast : ℚ) < ((aL ⟨n - 1, by omega⟩ + 1 : ℕ) : ℚ) := by
      push_cast; linarith
    have hi : zlast < ((aL ⟨n - 1, by omega⟩ + 1 : ℕ) : ℤ) := Int.cast_lt.mp hq
    omega
  by_contra hnot
  have hzlast_eq_aL : zlast = (aL ⟨n - 1, by omega⟩ : ℤ) := by
    have hge : (aL ⟨n - 1, by omega⟩ : ℤ) ≤ zlast := by
      have hq : ((aL ⟨n - 1, by omega⟩ : ℕ) : ℚ) ≤ (zlast : ℚ) := by
        have : (aL ⟨n - 1, by omega⟩ : ℚ) ≤
            (chainToLoopMirrorExponent aL aC T' ⟨n - 1, by omega⟩ : ℚ) := by
          exact_mod_cast (show aL ⟨n - 1, by omega⟩ ≤
            chainToLoopMirrorExponent aL aC T' ⟨n - 1, by omega⟩ by omega)
        linarith
      exact Int.cast_le.mp hq
    omega
  have hd_ge := d_pos_of_four_le hn hk_pos hd
  have hd_pos : (0 : ℚ) < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  let r : ℕ := d - T' ⟨n - 1, by omega⟩
  have hr_pos : 1 ≤ r := by
    have hlt := hT'_lt ⟨n - 1, by omega⟩
    rw [aC_last_eq (by omega) hk_last hC] at hlt
    omega
  have hy_last_r : y ⟨n - 1, by omega⟩ = 1 - (r : ℚ) / (d : ℚ) := by
    have h1 : (T' ⟨n - 1, by omega⟩ : ℚ) = (d : ℚ) - (r : ℚ) := by
      have hle : T' ⟨n - 1, by omega⟩ ≤ d := by
        have hlt := hT'_lt ⟨n - 1, by omega⟩
        rw [aC_last_eq (by omega) hk_last hC] at hlt
        omega
      rw [Nat.cast_sub hle]
      ring
    rw [h1] at hlast_eq
    field_simp [hd_pos.ne'] at hlast_eq ⊢
    linarith
  have hy0_r : y ⟨0, by omega⟩ = (r : ℚ) - (r : ℚ) * (k ⟨0, by omega⟩ : ℚ) / (d : ℚ) := by
    have hq : (zlast : ℚ) = (aL ⟨n - 1, by omega⟩ : ℚ) := by exact_mod_cast hzlast_eq_aL
    rw [← hzlast_eq, haL_last, hy_last_r] at hq
    field_simp [hd_pos.ne'] at hq ⊢
    linarith
  have hr_eq_one : r = 1 := by
    have hC0 := chain_row_of_lt aC k hC (t := 0) (by omega)
    have haC0 : 2 ≤ aC ⟨0, by omega⟩ := haC ⟨0, by omega⟩
    have hk0 : 1 ≤ k ⟨0, by omega⟩ := hk_pos ⟨0, by omega⟩
    have hk1 : 1 ≤ k ⟨1, by omega⟩ := hk_pos ⟨1, by omega⟩
    have h2dk : d < 2 * (d - k ⟨0, by omega⟩) := by
      have h2k0 : 2 * k ⟨0, by omega⟩ + 1 ≤ d := by
        have hmul : 2 * k ⟨0, by omega⟩ ≤ aC ⟨0, by omega⟩ * k ⟨0, by omega⟩ :=
          Nat.mul_le_mul_right _ haC0
        have hk01 : (⟨0 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := Fin.ext rfl
        rw [hk01] at hC0
        omega
      omega
    have hlt1 : y ⟨0, by omega⟩ < 1 := (hy_bounds ⟨0, by omega⟩).2
    rw [hy0_r] at hlt1
    have hmul_lt : (r : ℚ) * ((d : ℚ) - (k ⟨0, by omega⟩ : ℚ)) < (d : ℚ) := by
      field_simp [hd_pos.ne'] at hlt1 ⊢
      linarith
    have hmul_nat : r * (d - k ⟨0, by omega⟩) < d := by
      have hle : k ⟨0, by omega⟩ ≤ d := by omega
      have hq : ((r * (d - k ⟨0, by omega⟩) : ℕ) : ℚ) < (d : ℚ) := by
        rw [Nat.cast_mul, Nat.cast_sub hle]
        exact hmul_lt
      exact Nat.cast_lt.mp hq
    by_contra hr1
    have hr2 : 2 ≤ r := by omega
    have hge : 2 * (d - k ⟨0, by omega⟩) ≤ r * (d - k ⟨0, by omega⟩) :=
      Nat.mul_le_mul_right _ hr2
    omega
  have hy_last_one : y ⟨n - 1, by omega⟩ = 1 - 1 / (d : ℚ) := by
    rw [hy_last_r, hr_eq_one, Nat.cast_one]
  have hparity : ∀ (s : ℕ) (hs : s < n),
      if s % 2 = 0 then y ⟨n - 1 - s, by omega⟩ = 1 - (k ⟨n - 1 - s, by omega⟩ : ℚ) / (d : ℚ)
      else y ⟨n - 1 - s, by omega⟩ = -(k ⟨n - 1 - s, by omega⟩ : ℚ) / (d : ℚ) := by
    intro s
    induction s with
    | zero =>
      intro _
      simp only [Nat.zero_mod, ↓reduceIte, Nat.sub_zero]
      have hkn : (k ⟨n - 1, by omega⟩ : ℚ) = 1 := by rw [hk_last, Nat.cast_one]
      rw [hkn, hy_last_one]
    | succ s ih =>
      intro hs
      have ih' := ih (by omega)
      let t := n - 1 - (s + 1)
      have ht_lt : t + 1 < n := by dsimp [t]; omega
      have hsucc : (⟨t + 1, ht_lt⟩ : Fin n) = ⟨n - 1 - s, by omega⟩ := Fin.ext (by dsimp [t]; omega)
      obtain ⟨zt, hzt⟩ := hka ⟨t, by omega⟩
      have hyt_eq : y ⟨t, by omega⟩ =
          ((zt + (k ⟨t, by omega⟩ : ℤ) : ℤ) : ℚ) - (k ⟨t, by omega⟩ : ℚ) / (d : ℚ) := by
        change y ⟨t, by omega⟩ - (k ⟨t, by omega⟩ : ℚ) * y ⟨n - 1, by omega⟩ = (zt : ℚ) at hzt
        rw [hy_last_one] at hzt
        push_cast
        have : (k ⟨t, by omega⟩ : ℚ) * (1 - 1 / (d : ℚ)) =
            (k ⟨t, by omega⟩ : ℚ) - (k ⟨t, by omega⟩ : ℚ) / (d : ℚ) := by ring
        linarith
      let wt : ℤ := zt + (k ⟨t, by omega⟩ : ℤ)
      have hwt_cases : wt = 0 ∨ wt = 1 := by
        have hk_pos_q : (0 : ℚ) < (k ⟨t, by omega⟩ : ℚ) := Nat.cast_pos.mpr (hk_pos ⟨t, by omega⟩)
        have hk_lt_q : (k ⟨t, by omega⟩ : ℚ) < (d : ℚ) :=
          Nat.cast_lt.mpr (k_lt_d_of_four_le hn hk_pos hd ⟨t, by omega⟩)
        have hdiv_pos : 0 < (k ⟨t, by omega⟩ : ℚ) / (d : ℚ) := div_pos hk_pos_q hd_pos
        have hdiv_lt : (k ⟨t, by omega⟩ : ℚ) / (d : ℚ) < 1 := (div_lt_one hd_pos).mpr hk_lt_q
        have hgt : -1 < y ⟨t, by omega⟩ := (hy_bounds ⟨t, by omega⟩).1
        have hlt : y ⟨t, by omega⟩ < 1 := (hy_bounds ⟨t, by omega⟩).2
        have hw_gt : (-1 : ℚ) < (wt : ℚ) := by dsimp [wt]; linarith
        have hw_lt : (wt : ℚ) < 2 := by dsimp [wt]; linarith
        have hi_gt : (-1 : ℤ) < wt := Int.cast_lt.mp hw_gt
        have hi_lt : wt < 2 := Int.cast_lt.mp hw_lt
        omega
      have hstep := chainExponentMatrix_mul_mirrorTransformedCoord_of_lt haC T' ht_lt
      rw [hsucc] at hstep
      have hCt : ((aC ⟨t, by omega⟩ * k ⟨t, by omega⟩ + k ⟨n - 1 - s, by omega⟩ : ℕ) : ℚ) =
          (d : ℚ) := by
        have h := chain_row_of_lt aC k hC ht_lt
        have hidx : (⟨t + 1, ht_lt⟩ : Fin n) = ⟨n - 1 - s, by omega⟩ := hsucc
        rw [hidx] at h
        exact_mod_cast h
      by_cases hs_even : s % 2 = 0
      · have hs1_odd : (s + 1) % 2 ≠ 0 := by omega
        simp only [hs1_odd, ↓reduceIte]
        simp only [hs_even, ↓reduceIte] at ih'
        rcases hwt_cases with hwt0 | hwt1
        · change y ⟨t, by omega⟩ = -(k ⟨t, by omega⟩ : ℚ) / (d : ℚ)
          rw [hyt_eq]
          have hwt_q : ((zt + (k ⟨t, by omega⟩ : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast hwt0
          rw [hwt_q, zero_sub, neg_div]
        · exfalso
          have hwt_q : ((zt + (k ⟨t, by omega⟩ : ℤ) : ℤ) : ℚ) = 1 := by exact_mod_cast hwt1
          have hyt_one : y ⟨t, by omega⟩ = 1 - (k ⟨t, by omega⟩ : ℚ) / (d : ℚ) := by
            rw [hyt_eq, hwt_q]
          have hTt_eq : (T' ⟨t, by omega⟩ : ℚ) = (aC ⟨t, by omega⟩ : ℚ) := by
            change (aC ⟨t, by omega⟩ : ℚ) * y ⟨t, by omega⟩ + y ⟨n - 1 - s, by omega⟩ =
              (T' ⟨t, by omega⟩ : ℚ) at hstep
            rw [hyt_one, ih'] at hstep
            have hcalc : (aC ⟨t, by omega⟩ : ℚ) * (1 - (k ⟨t, by omega⟩ : ℚ) / (d : ℚ)) +
                (1 - (k ⟨n - 1 - s, by omega⟩ : ℚ) / (d : ℚ)) =
                (aC ⟨t, by omega⟩ : ℚ) + 1 -
                  ((aC ⟨t, by omega⟩ * k ⟨t, by omega⟩ +
                    k ⟨n - 1 - s, by omega⟩ : ℕ) : ℚ) / (d : ℚ) := by
              push_cast; ring
            rw [hcalc, hCt, div_self hd_pos.ne'] at hstep
            linarith
          have hTt_nat : T' ⟨t, by omega⟩ = aC ⟨t, by omega⟩ := Nat.cast_injective hTt_eq
          have hTt_lt := hT'_lt ⟨t, by omega⟩
          omega
      · have hs1_even : (s + 1) % 2 = 0 := by omega
        simp only [hs1_even, ↓reduceIte]
        simp only [hs_even, ↓reduceIte] at ih'
        rcases hwt_cases with hwt0 | hwt1
        · exfalso
          have hwt_q : ((zt + (k ⟨t, by omega⟩ : ℤ) : ℤ) : ℚ) = 0 := by exact_mod_cast hwt0
          have hyt_neg : y ⟨t, by omega⟩ = -(k ⟨t, by omega⟩ : ℚ) / (d : ℚ) := by
            rw [hyt_eq, hwt_q, zero_sub, neg_div]
          have hTt_eq : (T' ⟨t, by omega⟩ : ℚ) = -1 := by
            change (aC ⟨t, by omega⟩ : ℚ) * y ⟨t, by omega⟩ + y ⟨n - 1 - s, by omega⟩ =
              (T' ⟨t, by omega⟩ : ℚ) at hstep
            rw [hyt_neg, ih'] at hstep
            have hcalc : (aC ⟨t, by omega⟩ : ℚ) * (-(k ⟨t, by omega⟩ : ℚ) / (d : ℚ)) +
                (-(k ⟨n - 1 - s, by omega⟩ : ℚ) / (d : ℚ)) =
                -((aC ⟨t, by omega⟩ * k ⟨t, by omega⟩ +
                    k ⟨n - 1 - s, by omega⟩ : ℕ) : ℚ) / (d : ℚ) := by
              push_cast; ring
            rw [hcalc, hCt, neg_div, div_self hd_pos.ne'] at hstep
            linarith
          have hTt_nonneg : (0 : ℚ) ≤ (T' ⟨t, by omega⟩ : ℚ) := Nat.cast_nonneg _
          linarith
        · change y ⟨t, by omega⟩ = 1 - (k ⟨t, by omega⟩ : ℚ) / (d : ℚ)
          rw [hyt_eq]
          have hwt_q : ((zt + (k ⟨t, by omega⟩ : ℤ) : ℤ) : ℚ) = 1 := by exact_mod_cast hwt1
          rw [hwt_q]
  refine isChainMilnorExponent_rev_zero_lt_of_all_even_eq hn_odd hchain fun u hu ↦ ?_
  cases u with
  | zero =>
    have h0 : (⟨n - 1 - 2 * 0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
    rw [h0, aC_last_eq (by omega) hk_last hC]
    omega
  | succ u =>
    let t := n - 1 - 2 * (u + 1)
    have ht_lt : t + 1 < n := by dsimp [t]; omega
    have hstep := chainExponentMatrix_mul_mirrorTransformedCoord_of_lt haC T' ht_lt
    have hsucc : (⟨t + 1, ht_lt⟩ : Fin n) = ⟨n - 1 - (2 * u + 1), by omega⟩ :=
      Fin.ext (by dsimp [t]; omega)
    rw [hsucc] at hstep
    have heven_y := hparity (2 * (u + 1)) (by omega)
    have hodd_y := hparity (2 * u + 1) (by omega)
    have hmod_e : (2 * (u + 1)) % 2 = 0 := by omega
    have hmod_o : (2 * u + 1) % 2 ≠ 0 := by omega
    simp only [hmod_e, ↓reduceIte] at heven_y
    simp only [hmod_o, ↓reduceIte] at hodd_y
    have hCt : ((aC ⟨t, by omega⟩ * k ⟨t, by omega⟩ +
        k ⟨n - 1 - (2 * u + 1), by omega⟩ : ℕ) : ℚ) = (d : ℚ) := by
      have h := chain_row_of_lt aC k hC ht_lt
      rw [hsucc] at h
      exact_mod_cast h
    have hTt_eq : (T' ⟨t, by omega⟩ : ℚ) = (aC ⟨t, by omega⟩ : ℚ) - 1 := by
      change (aC ⟨t, by omega⟩ : ℚ) * y ⟨t, by omega⟩ + y ⟨n - 1 - (2 * u + 1), by omega⟩ =
        (T' ⟨t, by omega⟩ : ℚ) at hstep
      rw [heven_y, hodd_y] at hstep
      have hcalc : (aC ⟨t, by omega⟩ : ℚ) * (1 - (k ⟨t, by omega⟩ : ℚ) / (d : ℚ)) +
          (-(k ⟨n - 1 - (2 * u + 1), by omega⟩ : ℚ) / (d : ℚ)) =
          (aC ⟨t, by omega⟩ : ℚ) -
            ((aC ⟨t, by omega⟩ * k ⟨t, by omega⟩ +
              k ⟨n - 1 - (2 * u + 1), by omega⟩ : ℕ) : ℚ) / (d : ℚ) := by
        push_cast; ring
      rw [hcalc, hCt, div_self hd_pos.ne'] at hstep
      linarith
    have haC_pos : 1 ≤ aC ⟨t, by omega⟩ := by have := haC ⟨t, by omega⟩; omega
    have hTt_nat : T' ⟨t, by omega⟩ = aC ⟨t, by omega⟩ - 1 := by
      have hq : (T' ⟨t, by omega⟩ : ℚ) = ((aC ⟨t, by omega⟩ - 1 : ℕ) : ℚ) := by
        rw [Nat.cast_sub haC_pos, Nat.cast_one]
        exact hTt_eq
      exact Nat.cast_injective hq
    change T' ⟨t, by omega⟩ + 1 = aC ⟨t, by omega⟩
    omega

/-- **Backward equation `\eqref{R-B}`**: for odd $n \ge 5$, the backward map
$T(1) = \mathrm{chainToLoopMirrorExponent}(a^L, a^C, T(2))$ preserves the transformed rational
period coordinates $y_i = \sum_j T_j (B^{\mathsf{T}})_{j, i}$. -/
theorem mirrorTransformedCoord_chainToLoopMirrorExponent {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    {deg : ℕ} {T' : Fin n → ℕ} (hT' : T' ∈ mirrorChainChiralExponents aC deg) :
    mirrorTransformedCoord (loopExponentMatrix aL) (chainToLoopMirrorExponent aL aC T') =
      mirrorTransformedCoord (chainExponentMatrix aC) T' := by
  rw [mem_mirrorChainChiralExponents_iff] at hT'
  let y := mirrorTransformedCoord (chainExponentMatrix aC) T'
  let T := chainToLoopMirrorExponent aL aC T'
  have hint :=
    (chain_slInvariant_iff_forall_weightDivLattice hn hk_pos hk_last hd haC hC T').mp hT'.2.2
  obtain ⟨hT_last_cast, _⟩ := chainToLoopMirrorExponent_last_props hn hn_odd hk_pos hk_last hd
    haL haC hL hC hT'.1 hint
  have hML := isNonsingularExponent_loopExponentMatrix (by omega) haL
  refine mirrorTransformedCoord_eq_of_mul_eq hML fun i ↦ ?_
  rw [loopExponentMatrix_mul_vec_apply (by omega) aL y i]
  by_cases hi : i.1 + 1 < n
  · have hT_lt : T ⟨i.1, by omega⟩ = T' ⟨i.1, by omega⟩ :=
      chainToLoopMirrorExponent_of_lt aL aC T' (i := ⟨i.1, by omega⟩) hi
    have ha_eq : aL ⟨i.1, by omega⟩ = aC ⟨i.1, by omega⟩ := aL_eq_aC_of_lt hk_pos hL hC hi
    have hmod : (i.1 + 1) % n = i.1 + 1 := Nat.mod_eq_of_lt hi
    have hidx : (⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨i.1 + 1, hi⟩ :=
      Fin.ext hmod
    have hrowC := chainExponentMatrix_mul_mirrorTransformedCoord_of_lt haC T' hi
    have hL_eq : (aL i : ℚ) * y i + y ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ =
        (aL ⟨i.1, by omega⟩ : ℚ) * y ⟨i.1, by omega⟩ + y ⟨i.1 + 1, hi⟩ := by
      rw [hidx]
    rw [hL_eq, ha_eq, hrowC]
    exact congrArg Nat.cast hT_lt.symm
  · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by have := i.2; omega)
    have hmod : ((⟨n - 1, by omega⟩ : Fin n).1 + 1) % n = 0 := by
      dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    have hidx : (⟨((⟨n - 1, by omega⟩ : Fin n).1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨0, by omega⟩ := Fin.ext hmod
    rw [hil, hidx, hT_last_cast]

/-- Backward bijection containment: for odd $n \ge 5$, `chainToLoopMirrorExponent aL aC` maps
`mirrorChainChiralExponents aC (m * (chainExponentMatrix aC)ᵀ.clearedWeightDegree)` into
`mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree)`. -/
theorem chainToLoopMirrorExponent_mem_mirrorLoopChiralExponents {n : ℕ} (hn : 4 ≤ n)
    (hn_odd : Odd n) {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    (m : ℕ) {T' : Fin n → ℕ}
    (hT' : T' ∈ mirrorChainChiralExponents aC (m * (chainExponentMatrix aC)ᵀ.clearedWeightDegree)) :
    chainToLoopMirrorExponent aL aC T' ∈
      mirrorLoopChiralExponents aL (m * (loopExponentMatrix aL)ᵀ.clearedWeightDegree) := by
  have hcoord := mirrorTransformedCoord_chainToLoopMirrorExponent hn hn_odd hk_pos hk_last hd
    haL haC hL hC hT'
  rw [mem_mirrorChainChiralExponents_iff] at hT'
  rw [mem_mirrorLoopChiralExponents_iff]
  have hint :=
    (chain_slInvariant_iff_forall_weightDivLattice hn hk_pos hk_last hd haC hC T').mp hT'.2.2
  obtain ⟨_, hT_last_lt⟩ := chainToLoopMirrorExponent_last_props hn hn_odd hk_pos hk_last hd
    haL haC hL hC hT'.1 hint
  have hT'_lt : ∀ i : Fin n, T' i < aC i := fun i ↦ by
    simpa only [Function.comp_apply, Fin.rev_rev] using hT'.1.lt i.rev
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · by_cases hi : i.1 + 1 < n
    · have hi_eq : i = ⟨i.1, by omega⟩ := Fin.ext rfl
      rw [hi_eq, chainToLoopMirrorExponent_of_lt aL aC T' (i := ⟨i.1, by omega⟩) hi,
        aL_eq_aC_of_lt hk_pos hL hC hi]
      exact hT'_lt ⟨i.1, by omega⟩
    · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by have := i.2; omega)
      rw [hil]
      exact hT_last_lt
  · exact degree_mul_eq_of_mirrorTransformedCoord_eq
      (chainTranspose_calabiYau hn hk_pos hk_last hd haC hC).1
      (loopTranspose_calabiYau hn hk_pos hk_last hd haL hL).1
      hcoord.symm hT'.2.1
  · rw [loop_slInvariant_iff_forall_weightDivLattice hn hk_pos hk_last hd haL hL]
    intro v hv
    simpa only [hcoord] using hint v hv

/-- `chainToLoopMirrorExponent aL aC` is left inverse to `loopToChainMirrorExponent aL d` on
`mirrorLoopChiralExponents aL deg` for odd $n \ge 5$. -/
theorem chainToLoopMirrorExponent_loopToChainMirrorExponent {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    {deg : ℕ} {T : Fin n → ℕ} (hT : T ∈ mirrorLoopChiralExponents aL deg) :
    chainToLoopMirrorExponent aL aC (loopToChainMirrorExponent aL d T) = T := by
  have hcoord :=
    mirrorTransformedCoord_loopToChainMirrorExponent hn hn_odd hk_pos hk_last hd haL haC hL hC hT
  ext i
  by_cases hi : i.1 + 1 < n
  · rw [chainToLoopMirrorExponent_of_lt aL aC _ hi, loopToChainMirrorExponent_of_lt aL d T hi]
  · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by have := i.2; omega)
    rw [hil, chainToLoopMirrorExponent_last (by omega), hcoord]
    have hrow := loopExponentMatrix_mul_mirrorTransformedCoord (by omega) haL T ⟨n - 1, by omega⟩
    have hmod : ((⟨n - 1, by omega⟩ : Fin n).1 + 1) % n = 0 := by
      dsimp; rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    have hidx : (⟨((⟨n - 1, by omega⟩ : Fin n).1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
        ⟨0, by omega⟩ := Fin.ext hmod
    rw [hidx] at hrow
    rw [hrow, Int.floor_natCast, Int.toNat_natCast]

/-- `loopToChainMirrorExponent aL d` is left inverse to `chainToLoopMirrorExponent aL aC` on
`mirrorChainChiralExponents aC deg` for odd $n \ge 5$. -/
theorem loopToChainMirrorExponent_chainToLoopMirrorExponent {n : ℕ} (hn : 4 ≤ n) (hn_odd : Odd n)
    {aL aC k : Fin n → ℕ} {d : ℕ}
    (hk_pos : ∀ i : Fin n, 1 ≤ k i) (hk_last : k ⟨n - 1, by omega⟩ = 1)
    (hd : d = ∑ i : Fin n, k i) (haL : ∀ i : Fin n, 2 ≤ aL i)
    (haC : ∀ i : Fin n, 2 ≤ aC i)
    (hL : ∀ i : Fin n, ∑ j : Fin n, loopExponentMatrix aL i j * k j = d)
    (hC : ∀ i : Fin n, ∑ j : Fin n, chainExponentMatrix aC i j * k j = d)
    {deg : ℕ} {T' : Fin n → ℕ} (hT' : T' ∈ mirrorChainChiralExponents aC deg) :
    loopToChainMirrorExponent aL d (chainToLoopMirrorExponent aL aC T') = T' := by
  have hcoord := mirrorTransformedCoord_chainToLoopMirrorExponent hn hn_odd hk_pos hk_last hd
    haL haC hL hC hT'
  ext i
  by_cases hi : i.1 + 1 < n
  · rw [loopToChainMirrorExponent_of_lt aL d _ hi, chainToLoopMirrorExponent_of_lt aL aC T' hi]
  · have hil : i = ⟨n - 1, by omega⟩ := Fin.ext (show i.1 = n - 1 by have := i.2; omega)
    rw [hil, loopToChainMirrorExponent_last (by omega), hcoord]
    have hrow := chainExponentMatrix_mul_mirrorTransformedCoord_last (by omega) haC T'
    rw [aC_last_eq (by omega) hk_last hC] at hrow
    rw [hrow, Int.floor_natCast, Int.toNat_natCast]


end LoopChainMirrorBijection

end Papers.arxiv_2012_03320
