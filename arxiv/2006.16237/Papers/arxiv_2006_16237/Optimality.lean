module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomin Li, "Webster Sequences,
   Apportionment Problems, and Just-In-Time Sequencing", arXiv:2006.16237v4,
   https://arxiv.org/abs/2006.16237, DOI: https://doi.org/10.1016/j.dam.2021.09.020. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2006_16237.Defs
public import Papers.arxiv_2006_16237.Auxiliary

import PaperLib.NumberTheory.Equidistribution.MultiDim

/-!
# Optimality of Three-Part Webster Sequence Partitions

Formalizes Section 7 (`Optimality`) of `main.tex`
(`arXiv:2006.16237v4`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2006_16237.graham_disjointness` (Lemma 7.1): Graham's criterion
  for disjoint Webster sequences $W_\alpha$ and $W_\beta$, proved unconditionally via 1D and 2D
  Kronecker--Weyl equidistribution.
- `Papers.arxiv_2006_16237.no_partition_two_exact_webster`,
  `Papers.arxiv_2006_16237.no_fin_partition_two_exact_webster`,
  `Papers.arxiv_2006_16237.no_partition₃_two_exact_webster`
  (Theorem 7.2): impossibility of partitioning $\mathbb{N}_{>0}$
  into three or more sequences containing two exact Webster sequences when $1, \alpha, \beta$ are
  $\mathbb{Q}$-linearly independent.
- `Papers.arxiv_2006_16237.optimality_one_sided_impossible_of_half_lt_alpha`,
  `Papers.arxiv_2006_16237.optimality_one_sided_impossible`
  (Theorem 7.3): impossibility of strengthening the perturbation
  bound $\widetilde{b}(n) - b(n) \in \{-1, 0, 1\}$ to either $\{0, 1\}$ or $\{-1, 0\}$ when
  $\alpha > 1/3$ and $\gamma < 1/2$.
-/

public section

namespace Papers.arxiv_2006_16237

/-! ### One-dimensional Kronecker--Weyl box-hit helper -/

private lemma linearIndependent_cons_one_singleton {α : ℝ} (hα : Irrational α) :
    LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α]) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  simp only [Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Rat.smul_def, mul_one] at hc
  have hc1 : c 1 = 0 := by
    by_contra hne
    have hrat : α = (((-c 0 / c 1 : ℚ)) : ℝ) := by
      push_cast; rw [eq_div_iff (Rat.cast_ne_zero.mpr hne)]; linarith
    exact hα ⟨-c 0 / c 1, hrat.symm⟩
  have hc0 : c 0 = 0 := by
    have h0 : ((c 0 : ℚ) : ℝ) = 0 := by
      rw [hc1, Rat.cast_zero, zero_mul, add_zero] at hc; exact hc
    exact_mod_cast h0
  intro i; fin_cases i <;> assumption

private lemma exists_nat_fract_mul_add_mem_Ioo {τ : ℝ} (hτ : Irrational τ) (η : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ t : ℕ, 1 ≤ t ∧ a < Int.fract ((t : ℝ) * τ + η) ∧ Int.fract ((t : ℝ) * τ + η) < b := by
  classical
  have hT := Real.tendsto_card_filter_fract_nat_mul_add_Ioo
    (linearIndependent_cons_one_singleton hτ) (fun _ ↦ η) (fun _ ↦ a) (fun _ ↦ b)
    (fun _ ↦ ha) (fun _ ↦ hab.le) (fun _ ↦ hb)
  simp only [Fin.forall_fin_one, Fin.prod_univ_one] at hT
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (hT.eventually (Ioi_mem_nhds (sub_pos.mpr hab)))
  set N : ℕ := max 1 N₀
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hratio :
      0 < (((Finset.Icc 1 N).filter fun n : ℕ ↦
        a < Int.fract ((n : ℝ) * τ + η) ∧ Int.fract ((n : ℝ) * τ + η) < b).card : ℝ) /
        (N : ℝ) :=
    hN₀ N (le_max_right 1 N₀)
  have hcard_pos :
      0 < ((Finset.Icc 1 N).filter fun n : ℕ ↦
        a < Int.fract ((n : ℝ) * τ + η) ∧ Int.fract ((n : ℝ) * τ + η) < b).card := by
    by_contra h0
    have heq0 : ((Finset.Icc 1 N).filter fun n : ℕ ↦
        a < Int.fract ((n : ℝ) * τ + η) ∧ Int.fract ((n : ℝ) * τ + η) < b).card = 0 := by
      omega
    rw [heq0, Nat.cast_zero, zero_div] at hratio
    exact lt_irrefl 0 hratio
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hcard_pos
  rw [Finset.mem_filter, Finset.mem_Icc] at ht
  exact ⟨t, ht.1.1, ht.2⟩

/-! ### Graham's disjointness criterion -/

private lemma not_disjoint_of_not_irrational_left {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hα_rat : ¬ Irrational α) (hβ_irr : Irrational β)
    (hdisj : Disjoint (websterSet α) (websterSet β)) : False := by
  rw [Irrational] at hα_rat; push Not at hα_rat
  obtain ⟨r, hr⟩ := hα_rat
  set q : ℕ := r.den
  have hq_pos : 0 < q := r.pos
  have hqα : (q : ℝ) * α = (r.num : ℝ) := by
    rw [← hr]
    have hmul : (r.num : ℝ) = (r : ℝ) * (q : ℝ) := by exact_mod_cast r.mul_den_eq_num.symm
    linarith
  have hτ_irr : Irrational ((q : ℝ) * β) := by
    simpa using hβ_irr.natCast_mul hq_pos.ne'
  set m₀ : ℕ := websterSeq α 1
  have hm₀_pos : 0 < m₀ := websterSeq_pos hα0 Nat.one_pos
  have hm₀_mem : m₀ ∈ websterSet α := (mem_websterSet_iff).mpr ⟨1, Nat.one_pos, rfl⟩
  have hm₀_lt : shiftFract α m₀ < α := (mem_websterSet_iff_shiftFract hα0 hα1 hm₀_pos).mp hm₀_mem
  obtain ⟨t, _, _, ht_lt⟩ :=
    exists_nat_fract_mul_add_mem_Ioo hτ_irr ((m₀ : ℝ) * β + 1 / 2) le_rfl hβ0 hβ1.le
  set m : ℕ := m₀ + q * t
  have hm_pos : 0 < m := by omega
  have hshift_a : shiftFract α m = shiftFract α m₀ := by
    rw [shiftFract_def, shiftFract_def]
    have heq : ((m : ℕ) : ℝ) * α + 1 / 2 =
        ((m₀ : ℝ) * α + 1 / 2) + ((r.num * (t : ℤ) : ℤ) : ℝ) := by
      dsimp only [m]; push_cast
      calc ((m₀ : ℝ) + (q : ℝ) * (t : ℝ)) * α + 1 / 2
          = ((m₀ : ℝ) * α + 1 / 2) + ((q : ℝ) * α) * (t : ℝ) := by ring
        _ = ((m₀ : ℝ) * α + 1 / 2) + (r.num : ℝ) * (t : ℝ) := by rw [hqα]
    rw [heq, Int.fract_add_intCast]
  have hshift_b : shiftFract β m =
      Int.fract ((t : ℝ) * ((q : ℝ) * β) + ((m₀ : ℝ) * β + 1 / 2)) := by
    rw [shiftFract_def]
    have heq : ((m : ℕ) : ℝ) * β + 1 / 2 =
        (t : ℝ) * ((q : ℝ) * β) + ((m₀ : ℝ) * β + 1 / 2) := by
      dsimp only [m]; push_cast; ring
    rw [heq]
  have hm_a : m ∈ websterSet α :=
    (mem_websterSet_iff_shiftFract hα0 hα1 hm_pos).mpr (hshift_a ▸ hm₀_lt)
  have hm_b : m ∈ websterSet β :=
    (mem_websterSet_iff_shiftFract hβ0 hβ1 hm_pos).mpr (hshift_b ▸ ht_lt)
  exact Set.disjoint_left.mp hdisj hm_a hm_b

private lemma nat_gcd_three_div_gcd {x y z : ℕ} (hz : z ≠ 0) :
    let d := Nat.gcd (Nat.gcd x y) z
    1 ≤ d ∧ Nat.gcd (Nat.gcd (x / d) (y / d)) (z / d) = 1 := by
  set d : ℕ := Nat.gcd (Nat.gcd x y) z
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hz (Nat.eq_zero_of_gcd_eq_zero_right h0)
  refine ⟨hd_pos, ?_⟩
  have hdx : d ∣ x := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hdy : d ∣ y := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hdz : d ∣ z := Nat.gcd_dvd_right _ _
  set g : ℕ := Nat.gcd (Nat.gcd (x / d) (y / d)) (z / d)
  have hgx : d * g ∣ x := by
    have hg1 : g ∣ x / d := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    simpa [Nat.mul_div_cancel' hdx] using mul_dvd_mul_left d hg1
  have hgy : d * g ∣ y := by
    have hg1 : g ∣ y / d := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    simpa [Nat.mul_div_cancel' hdy] using mul_dvd_mul_left d hg1
  have hgz : d * g ∣ z := by
    have hg1 : g ∣ z / d := Nat.gcd_dvd_right (Nat.gcd (x / d) (y / d)) (z / d)
    simpa [Nat.mul_div_cancel' hdz] using mul_dvd_mul_left d hg1
  have hdg_dvd : d * g ∣ d := Nat.dvd_gcd (Nat.dvd_gcd hgx hgy) hgz
  have hg_le : g ≤ 1 := by
    have hle := Nat.le_of_dvd hd_pos hdg_dvd
    nlinarith
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 ↦ by
    have hzd0 : z / d = 0 := Nat.eq_zero_of_gcd_eq_zero_right h0
    have : 0 < z / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdz) hd_pos
    omega
  omega

private lemma exists_int_linear_rel_of_not_linearIndependent {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) (hnoq : ¬ ∃ q : ℚ, α = (q : ℝ) * β)
    (hnli : ¬ LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) :
    ∃ a b c : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ 0 < c ∧ (a : ℝ) * α + (b : ℝ) * β = (c : ℝ) ∧
      Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1 := by
  rw [Fintype.linearIndependent_iff] at hnli
  push Not at hnli
  obtain ⟨f, hsum, hne⟩ := hnli
  rw [Fin.sum_univ_three] at hsum
  simp only [Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, Rat.smul_def, mul_one] at hsum
  change ((f 0 : ℚ) : ℝ) + ((f 1 : ℚ) : ℝ) * α + ((f 2 : ℚ) : ℝ) * β = 0 at hsum
  set d₀ : ℤ := ((f 0).den : ℤ)
  set d₁ : ℤ := ((f 1).den : ℤ)
  set d₂ : ℤ := ((f 2).den : ℤ)
  have hd₀_pos : (0 : ℤ) < d₀ := Int.natCast_pos.mpr (f 0).pos
  have hd₁_pos : (0 : ℤ) < d₁ := Int.natCast_pos.mpr (f 1).pos
  have hd₂_pos : (0 : ℤ) < d₂ := Int.natCast_pos.mpr (f 2).pos
  set a₀ : ℤ := (f 1).num * d₀ * d₂
  set b₀ : ℤ := (f 2).num * d₀ * d₁
  set c₀ : ℤ := -(f 0).num * d₁ * d₂
  have hf₀ : ((f 0 : ℚ) : ℝ) * (d₀ : ℝ) = ((f 0).num : ℝ) := by
    exact_mod_cast (f 0).mul_den_eq_num
  have hf₁ : ((f 1 : ℚ) : ℝ) * (d₁ : ℝ) = ((f 1).num : ℝ) := by
    exact_mod_cast (f 1).mul_den_eq_num
  have hf₂ : ((f 2 : ℚ) : ℝ) * (d₂ : ℝ) = ((f 2).num : ℝ) := by
    exact_mod_cast (f 2).mul_den_eq_num
  have hrel₀ : (a₀ : ℝ) * α + (b₀ : ℝ) * β = (c₀ : ℝ) := by
    have hmul : (((f 0 : ℚ) : ℝ) + ((f 1 : ℚ) : ℝ) * α + ((f 2 : ℚ) : ℝ) * β) *
        ((d₀ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ)) = 0 := by rw [hsum, zero_mul]
    have ha' : (a₀ : ℝ) = ((f 1 : ℚ) : ℝ) * ((d₀ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ)) := by
      dsimp only [a₀]; push_cast; linear_combination -((d₀ : ℝ) * (d₂ : ℝ)) * hf₁
    have hb' : (b₀ : ℝ) = ((f 2 : ℚ) : ℝ) * ((d₀ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ)) := by
      dsimp only [b₀]; push_cast; linear_combination -((d₀ : ℝ) * (d₁ : ℝ)) * hf₂
    have hc' : (c₀ : ℝ) = -((f 0 : ℚ) : ℝ) * ((d₀ : ℝ) * (d₁ : ℝ) * (d₂ : ℝ)) := by
      dsimp only [c₀]; push_cast; linear_combination ((d₁ : ℝ) * (d₂ : ℝ)) * hf₀
    rw [ha', hb', hc']; linear_combination hmul
  have hnz : a₀ ≠ 0 ∨ b₀ ≠ 0 ∨ c₀ ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    fin_cases i
    · right; right
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Rat.num_ne_zero.mpr hi)) hd₁_pos.ne')
        hd₂_pos.ne'
    · left; exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr hi) hd₀_pos.ne') hd₂_pos.ne'
    · right; left
      exact mul_ne_zero (mul_ne_zero (Rat.num_ne_zero.mpr hi) hd₀_pos.ne') hd₁_pos.ne'
  have ha₀_ne : a₀ ≠ 0 := by
    intro ha0
    rw [ha0, Int.cast_zero, zero_mul, zero_add] at hrel₀
    have hb0 : b₀ ≠ 0 := by
      intro hb0; rw [hb0, Int.cast_zero, zero_mul] at hrel₀
      have hc0 : c₀ = 0 := by exact_mod_cast hrel₀.symm
      rcases hnz with h | h | h <;> contradiction
    exact hβ ⟨(c₀ : ℚ) / (b₀ : ℚ), by
      push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr hb0)]; linarith⟩
  have hb₀_ne : b₀ ≠ 0 := by
    intro hb0
    rw [hb0, Int.cast_zero, zero_mul, add_zero] at hrel₀
    exact hα ⟨(c₀ : ℚ) / (a₀ : ℚ), by
      push_cast; rw [div_eq_iff (Int.cast_ne_zero.mpr ha₀_ne)]; linarith⟩
  have hc₀_ne : c₀ ≠ 0 := by
    intro hc0
    rw [hc0, Int.cast_zero] at hrel₀
    exact hnoq ⟨-(b₀ : ℚ) / (a₀ : ℚ), by
      push_cast; rw [div_mul_eq_mul_div, eq_div_iff (Int.cast_ne_zero.mpr ha₀_ne)]; linarith⟩
  set a₁ : ℤ := if 0 < c₀ then a₀ else -a₀
  set b₁ : ℤ := if 0 < c₀ then b₀ else -b₀
  set c₁ : ℤ := if 0 < c₀ then c₀ else -c₀
  have ha₁_ne : a₁ ≠ 0 := by dsimp only [a₁]; split_ifs <;> omega
  have hb₁_ne : b₁ ≠ 0 := by dsimp only [b₁]; split_ifs <;> omega
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; split_ifs <;> omega
  have hrel₁ : (a₁ : ℝ) * α + (b₁ : ℝ) * β = (c₁ : ℝ) := by
    dsimp only [a₁, b₁, c₁]; split_ifs <;> [exact hrel₀; (push_cast; linarith)]
  set d : ℕ := Nat.gcd (Nat.gcd a₁.natAbs b₁.natAbs) c₁.natAbs
  obtain ⟨hd_pos, hgcd_div⟩ :=
    nat_gcd_three_div_gcd (Int.natAbs_ne_zero.mpr hc₁_pos.ne')
  have hd_ne : d ≠ 0 := Nat.ne_of_gt hd_pos
  have hda : (d : ℤ) ∣ a₁ :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _))
  have hdb : (d : ℤ) ∣ b₁ :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _))
  have hdc : (d : ℤ) ∣ c₁ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  set a : ℤ := a₁ / (d : ℤ)
  set b : ℤ := b₁ / (d : ℤ)
  set c : ℤ := c₁ / (d : ℤ)
  have ha_eq : (d : ℤ) * a = a₁ := Int.mul_ediv_cancel' hda
  have hb_eq : (d : ℤ) * b = b₁ := Int.mul_ediv_cancel' hdb
  have hc_eq : (d : ℤ) * c = c₁ := Int.mul_ediv_cancel' hdc
  have ha_ne : a ≠ 0 := fun h0 ↦ ha₁_ne (by rw [← ha_eq, h0, mul_zero])
  have hb_ne : b ≠ 0 := fun h0 ↦ hb₁_ne (by rw [← hb_eq, h0, mul_zero])
  have hc_pos : 0 < c := by nlinarith [show (0 : ℤ) < (d : ℤ) by exact_mod_cast hd_pos]
  have hd_real_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
  have hrel : (a : ℝ) * α + (b : ℝ) * β = (c : ℝ) := by
    apply mul_left_cancel₀ hd_real_ne
    have ha_r : (d : ℝ) * (a : ℝ) = (a₁ : ℝ) := by exact_mod_cast ha_eq
    have hb_r : (d : ℝ) * (b : ℝ) = (b₁ : ℝ) := by exact_mod_cast hb_eq
    have hc_r : (d : ℝ) * (c : ℝ) = (c₁ : ℝ) := by exact_mod_cast hc_eq
    linear_combination α * ha_r + β * hb_r + hrel₁ - hc_r
  have ha_abs : a.natAbs = a₁.natAbs / d := by
    have hmul : a₁.natAbs = d * a.natAbs := by
      have := congrArg Int.natAbs ha_eq; simpa [Int.natAbs_mul] using this.symm
    rw [hmul, Nat.mul_div_right _ hd_pos]
  have hb_abs : b.natAbs = b₁.natAbs / d := by
    have hmul : b₁.natAbs = d * b.natAbs := by
      have := congrArg Int.natAbs hb_eq; simpa [Int.natAbs_mul] using this.symm
    rw [hmul, Nat.mul_div_right _ hd_pos]
  have hc_abs : c.natAbs = c₁.natAbs / d := by
    have hmul : c₁.natAbs = d * c.natAbs := by
      have := congrArg Int.natAbs hc_eq; simpa [Int.natAbs_mul] using this.symm
    rw [hmul, Nat.mul_div_right _ hd_pos]
  exact ⟨a, b, c, ha_ne, hb_ne, hc_pos, hrel, by rw [ha_abs, hb_abs, hc_abs]; exact hgcd_div⟩

private lemma exists_int_shift_point {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c) (habc : (a : ℝ) * α + (b : ℝ) * β = (c : ℝ))
    (hnot : ¬ (0 < a ∧ 0 < b ∧ c = 1 ∧ a ≡ b [ZMOD 2])) :
    ∃ (n : ℤ) (u v : ℝ), 0 < u ∧ u < α ∧ 0 < v ∧ v < β ∧
      (a : ℝ) * u + (b : ℝ) * v = (n : ℝ) + ((a + b : ℤ) : ℝ) / 2 := by
  have hxy : ∃ (n : ℤ) (y : ℝ),
      y = (n : ℝ) + ((a + b : ℤ) : ℝ) / 2 ∧
      (y = 1 ∨ y = 1 / 2) ∧ (0 < a → 0 < b → y < (c : ℝ)) := by
    by_cases heven : (2 : ℤ) ∣ (a + b)
    · obtain ⟨m, hm⟩ := heven
      refine ⟨1 - m, 1, ?_, Or.inl rfl, fun ha' hb' ↦ ?_⟩
      · have hcast : ((a + b : ℤ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
        rw [hcast]; push_cast; ring
      · have hmod : a ≡ b [ZMOD 2] := by
          rw [Int.modEq_iff_dvd]
          refine ⟨-m + b, ?_⟩
          linarith
        have hc_ge2 : (2 : ℤ) ≤ c := by
          by_contra hc_lt
          have hc1 : c = 1 := by omega
          exact hnot ⟨ha', hb', hc1, hmod⟩
        exact_mod_cast (by omega : (1 : ℤ) < c)
    · have hmod1 : (a + b) % 2 = 1 := by omega
      set m : ℤ := (a + b - 1) / 2
      have hm : a + b = 2 * m + 1 := by omega
      refine ⟨-m, 1 / 2, ?_, Or.inr rfl, fun _ _ ↦ ?_⟩
      · have hcast : ((a + b : ℤ) : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
        rw [hcast]; push_cast; ring
      · have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        linarith
  obtain ⟨n, y, hy_eq, hy_cases, hy_lt⟩ := hxy
  have hy_pos : 0 < y := by rcases hy_cases with rfl | rfl <;> norm_num
  have hy_le_c : y ≤ (c : ℝ) := by
    have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    rcases hy_cases with rfl | rfl <;> linarith
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
    rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · have ha' : (a : ℝ) < 0 := by exact_mod_cast ha_neg
    have hb' : (b : ℝ) < 0 := by exact_mod_cast hb_neg
    have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    nlinarith
  · have ha' : (a : ℝ) < 0 := by exact_mod_cast ha_neg
    have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
    refine ⟨n, α / 2, (y - (a : ℝ) * (α / 2)) / (b : ℝ), by linarith, by linarith, ?_, ?_, ?_⟩
    · exact div_pos (by nlinarith) hb'
    · rw [div_lt_iff₀ hb']
      nlinarith
    · rw [mul_div_cancel₀ _ hb'.ne']; linarith
  · have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
    have hb' : (b : ℝ) < 0 := by exact_mod_cast hb_neg
    refine ⟨n, (y - (b : ℝ) * (β / 2)) / (a : ℝ), β / 2, ?_, ?_, by linarith, by linarith, ?_⟩
    · exact div_pos (by nlinarith) ha'
    · rw [div_lt_iff₀ ha']
      nlinarith
    · rw [mul_div_cancel₀ _ ha'.ne']; linarith
  · have hc' : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
    have hlt := hy_lt ha_pos hb_pos
    refine ⟨n, (y / (c : ℝ)) * α, (y / (c : ℝ)) * β,
      mul_pos (div_pos hy_pos hc') hα0,
      mul_lt_of_lt_one_left hα0 ((div_lt_one hc').mpr hlt),
      mul_pos (div_pos hy_pos hc') hβ0,
      mul_lt_of_lt_one_left hβ0 ((div_lt_one hc').mpr hlt), ?_⟩
    calc (a : ℝ) * ((y / (c : ℝ)) * α) + (b : ℝ) * ((y / (c : ℝ)) * β)
        = (y / (c : ℝ)) * ((a : ℝ) * α + (b : ℝ) * β) := by ring
      _ = (y / (c : ℝ)) * (c : ℝ) := by rw [habc]
      _ = y := div_mul_cancel₀ y hc'.ne'
      _ = (n : ℝ) + ((a + b : ℤ) : ℝ) / 2 := hy_eq

private lemma not_disjoint_of_int_linear_rel {α β : ℝ} (hα : Irrational α)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) {a b c : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : 0 < c) (habc : (a : ℝ) * α + (b : ℝ) * β = (c : ℝ))
    (hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)
    (hnot : ¬ (0 < a ∧ 0 < b ∧ c = 1 ∧ a ≡ b [ZMOD 2]))
    (hdisj : Disjoint (websterSet α) (websterSet β)) : False := by
  set g : ℕ := Int.gcd a b
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (Or.inl ha)
  have hga : (g : ℤ) ∣ a := Int.gcd_dvd_left a b
  have hgb : (g : ℤ) ∣ b := Int.gcd_dvd_right a b
  set a' : ℤ := a / (g : ℤ)
  set b' : ℤ := b / (g : ℤ)
  have ha_eq : a = (g : ℤ) * a' := (Int.mul_ediv_cancel' hga).symm
  have hb_eq : b = (g : ℤ) * b' := (Int.mul_ediv_cancel' hgb).symm
  have ha'_ne : a' ≠ 0 := fun h0 ↦ ha (by rw [ha_eq, h0, mul_zero])
  have hb'_ne : b' ≠ 0 := fun h0 ↦ hb (by rw [hb_eq, h0, mul_zero])
  have hgcd' : Int.gcd a' b' = 1 := by
    set g' : ℕ := Int.gcd a' b'
    have hg'_pos : 0 < g' := Int.gcd_pos_iff.mpr (Or.inl ha'_ne)
    have h1 : ((g * g' : ℕ) : ℤ) ∣ a := by
      obtain ⟨k, hk⟩ := Int.gcd_dvd_left a' b'
      exact ⟨k, by rw [ha_eq, hk]; push_cast; ring⟩
    have h2 : ((g * g' : ℕ) : ℤ) ∣ b := by
      obtain ⟨k, hk⟩ := Int.gcd_dvd_right a' b'
      exact ⟨k, by rw [hb_eq, hk]; push_cast; ring⟩
    have hdvd : g * g' ∣ g := Int.dvd_gcd h1 h2
    have hle := Nat.le_of_dvd hg_pos hdvd
    nlinarith
  set x₀ : ℤ := Int.gcdA a' b'
  set y₀ : ℤ := Int.gcdB a' b'
  have hbez_ab : a' * x₀ + b' * y₀ = 1 := by
    have h := Int.gcd_eq_gcd_ab a' b'
    rw [hgcd', Nat.cast_one] at h
    exact h.symm
  have hgcd_cg : Int.gcd c (g : ℤ) = 1 := by
    change Nat.gcd c.natAbs ((g : ℤ).natAbs) = 1
    rw [Int.natAbs_natCast, Nat.gcd_comm]
    exact hgcd
  set u₀ : ℤ := Int.gcdA c (g : ℤ)
  set v₀ : ℤ := Int.gcdB c (g : ℤ)
  have hbez_cg : c * u₀ + (g : ℤ) * v₀ = 1 := by
    have h := Int.gcd_eq_gcd_ab c (g : ℤ)
    rw [hgcd_cg, Nat.cast_one] at h
    exact h.symm
  obtain ⟨n, u, v, hu0, huα, hv0, hvβ, huv_eq⟩ :=
    exists_int_shift_point hα0 hβ0 ha hb hc habc hnot
  set m₀_int : ℤ := (n * u₀ - 1) % (g : ℤ) + 1
  have hg_int_pos : (0 : ℤ) < (g : ℤ) := by exact_mod_cast hg_pos
  have hm₀_ge1 : 1 ≤ m₀_int := by
    have h0 := Int.emod_nonneg (n * u₀ - 1) hg_int_pos.ne'
    linarith
  set m₀ : ℕ := m₀_int.toNat
  have hm₀_pos : 0 < m₀ := by omega
  have hm₀_cast : (m₀ : ℤ) = m₀_int := Int.toNat_of_nonneg (by omega)
  set q : ℤ := -c * ((n * u₀ - 1) / (g : ℤ)) - n * v₀
  have hcong : m₀_int * c - (g : ℤ) * q = n := by
    have hediv := Int.mul_ediv_add_emod (n * u₀ - 1) (g : ℤ)
    have h1 : m₀_int = n * u₀ - (g : ℤ) * ((n * u₀ - 1) / (g : ℤ)) := by
      dsimp only [m₀_int]; linarith
    calc m₀_int * c - (g : ℤ) * q
        = (n * u₀ - (g : ℤ) * ((n * u₀ - 1) / (g : ℤ))) * c -
            (g : ℤ) * (-c * ((n * u₀ - 1) / (g : ℤ)) - n * v₀) := by rw [h1]
      _ = n * (c * u₀ + (g : ℤ) * v₀) := by ring
      _ = n * 1 := by rw [hbez_cg]
      _ = n := mul_one n
  set k : ℤ := q * x₀
  set l : ℤ := q * y₀
  have hkl : a * k + b * l = (g : ℤ) * q := by
    calc a * k + b * l
        = (g : ℤ) * a' * (q * x₀) + (g : ℤ) * b' * (q * y₀) := by rw [ha_eq, hb_eq]
      _ = (g : ℤ) * q * (a' * x₀ + b' * y₀) := by ring
      _ = (g : ℤ) * q * 1 := by rw [hbez_ab]
      _ = (g : ℤ) * q := mul_one _
  set τ : ℝ := (y₀ : ℝ) * α - (x₀ : ℝ) * β
  have hg_real_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have habc' : (a' : ℝ) * α + (b' : ℝ) * β = (c : ℝ) / (g : ℝ) := by
    rw [eq_div_iff hg_real_ne]
    have ha_r : (g : ℝ) * (a' : ℝ) = (a : ℝ) := by exact_mod_cast ha_eq.symm
    have hb_r : (g : ℝ) * (b' : ℝ) = (b : ℝ) := by exact_mod_cast hb_eq.symm
    linear_combination α * ha_r + β * hb_r + habc
  have hbez_ab_r : (a' : ℝ) * (x₀ : ℝ) + (b' : ℝ) * (y₀ : ℝ) = 1 := by exact_mod_cast hbez_ab
  have hα_tau : α = (b' : ℝ) * τ + (x₀ : ℝ) * ((c : ℝ) / (g : ℝ)) := by
    dsimp only [τ]
    linear_combination α * hbez_ab_r.symm + (x₀ : ℝ) * habc'
  have hβ_tau : β = -(a' : ℝ) * τ + (y₀ : ℝ) * ((c : ℝ) / (g : ℝ)) := by
    dsimp only [τ]
    linear_combination β * hbez_ab_r.symm + (y₀ : ℝ) * habc'
  have hτ_irr : Irrational τ := by
    intro ⟨r, hr⟩
    apply hα
    refine ⟨(b' : ℚ) * r + (x₀ : ℚ) * ((c : ℚ) / (g : ℚ)), ?_⟩
    push_cast
    rw [hr]
    exact hα_tau.symm
  set θ₀ : ℝ := ((k : ℝ) + u - ((m₀ : ℝ) * α + 1 / 2)) / (b : ℝ)
  have hb_real_ne : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
  have ha_real_ne : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha
  have hθ_a : (b : ℝ) * θ₀ + ((m₀ : ℝ) * α + 1 / 2) = (k : ℝ) + u := by
    dsimp only [θ₀]; rw [mul_div_cancel₀ _ hb_real_ne]; ring
  have hθ_b : -(a : ℝ) * θ₀ + ((m₀ : ℝ) * β + 1 / 2) = (l : ℝ) + v := by
    have h1 : (a : ℝ) * ((m₀ : ℝ) * α + 1 / 2) + (b : ℝ) * ((m₀ : ℝ) * β + 1 / 2) =
        (a : ℝ) * ((k : ℝ) + u) + (b : ℝ) * ((l : ℝ) + v) := by
      have hm₀_z : (m₀ : ℤ) * c = n + (g : ℤ) * q := by rw [hm₀_cast]; linarith [hcong]
      have hm₀_r : (m₀ : ℝ) * (c : ℝ) = (n : ℝ) + (g : ℝ) * (q : ℝ) := by exact_mod_cast hm₀_z
      have hkl_r : (a : ℝ) * (k : ℝ) + (b : ℝ) * (l : ℝ) = (g : ℝ) * (q : ℝ) := by
        exact_mod_cast hkl
      have huv' : (a : ℝ) * u + (b : ℝ) * v = (n : ℝ) + ((a : ℝ) + (b : ℝ)) / 2 := by
        push_cast at huv_eq; exact huv_eq
      linear_combination (m₀ : ℝ) * habc + hm₀_r - huv' - hkl_r
    apply mul_left_cancel₀ hb_real_ne
    linear_combination h1 - (a : ℝ) * hθ_a
  set δ : ℝ := min (1 - Int.fract θ₀)
    (min (min u (α - u) / (2 * |(b : ℝ)|)) (min v (β - v) / (2 * |(a : ℝ)|)))
  have hδ_pos : 0 < δ := by
    have h1 : 0 < 1 - Int.fract θ₀ := sub_pos.mpr (Int.fract_lt_one θ₀)
    have h2 : 0 < min u (α - u) / (2 * |(b : ℝ)|) :=
      div_pos (lt_min hu0 (sub_pos.mpr huα)) (by positivity [abs_pos.mpr hb_real_ne])
    have h3 : 0 < min v (β - v) / (2 * |(a : ℝ)|) :=
      div_pos (lt_min hv0 (sub_pos.mpr hvβ)) (by positivity [abs_pos.mpr ha_real_ne])
    exact lt_min h1 (lt_min h2 h3)
  have hδ_le1 : Int.fract θ₀ + δ ≤ 1 := by
    linarith [min_le_left (1 - Int.fract θ₀)
      (min (min u (α - u) / (2 * |(b : ℝ)|)) (min v (β - v) / (2 * |(a : ℝ)|)))]
  have hδ_b : |(b : ℝ)| * δ < min u (α - u) := by
    have hle : δ ≤ min u (α - u) / (2 * |(b : ℝ)|) :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hpos_b : 0 < |(b : ℝ)| := abs_pos.mpr hb_real_ne
    have hmul : |(b : ℝ)| * δ ≤ min u (α - u) / 2 := by
      calc |(b : ℝ)| * δ ≤ |(b : ℝ)| * (min u (α - u) / (2 * |(b : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hle hpos_b.le
        _ = min u (α - u) / 2 := by field_simp
    linarith [lt_min hu0 (sub_pos.mpr huα)]
  have hδ_a : |(a : ℝ)| * δ < min v (β - v) := by
    have hle : δ ≤ min v (β - v) / (2 * |(a : ℝ)|) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    have hpos_a : 0 < |(a : ℝ)| := abs_pos.mpr ha_real_ne
    have hmul : |(a : ℝ)| * δ ≤ min v (β - v) / 2 := by
      calc |(a : ℝ)| * δ ≤ |(a : ℝ)| * (min v (β - v) / (2 * |(a : ℝ)|)) :=
            mul_le_mul_of_nonneg_left hle hpos_a.le
        _ = min v (β - v) / 2 := by field_simp
    linarith [lt_min hv0 (sub_pos.mpr hvβ)]
  obtain ⟨t, _, ht_gt, ht_lt⟩ :=
    exists_nat_fract_mul_add_mem_Ioo hτ_irr 0 (Int.fract_nonneg θ₀)
      (lt_add_of_pos_right _ hδ_pos) hδ_le1
  rw [add_zero] at ht_gt ht_lt
  set x : ℝ := Int.fract ((t : ℝ) * τ) - Int.fract θ₀
  have hx_pos : 0 < x := sub_pos.mpr ht_gt
  have hx_lt : x < δ := by dsimp only [x]; linarith
  set K : ℤ := ⌊(t : ℝ) * τ⌋ - ⌊θ₀⌋
  have ht_eq : (t : ℝ) * τ = (K : ℝ) + θ₀ + x := by
    dsimp only [K, x]
    push_cast
    linarith [Int.floor_add_fract ((t : ℝ) * τ), Int.floor_add_fract θ₀]
  have hbx : |(b : ℝ) * x| < min u (α - u) := by
    rw [abs_mul, abs_of_pos hx_pos]
    exact lt_trans (mul_lt_mul_of_pos_left hx_lt (abs_pos.mpr hb_real_ne)) hδ_b
  have hax : |(a : ℝ) * x| < min v (β - v) := by
    rw [abs_mul, abs_of_pos hx_pos]
    exact lt_trans (mul_lt_mul_of_pos_left hx_lt (abs_pos.mpr ha_real_ne)) hδ_a
  have hu_lo : 0 < u + (b : ℝ) * x := by
    linarith [neg_abs_le ((b : ℝ) * x), min_le_left u (α - u)]
  have hu_lt : u + (b : ℝ) * x < α := by
    linarith [le_abs_self ((b : ℝ) * x), min_le_right u (α - u)]
  have hv_lo : 0 < v - (a : ℝ) * x := by
    linarith [le_abs_self ((a : ℝ) * x), min_le_left v (β - v)]
  have hv_lt : v - (a : ℝ) * x < β := by
    linarith [neg_abs_le ((a : ℝ) * x), min_le_right v (β - v)]
  set m : ℕ := g * t + m₀
  have hm_pos : 0 < m := by omega
  have hg_cancel : (g : ℝ) * ((c : ℝ) / (g : ℝ)) = (c : ℝ) := mul_div_cancel₀ _ hg_real_ne
  have hshift_a : shiftFract α m = u + (b : ℝ) * x := by
    have ha_r : (g : ℝ) * (b' : ℝ) = (b : ℝ) := by exact_mod_cast hb_eq.symm
    have heq : ((m : ℕ) : ℝ) * α + 1 / 2 =
        ((b * K + (t : ℤ) * x₀ * c + k : ℤ) : ℝ) + (u + (b : ℝ) * x) := by
      dsimp only [m]; push_cast
      linear_combination (t : ℝ) * (g : ℝ) * hα_tau + (t : ℝ) * τ * ha_r +
        (t : ℝ) * (x₀ : ℝ) * hg_cancel + (b : ℝ) * ht_eq + hθ_a
    rw [shiftFract_def, heq, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨hu_lo.le, hu_lt.trans hα1⟩
  have hshift_b : shiftFract β m = v - (a : ℝ) * x := by
    have hb_r : (g : ℝ) * (a' : ℝ) = (a : ℝ) := by exact_mod_cast ha_eq.symm
    have heq : ((m : ℕ) : ℝ) * β + 1 / 2 =
        ((-a * K + (t : ℤ) * y₀ * c + l : ℤ) : ℝ) + (v - (a : ℝ) * x) := by
      dsimp only [m]; push_cast
      linear_combination (t : ℝ) * (g : ℝ) * hβ_tau - (t : ℝ) * τ * hb_r +
        (t : ℝ) * (y₀ : ℝ) * hg_cancel - (a : ℝ) * ht_eq + hθ_b
    rw [shiftFract_def, heq, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨hv_lo.le, hv_lt.trans hβ1⟩
  have hm_a : m ∈ websterSet α :=
    (mem_websterSet_iff_shiftFract hα0 hα1 hm_pos).mpr (hshift_a ▸ hu_lt)
  have hm_b : m ∈ websterSet β :=
    (mem_websterSet_iff_shiftFract hβ0 hβ1 hm_pos).mpr (hshift_b ▸ hv_lt)
  exact Set.disjoint_left.mp hdisj hm_a hm_b

/-- Graham's disjointness criterion for Webster sequences: if $W_\alpha$ and $W_\beta$ are
disjoint for $\alpha, \beta \in (0, 1)$, then either $\alpha / \beta \in \mathbb{Q}$ or there
exist positive integers $r, s$ with $r\alpha + s\beta = 1$ and $r \equiv s \pmod 2$. -/
theorem graham_disjointness {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hdisj : Disjoint (websterSet α) (websterSet β)) :
    (∃ q : ℚ, α = (q : ℝ) * β) ∨
      (∃ r s : ℕ, 0 < r ∧ 0 < s ∧ (r : ℝ) * α + (s : ℝ) * β = 1 ∧
        (r : ℤ) ≡ (s : ℤ) [ZMOD 2]) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hnoq, hno_rs⟩ := hnot
  by_cases hα_irr : Irrational α
  · by_cases hβ_irr : Irrational β
    · by_cases hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])
      · obtain ⟨m, hm_pos, _, hm_a, _, hm_b⟩ :=
          exists_shiftFract_pair_mem_Ioo hli le_rfl hα0 hα1.le le_rfl hβ0 hβ1.le
        exact Set.disjoint_left.mp hdisj
          ((mem_websterSet_iff_shiftFract hα0 hα1 hm_pos).mpr hm_a)
          ((mem_websterSet_iff_shiftFract hβ0 hβ1 hm_pos).mpr hm_b)
      · obtain ⟨a, b, c, ha, hb, hc, habc, hgcd⟩ :=
          exists_int_linear_rel_of_not_linearIndependent hα_irr hβ_irr
            (fun ⟨q, hq⟩ ↦ hnoq q hq) hli
        have hnot_rs : ¬ (0 < a ∧ 0 < b ∧ c = 1 ∧ a ≡ b [ZMOD 2]) := by
          rintro ⟨ha_pos, hb_pos, hc1, hmod⟩
          refine hno_rs a.toNat b.toNat (by omega) (by omega) ?_ ?_
          · have ha_cast : (a.toNat : ℝ) = (a : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg ha_pos.le
            have hb_cast : (b.toNat : ℝ) = (b : ℝ) := by
              exact_mod_cast Int.toNat_of_nonneg hb_pos.le
            rw [ha_cast, hb_cast, habc, hc1, Int.cast_one]
          · have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_pos.le
            have hb_cast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb_pos.le
            simpa [ha_cast, hb_cast] using hmod
        exact not_disjoint_of_int_linear_rel hα_irr hα0 hα1 hβ0 hβ1 ha hb hc habc hgcd
          hnot_rs hdisj
    · exact not_disjoint_of_not_irrational_left hβ0 hβ1 hα0 hα1 hβ_irr hα_irr hdisj.symm
  · by_cases hβ_irr : Irrational β
    · exact not_disjoint_of_not_irrational_left hα0 hα1 hβ0 hβ1 hα_irr hβ_irr hdisj
    · rw [Irrational] at hα_irr hβ_irr; push Not at hα_irr hβ_irr
      obtain ⟨r₁, hr₁⟩ := hα_irr
      obtain ⟨r₂, hr₂⟩ := hβ_irr
      have hr₂_ne : r₂ ≠ 0 := fun h0 ↦ by rw [h0, Rat.cast_zero] at hr₂; linarith
      refine hnoq (r₁ / r₂) ?_
      rw [← hr₁, ← hr₂]
      push_cast
      rw [div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr hr₂_ne)]

/-! ### Impossibility of two exact Webster sequences in a partition -/

/-- No partition of $\mathbb{N}_{>0}$ can contain two exact Webster sequences $W_\alpha$ and
$W_\beta$ when $1, \alpha, \beta$ are $\mathbb{Q}$-linearly independent. -/
theorem no_partition_two_exact_webster {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]))
    {ι : Type*} {S : ι → Set ℕ} (hpart : IsNatPartition ι S) {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (h1 : S i₁ = websterSet α) (h2 : S i₂ = websterSet β) : False := by
  have hdisj : Disjoint (websterSet α) (websterSet β) := by
    rw [← h1, ← h2]
    exact hpart.pairwiseDisjoint hne
  rcases graham_disjointness hα0 hα1 hβ0 hβ1 hdisj with
    ⟨q, hq⟩ | ⟨r, s, _, _, hrs, _⟩
  · have hsum : ∑ i : Fin 3, ![0, 1, -q] i • (Fin.cons (1 : ℝ) ![α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      change (0 : ℚ) • (1 : ℝ) + (1 : ℚ) • α + (-q : ℚ) • β = 0
      simp only [Rat.smul_def, mul_one]; push_cast; linarith
    have hzero := Fintype.linearIndependent_iff.mp hli ![0, 1, -q] hsum 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hzero
    norm_num at hzero
  · have hsum :
        ∑ i : Fin 3, ![-1, (r : ℚ), (s : ℚ)] i •
          (Fin.cons (1 : ℝ) ![α, β] : Fin 3 → ℝ) i = 0 := by
      rw [Fin.sum_univ_three]
      change (-1 : ℚ) • (1 : ℝ) + (r : ℚ) • α + (s : ℚ) • β = 0
      simp only [Rat.smul_def, mul_one]; push_cast; linarith
    have hzero := Fintype.linearIndependent_iff.mp hli ![-1, (r : ℚ), (s : ℚ)] hsum 0
    simp only [Matrix.cons_val_zero] at hzero
    norm_num at hzero

/-- Specialization of `no_partition_two_exact_webster` to partitions into $k \ge 3$ sequences
indexed by `Fin k`. -/
theorem no_fin_partition_two_exact_webster {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]))
    {k : ℕ} (hk : 3 ≤ k) {S : Fin k → Set ℕ} (hpart : IsNatPartition (Fin k) S)
    (h0 : S ⟨0, by omega⟩ = websterSet α) (h1 : S ⟨1, by omega⟩ = websterSet β) : False :=
  no_partition_two_exact_webster hα0 hα1 hβ0 hβ1 hli hpart
    (by simp [Fin.ext_iff]) h0 h1

/-- Specialization of `no_partition_two_exact_webster` to three-part partitions
`IsNatPartition₃`. -/
theorem no_partition₃_two_exact_webster {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]))
    {C : Set ℕ} (hpart : IsNatPartition₃ (websterSet α) (websterSet β) C) : False :=
  no_partition_two_exact_webster hα0 hα1 hβ0 hβ1 hli
    ((isNatPartition₃_iff_fin3 (websterSet α) (websterSet β) C).mp hpart)
    (by decide : (0 : Fin 3) ≠ 1) rfl rfl

/-! ### Impossibility of one-sided error bounds -/

private lemma shiftFract_gamma_eq_of_sum_lt_half {α β γ : ℝ} (hsum : α + β + γ = 1)
    {m : ℕ} (hpos_u : 0 < shiftFract α m) (hpos_v : 0 < shiftFract β m)
    (hlt : shiftFract α m + shiftFract β m < 1 / 2) :
    shiftFract γ m = 1 / 2 - (shiftFract α m + shiftFract β m) := by
  have hfl_a := Int.floor_add_fract ((m : ℝ) * α + 1 / 2)
  have hfl_b := Int.floor_add_fract ((m : ℝ) * β + 1 / 2)
  rw [← shiftFract_def α m] at hfl_a
  rw [← shiftFract_def β m] at hfl_b
  set K : ℤ := (m : ℤ) - ⌊(m : ℝ) * α + 1 / 2⌋ - ⌊(m : ℝ) * β + 1 / 2⌋ + 1
  have hmγ : (m : ℝ) * γ + 1 / 2 =
      (K : ℝ) + (1 / 2 - (shiftFract α m + shiftFract β m)) := by
    have hγ_eq : γ = 1 - α - β := by linarith
    rw [hγ_eq]
    dsimp only [K]; push_cast; linarith
  rw [shiftFract_def, hmγ, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private lemma shiftFract_gamma_eq_of_half_lt_sum_lt_three_halves {α β γ : ℝ}
    (hsum : α + β + γ = 1) {m : ℕ}
    (hlo : 1 / 2 < shiftFract α m + shiftFract β m)
    (hhi : shiftFract α m + shiftFract β m < 3 / 2) :
    shiftFract γ m = 3 / 2 - (shiftFract α m + shiftFract β m) := by
  have hfl_a := Int.floor_add_fract ((m : ℝ) * α + 1 / 2)
  have hfl_b := Int.floor_add_fract ((m : ℝ) * β + 1 / 2)
  rw [← shiftFract_def α m] at hfl_a
  rw [← shiftFract_def β m] at hfl_b
  set K : ℤ := (m : ℤ) - ⌊(m : ℝ) * α + 1 / 2⌋ - ⌊(m : ℝ) * β + 1 / 2⌋
  have hmγ : (m : ℝ) * γ + 1 / 2 =
      (K : ℝ) + (3 / 2 - (shiftFract α m + shiftFract β m)) := by
    have hγ_eq : γ = 1 - α - β := by linarith
    rw [hγ_eq]
    dsimp only [K]; push_cast; linarith
  rw [shiftFract_def, hmγ, Int.fract_intCast_add]
  exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩

private lemma shiftFract_alpha_add_two_lt_of_bounds {α : ℝ} (hα_lt : α < 1 / 2)
    {m : ℕ} (hlo : 1 - 2 * α < shiftFract α m) (hhi : shiftFract α m < α) :
    shiftFract α (m + 2) < α := by
  have hfl := Int.floor_add_fract ((m : ℝ) * α + 1 / 2)
  rw [← shiftFract_def α m] at hfl
  have heq : ((m + 2 : ℕ) : ℝ) * α + 1 / 2 =
      ((⌊(m : ℝ) * α + 1 / 2⌋ + 1 : ℤ) : ℝ) + (shiftFract α m + 2 * α - 1) := by
    push_cast; linarith
  have hfr : shiftFract α (m + 2) = shiftFract α m + 2 * α - 1 := by
    rw [shiftFract_def, heq, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [hfr]; linarith

private lemma shiftFract_alpha_sub_two_lt_of_bounds {α : ℝ} (hα_lt : α < 1 / 2)
    {m : ℕ} (hm2 : 2 ≤ m) (hlo : 0 < shiftFract α m) (hhi : shiftFract α m < 3 * α - 1) :
    shiftFract α (m - 2) < α := by
  have hfl := Int.floor_add_fract ((m : ℝ) * α + 1 / 2)
  rw [← shiftFract_def α m] at hfl
  have heq : ((m - 2 : ℕ) : ℝ) * α + 1 / 2 =
      ((⌊(m : ℝ) * α + 1 / 2⌋ - 1 : ℤ) : ℝ) + (1 + shiftFract α m - 2 * α) := by
    rw [Nat.cast_sub hm2]; push_cast; linarith
  have hfr : shiftFract α (m - 2) = 1 + shiftFract α m - 2 * α := by
    rw [shiftFract_def, heq, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [hfr]; linarith

private lemma shiftFract_alpha_pred_lt_of_lt {α : ℝ} (hα1 : α < 1)
    {m : ℕ} (hm1 : 1 ≤ m) (hlo : 0 < shiftFract α m) (hhi : shiftFract α m < 2 * α - 1) :
    shiftFract α (m - 1) < α := by
  have hfl := Int.floor_add_fract ((m : ℝ) * α + 1 / 2)
  rw [← shiftFract_def α m] at hfl
  have heq : ((m - 1 : ℕ) : ℝ) * α + 1 / 2 =
      ((⌊(m : ℝ) * α + 1 / 2⌋ - 1 : ℤ) : ℝ) + (1 + shiftFract α m - α) := by
    rw [Nat.cast_sub hm1]; push_cast; linarith
  have hfr : shiftFract α (m - 1) = 1 + shiftFract α m - α := by
    rw [shiftFract_def, heq, Int.fract_intCast_add]
    exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
  rw [hfr]; linarith

/-- One-sided error-bound impossibility in the complementary regime $1/2 < \alpha < 1$,
$0 < \beta < 1/2$, without assuming $\alpha < \gamma$. -/
theorem optimality_one_sided_impossible_of_half_lt_alpha {α β : ℝ}
    (hα_irr : Irrational α) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ_half : β < 1 / 2)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β])) (hα_half : 1 / 2 < α)
    {bt : ℕ → ℕ} (hdisj : Disjoint (websterSet α) (bt '' Set.Ioi 0)) :
    ¬ ((∀ n : ℕ, 1 ≤ n →
          (bt n : ℤ) - (websterSeq β n : ℤ) = 0 ∨ (bt n : ℤ) - (websterSeq β n : ℤ) = 1) ∨
       (∀ n : ℕ, 1 ≤ n →
          (bt n : ℤ) - (websterSeq β n : ℤ) = -1 ∨ (bt n : ℤ) - (websterSeq β n : ℤ) = 0)) := by
  have hβ1 : β < 1 := hβ_half.trans (by norm_num)
  rintro (hP1 | hM1)
  · obtain ⟨m, hm_pos, hum_lo, hum_hi, _, hvm_hi⟩ :=
      exists_shiftFract_pair_mem_Ioo hli (by linarith : 0 ≤ 1 - α)
        (by linarith : 1 - α < α) hα1.le le_rfl hβ0 hβ1.le
    have hm_a : m ∈ websterSet α :=
      (mem_websterSet_iff_shiftFract hα0 hα1 hm_pos).mpr hum_hi
    have hm1_a : m + 1 ∈ websterSet α :=
      (mem_websterSet_iff_shiftFract hα0 hα1 (by omega)).mpr
        ((shiftFract_succ_lt_iff hα_irr hα0 hα1 m).mpr hum_lo)
    have hm_b : m ∈ websterSet β :=
      (mem_websterSet_iff_shiftFract hβ0 hβ1 hm_pos).mpr hvm_hi
    obtain ⟨n, hn, hbn⟩ := (mem_websterSet_iff).mp hm_b
    have hbt_mem : bt n ∈ bt '' Set.Ioi 0 := ⟨n, hn, rfl⟩
    rcases hP1 n hn with h0 | h1
    · have hbt_eq : bt n = m := by omega
      exact Set.disjoint_left.mp hdisj hm_a (hbt_eq ▸ hbt_mem)
    · have hbt_eq : bt n = m + 1 := by omega
      exact Set.disjoint_left.mp hdisj hm1_a (hbt_eq ▸ hbt_mem)
  · obtain ⟨m, hm2, _, hum_lo, hum_hi, _, hvm_hi⟩ :=
      exists_ge_shiftFract_pair_mem_Ioo hli le_rfl (by linarith : 0 < 2 * α - 1)
        (by linarith : 2 * α - 1 ≤ 1) le_rfl hβ0 hβ1.le 2
    have hm_a : m ∈ websterSet α :=
      (mem_websterSet_iff_shiftFract hα0 hα1 (by omega)).mpr (by linarith)
    have hm1_a : m - 1 ∈ websterSet α :=
      (mem_websterSet_iff_shiftFract hα0 hα1 (by omega)).mpr
        (shiftFract_alpha_pred_lt_of_lt hα1 (by omega) hum_lo hum_hi)
    have hm_b : m ∈ websterSet β :=
      (mem_websterSet_iff_shiftFract hβ0 hβ1 (by omega)).mpr hvm_hi
    obtain ⟨n, hn, hbn⟩ := (mem_websterSet_iff).mp hm_b
    have hbt_mem : bt n ∈ bt '' Set.Ioi 0 := ⟨n, hn, rfl⟩
    rcases hM1 n hn with h0 | h1
    · have hbt_eq : bt n = m - 1 := by omega
      exact Set.disjoint_left.mp hdisj hm1_a (hbt_eq ▸ hbt_mem)
    · have hbt_eq : bt n = m := by omega
      exact Set.disjoint_left.mp hdisj hm_a (hbt_eq ▸ hbt_mem)

/-- Optimality of the two-sided error bounds: under `AbcCondition α β γ`, $\mathbb{Q}$-linear
independence of $1, \alpha, \beta$, $\alpha > 1/3$, and $\gamma < 1/2$, no three-part partition
$(W_\alpha, \widetilde{W_\beta}, \widetilde{W_\gamma})$ with $|\widetilde{c}(n) - c(n)| \le 1$
can satisfy either $\widetilde{b}(n) - b(n) \in \{0, 1\}$ for all $n \ge 1$ or
$\widetilde{b}(n) - b(n) \in \{-1, 0\}$ for all $n \ge 1$. -/
theorem optimality_one_sided_impossible {α β γ : ℝ} (h : AbcCondition α β γ)
    (hli : LinearIndependent ℚ (Fin.cons (1 : ℝ) ![α, β]))
    (hα_gt : 1 / 3 < α) (hγ_lt : γ < 1 / 2) {bt ct : ℕ → ℕ}
    (hpart : IsNatPartition₃ (websterSet α) (bt '' Set.Ioi 0) (ct '' Set.Ioi 0))
    (hct_bound : ∀ n : ℕ, 1 ≤ n → |(ct n : ℤ) - (websterSeq γ n : ℤ)| ≤ 1) :
    ¬ ((∀ n : ℕ, 1 ≤ n →
          (bt n : ℤ) - (websterSeq β n : ℤ) = 0 ∨ (bt n : ℤ) - (websterSeq β n : ℤ) = 1) ∨
       (∀ n : ℕ, 1 ≤ n →
          (bt n : ℤ) - (websterSeq β n : ℤ) = -1 ∨ (bt n : ℤ) - (websterSeq β n : ℤ) = 0)) := by
  have hα0 := h.alpha_pos
  have hα1 := h.alpha_lt_one
  have hα_half := h.alpha_lt_half
  have hβ0 := h.beta_pos
  have hβ1 := h.beta_lt_one
  have hγ_irr := h.irrational_gamma
  have hγ0 := h.gamma_pos
  have hγ1 := h.gamma_lt_one
  have hγ_quarter := h.quarter_lt_gamma
  have hsum := h.sum_eq_one
  have hdisj_ab := hpart.disjoint_left_middle
  have hdisj_ac := hpart.disjoint_left_right
  have hdisj_bc := hpart.disjoint_middle_right
  rintro (hP1 | hM1)
  · set d : ℝ := min (β - (1 / 2 - α)) γ
    have hd_pos : 0 < d := lt_min (by linarith) hγ0
    set δ : ℝ := min ((3 * α - 1) / 2) (d / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_u : δ ≤ (3 * α - 1) / 2 := min_le_left _ _
    have hδ_d : δ ≤ d / 4 := min_le_right _ _
    have hα_sub_nonneg : 0 ≤ α - δ := by linarith
    have hv_lo_nonneg : 0 ≤ 1 / 2 - α + δ := by linarith
    have hv_hi_le : 1 / 2 - α + 2 * δ ≤ 1 := by
      have : d ≤ β - (1 / 2 - α) := min_le_left _ _
      linarith
    obtain ⟨m, hm_pos, hum_lo, hum_hi, hvm_lo, hvm_hi⟩ :=
      exists_shiftFract_pair_mem_Ioo hli hα_sub_nonneg (by linarith : α - δ < α) hα1.le
        hv_lo_nonneg (by linarith : 1 / 2 - α + δ < 1 / 2 - α + 2 * δ) hv_hi_le
    have hum_12a : 1 - 2 * α < shiftFract α m := by linarith
    have hvm_lt : shiftFract β m < β := by
      have : d ≤ β - (1 / 2 - α) := min_le_left _ _
      linarith
    have hsum_lo : 1 / 2 < shiftFract α m + shiftFract β m := by linarith
    have hsum_hi : shiftFract α m + shiftFract β m < γ + 1 / 2 := by
      have : d ≤ γ := min_le_right _ _
      linarith
    have hwm_eq : shiftFract γ m = 3 / 2 - (shiftFract α m + shiftFract β m) :=
      shiftFract_gamma_eq_of_half_lt_sum_lt_three_halves hsum hsum_lo (by linarith)
    have hwm_gt : 1 - γ < shiftFract γ m := by linarith
    have hm_a : m ∈ websterSet α :=
      (mem_websterSet_iff_shiftFract hα0 hα1 hm_pos).mpr hum_hi
    have hm2_a : m + 2 ∈ websterSet α :=
      (mem_websterSet_iff_shiftFract hα0 hα1 (by omega)).mpr
        (shiftFract_alpha_add_two_lt_of_bounds hα_half hum_12a hum_hi)
    have hm_b : m ∈ websterSet β :=
      (mem_websterSet_iff_shiftFract hβ0 hβ1 hm_pos).mpr hvm_lt
    have hm1_c : m + 1 ∈ websterSet γ :=
      (mem_websterSet_iff_shiftFract hγ0 hγ1 (by omega)).mpr
        ((shiftFract_succ_lt_iff hγ_irr hγ0 hγ1 m).mpr hwm_gt)
    obtain ⟨n, hn, hbn⟩ := (mem_websterSet_iff).mp hm_b
    obtain ⟨k, hk, hck⟩ := (mem_websterSet_iff).mp hm1_c
    have hbt_mem : bt n ∈ bt '' Set.Ioi 0 := ⟨n, hn, rfl⟩
    have hct_mem : ct k ∈ ct '' Set.Ioi 0 := ⟨k, hk, rfl⟩
    have hbt_eq : bt n = m + 1 := by
      rcases hP1 n hn with h0 | h1
      · have hbm : bt n = m := by omega
        exact absurd (hbm ▸ hbt_mem) (Set.disjoint_left.mp hdisj_ab hm_a)
      · omega
    have hct_bnd := abs_le.mp (hct_bound k hk)
    have hct_cases : ct k = m ∨ ct k = m + 1 ∨ ct k = m + 2 := by omega
    rcases hct_cases with h0 | h1 | h2
    · exact Set.disjoint_left.mp hdisj_ac hm_a (h0 ▸ hct_mem)
    · exact Set.disjoint_left.mp hdisj_bc (hbt_eq ▸ hbt_mem) (h1 ▸ hct_mem)
    · exact Set.disjoint_left.mp hdisj_ac hm2_a (h2 ▸ hct_mem)
  · set u_hi : ℝ := min (3 * α - 1) ((1 / 2 - γ) / 2)
    set v_hi : ℝ := min β ((1 / 2 - γ) / 2)
    have hu_hi_pos : 0 < u_hi := lt_min (by linarith) (by linarith)
    have hv_hi_pos : 0 < v_hi := lt_min hβ0 (by linarith)
    have hu_hi_le : u_hi ≤ 1 := le_trans (min_le_left _ _) (by linarith)
    have hv_hi_le : v_hi ≤ 1 := le_trans (min_le_left _ _) hβ1.le
    obtain ⟨m, hm3, _, hum_pos, hum_lt, hvm_pos, hvm_lt⟩ :=
      exists_ge_shiftFract_pair_mem_Ioo hli le_rfl hu_hi_pos hu_hi_le le_rfl hv_hi_pos hv_hi_le 3
    have hum_3a : shiftFract α m < 3 * α - 1 := lt_of_lt_of_le hum_lt (min_le_left _ _)
    have hum_g : shiftFract α m < (1 / 2 - γ) / 2 := lt_of_lt_of_le hum_lt (min_le_right _ _)
    have hvm_b : shiftFract β m < β := lt_of_lt_of_le hvm_lt (min_le_left _ _)
    have hvm_g : shiftFract β m < (1 / 2 - γ) / 2 := lt_of_lt_of_le hvm_lt (min_le_right _ _)
    have hsum_lt : shiftFract α m + shiftFract β m < 1 / 2 - γ := by linarith
    have hwm_eq : shiftFract γ m = 1 / 2 - (shiftFract α m + shiftFract β m) :=
      shiftFract_gamma_eq_of_sum_lt_half hsum hum_pos hvm_pos (by linarith)
    have hwm_gt : γ < shiftFract γ m := by linarith
    have hm1_w : shiftFract γ (m - 1) < γ := by
      rw [shiftFract_pred_of_gt hγ_irr hγ0 hγ1 (by omega : 1 ≤ m) hwm_gt, hwm_eq]
      linarith
    have hm_a : m ∈ websterSet α :=
      (mem_websterSet_iff_shiftFract hα0 hα1 (by omega)).mpr (by linarith)
    have hm2_a : m - 2 ∈ websterSet α :=
      (mem_websterSet_iff_shiftFract hα0 hα1 (by omega)).mpr
        (shiftFract_alpha_sub_two_lt_of_bounds hα_half (by omega) hum_pos hum_3a)
    have hm_b : m ∈ websterSet β :=
      (mem_websterSet_iff_shiftFract hβ0 hβ1 (by omega)).mpr hvm_b
    have hm1_c : m - 1 ∈ websterSet γ :=
      (mem_websterSet_iff_shiftFract hγ0 hγ1 (by omega)).mpr hm1_w
    obtain ⟨n, hn, hbn⟩ := (mem_websterSet_iff).mp hm_b
    obtain ⟨k, hk, hck⟩ := (mem_websterSet_iff).mp hm1_c
    have hbt_mem : bt n ∈ bt '' Set.Ioi 0 := ⟨n, hn, rfl⟩
    have hct_mem : ct k ∈ ct '' Set.Ioi 0 := ⟨k, hk, rfl⟩
    have hbt_eq : bt n = m - 1 := by
      rcases hM1 n hn with h0 | h1
      · omega
      · have hbm : bt n = m := by omega
        exact absurd (hbm ▸ hbt_mem) (Set.disjoint_left.mp hdisj_ab hm_a)
    have hct_bnd := abs_le.mp (hct_bound k hk)
    have hct_cases : ct k = m - 2 ∨ ct k = m - 1 ∨ ct k = m := by omega
    rcases hct_cases with h0 | h1 | h2
    · exact Set.disjoint_left.mp hdisj_ac hm2_a (h0 ▸ hct_mem)
    · exact Set.disjoint_left.mp hdisj_bc (hbt_eq ▸ hbt_mem) (h1 ▸ hct_mem)
    · exact Set.disjoint_left.mp hdisj_ac hm_a (h2 ▸ hct_mem)

end Papers.arxiv_2006_16237
