module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, "Separating Bohr denseness
from measurable recurrence", arXiv:2002.06994 (published in Discrete Analysis, 2021:9, 20pp,
DOI: 10.19086/da.26859), https://arxiv.org/abs/2002.06994. Original paper copyright (c) 2020-2021
John T. Griesmer, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2002_06994.Disjointness
public import Papers.arxiv_2002_06994.RecurrenceSystems
public import Papers.arxiv_2002_06994.TorusCopying

/-!
# Main Theorems: Separating Bohr Denseness from Measurable Recurrence

This module completes the formalization of John T. Griesmer, *Separating Bohr denseness from
measurable recurrence* (`arXiv:2002.06994`), assembling the Rohlin-tower torus constructions,
Bohr-Hamming ball denseness, and ergodic-theoretic compactness arguments into the paper's main
theorems:

1. **Torus rotation Rohlin towers** (`exists_rohlinTower_torusRotation`, Proposition 4.4): for
   every $k \in \mathbb{N}$, prime $p$, and $\varepsilon > 0$, there exists a minimal torus
   rotation $(\mathbb{T}^d, \mu, R)$ by $\bm{\alpha} \in \mathbb{T}^d$, a proper Bohr-Hamming ball
   $BH = BH(\bm{\alpha}; k, \eta)$, and nested Rohlin towers $\mathcal{T}_0, \mathcal{T}'$ of
   height $p$ with bases $E \subseteq E'$ such that $\mu(E) > (1 - \varepsilon) / p$ and
   $R^n E \subseteq E'$ for all $n \in BH$.
2. **Bohr-Hamming extension of finite $\delta$-nonrecurrent sets**
   (`exists_properBohrHammingBall_isDeltaNonrecurrent_add`, Lemma 4.3): for every $\delta > 0$,
   $k \in \mathbb{N}$, and finite $\delta$-nonrecurrent set $S \subseteq \mathbb{Z}$, there is a
   proper Bohr-Hamming ball $BH$ of radius $(k, \eta)$ such that $S + BH$ is $\delta$-nonrecurrent.
3. **Bohr-dense $\delta$-nonrecurrent subsets** (`exists_subset_isBohrDense_isDeltaNonrecurrent`,
   Theorem 1.3): for every Bohr-dense set $S \subseteq \mathbb{Z}$ and every $\delta < 1 / 2$,
   there exists a Bohr-dense $\delta$-nonrecurrent subset $S' \subseteq S$.
4. **Negative answer to Ruzsa's Bohr neighborhood problem**
   (`exists_isBohrDense_upperBanachDensityInt_gt_disjoint_sub` and
   `exists_upperBanachDensityInt_gt_not_contains_bohrNhd`, Theorem 1.2 / Problem 1.1): for every
   $\varepsilon > 0$, there exist a Bohr-dense set $S \subseteq \mathbb{Z}$ and a set
   $A \subseteq \mathbb{Z}$ with $d^*(A) > 1 / 2 - \varepsilon$ and $(A - A) \cap S = \varnothing$;
   in particular, $A - A$ contains no Bohr neighborhood of any integer.
5. **Strong nonrecurrence of all punctured shifts**
   (`exists_subset_isBohrDense_forall_sub_diff_zero_not_isMeasurableRecurrenceSet`, Corollary 1.4):
   every Bohr-dense set $S \subseteq \mathbb{Z}$ contains a Bohr-dense subset $S' \subseteq S$ such
   that $(S' - m) \setminus \{0\}$ is not a set of measurable recurrence for any $m \in \mathbb{Z}$.

## Main declarations

- `torusRotationEquiv`, `torusRotationEquiv_def`, `torusRotationEquiv_apply`,
  `torusRotationEquiv_symm_apply`, `measurePreserving_torusRotationEquiv`,
  `torusRotationEquiv_zpow_apply`, `torusRotationEquiv_zpow_image_eq_add`: torus rotation
  $R(\mathbf{x}) = \mathbf{x} + \bm{\alpha}$ on `UnitAddTorus (Fin d)` as a Haar
  measure-preserving measurable equivalence.
- `exists_rohlinTower_torusRotation`: Proposition 4.4 (`\label{prop:RohlinTd}`).
- `exists_properBohrHammingBall_isDeltaNonrecurrent_add`: Lemma 4.3 (`\label{lem:2Pieces}`).
- `exists_subset_isBohrDense_isDeltaNonrecurrent`: Theorem 1.3 (`\label{thm:Strong}`).
- `exists_isBohrDense_upperBanachDensityInt_gt_disjoint_sub`,
  `exists_upperBanachDensityInt_gt_not_contains_bohrNhd`: Theorem 1.2 (`\label{thm:Main}`).
- `exists_subset_isBohrDense_forall_sub_diff_zero_not_isMeasurableRecurrenceSet`: Corollary 1.4
  (`\label{cor:Strong}`).

## Source correspondence

In `griesmer2021.tex` (`arXiv:2002.06994v3`, published in
*Discrete Analysis*, 2021:9, 20pp):

- §2.2 (lines 197–202): `torusRotationEquiv`, `measurePreserving_torusRotationEquiv`,
  `torusRotationEquiv_zpow_apply`, `torusRotationEquiv_zpow_image_eq_add`.
- Proposition 4.4 (`\label{prop:RohlinTd}`, lines 370–376) & §7 (lines 646–694):
  `exists_rohlinTower_torusRotation`.
- Lemma 4.3 (`\label{lem:2Pieces}`, lines 362–364 & 392–400):
  `exists_properBohrHammingBall_isDeltaNonrecurrent_add`.
- Theorem 1.3 (`\label{thm:Strong}`, lines 147–148 & 408–418):
  `exists_subset_isBohrDense_isDeltaNonrecurrent`.
- Theorem 1.2 (`\label{thm:Main}`, lines 137–140) & Problem 1.1 (`\label{q:Main}`, lines 129–131):
  `exists_isBohrDense_upperBanachDensityInt_gt_disjoint_sub`,
  `exists_upperBanachDensityInt_gt_not_contains_bohrNhd`.
- Corollary 1.4 (`\label{cor:Strong}`, lines 152–154 & 433–440):
  `exists_subset_isBohrDense_forall_sub_diff_zero_not_isMeasurableRecurrenceSet`.
-/

@[expose] public section

open Dynamics Filter Function MeasureTheory Set Topology
open scoped Pointwise

namespace Papers.arxiv_2002_06994

/-! ### 1. Torus Rotation and Rohlin Towers on $\mathbb{T}^d$ (Proposition 4.4) -/

section TorusRohlin

/-- The torus rotation $R(\mathbf{x}) = \mathbf{x} + \bm{\alpha}$ on $\mathbb{T}^d$
(`UnitAddTorus (Fin d)`), packaged as a measurable equivalence. -/
noncomputable def torusRotationEquiv {d : ℕ} (α : UnitAddTorus (Fin d)) :
    UnitAddTorus (Fin d) ≃ᵐ UnitAddTorus (Fin d) where
  toEquiv := Equiv.addRight α
  measurable_toFun := measurable_add_const α
  measurable_invFun := measurable_add_const (-α)

/-- Definitional formula for `torusRotationEquiv`. -/
theorem torusRotationEquiv_def {d : ℕ} (α : UnitAddTorus (Fin d)) :
    (torusRotationEquiv α : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)) = (· + α) :=
  rfl

/-- Forward evaluation of `torusRotationEquiv`. -/
@[simp, grind =]
theorem torusRotationEquiv_apply {d : ℕ} (α x : UnitAddTorus (Fin d)) :
    torusRotationEquiv α x = x + α :=
  rfl

/-- Inverse evaluation of `torusRotationEquiv`. -/
@[simp, grind =]
theorem torusRotationEquiv_symm_apply {d : ℕ} (α x : UnitAddTorus (Fin d)) :
    (torusRotationEquiv α).symm x = x - α :=
  (sub_eq_add_neg x α).symm

/-- Translation by $\bm{\alpha}$ preserves Haar measure `volume` on `UnitAddTorus (Fin d)`. -/
theorem measurePreserving_torusRotationEquiv {d : ℕ} (α : UnitAddTorus (Fin d)) :
    MeasurePreserving (torusRotationEquiv α) volume volume :=
  measurePreserving_add_right volume α

/-- The $n$-th integer iterate of `torusRotationEquiv α` is translation by $n \cdot \bm{\alpha}$. -/
@[simp, grind =]
theorem torusRotationEquiv_zpow_apply {d : ℕ} (α : UnitAddTorus (Fin d)) (n : ℤ)
    (x : UnitAddTorus (Fin d)) :
    zpow (torusRotationEquiv α) n x = x + n • α := by
  induction n with
  | zero => simp
  | succ k ih =>
      rw [add_comm, zpow_add_apply, zpow_one, ih,
        torusRotationEquiv_apply, add_comm (1 : ℤ) (k : ℤ), add_zsmul, one_zsmul, add_assoc]
  | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add_apply, zpow_neg_one,
        ih, torusRotationEquiv_symm_apply, sub_eq_add_neg, add_comm (-1 : ℤ) (-(k : ℤ)),
        add_zsmul, neg_one_zsmul, add_assoc]

/-- Direct image of a set $E \subseteq \mathbb{T}^d$ under the $n$-th iterate of
`torusRotationEquiv α` is the translate $E + \{n \cdot \bm{\alpha}\}$. -/
theorem torusRotationEquiv_zpow_image_eq_add {d : ℕ} (α : UnitAddTorus (Fin d)) (n : ℤ)
    (E : Set (UnitAddTorus (Fin d))) :
    (zpow (torusRotationEquiv α) n) '' E = E + {n • α} := by
  ext y
  simp only [Set.mem_image, torusRotationEquiv_zpow_apply, Set.mem_add, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, n • α, rfl, rfl⟩
  · rintro ⟨x, hx, _, rfl, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- **Proposition 4.4 (`\label{prop:RohlinTd}`)**: For every $k \in \mathbb{N}$, $\varepsilon > 0$,
and prime $p$, there exist $d \in \mathbb{N}$, a minimal torus rotation
$(\mathbb{T}^d, \mu, R)$ by $\bm{\alpha} \in \mathbb{T}^d$, $\eta > 0$, a proper Bohr-Hamming
ball $BH = BH(\bm{\alpha}; k, \eta)$ of rank $d$ and radius $(k, \eta)$, and nested Rohlin
towers of height $p$ with bases $E \subseteq E'$ such that $\mu(E) > (1 - \varepsilon) / p$ and
$R^n E \subseteq E'$ for all $n \in BH$. -/
theorem exists_rohlinTower_torusRotation (k : ℕ) {p : ℕ} (hp : Nat.Prime p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (d : ℕ) (α : UnitAddTorus (Fin d)) (η : ℝ)
      (E E' : Set (UnitAddTorus (Fin d))),
      k < d ∧ 0 < η ∧ IsIndependentElem α ∧
      IsProperBohrHammingBall d k η (bohrHammingBall α k η) ∧
      IsRohlinTower (torusRotationEquiv α) p E ∧
      IsRohlinTower (torusRotationEquiv α) p E' ∧
      (1 - ε) / (p : ℝ) < (volume : Measure (UnitAddTorus (Fin d))).real E ∧
      E ⊆ E' ∧
      ∀ n ∈ bohrHammingBall α k η, (zpow (torusRotationEquiv α) n) '' E ⊆ E' := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, η, E, E', α, hkd, hη, hE_meas, hE'_meas, hα_ind, hdisj_nat, hE_gt, _, hBH_sub, hEE'⟩ :=
    exists_torusTile k p hε
  have hτ' : IsRohlinTower (torusRotationEquiv α) p E' := by
    refine ⟨hE'_meas, ?_⟩
    intro m hm n hn hmn
    have hm_nonneg : 0 ≤ m := (Set.mem_Ico.mp hm).1
    have hn_nonneg : 0 ≤ n := (Set.mem_Ico.mp hn).1
    have hm_nat : m.toNat ∈ Set.Ico 0 p := by
      refine ⟨Nat.zero_le _, ?_⟩
      have hlt : ((m.toNat : ℤ) < (p : ℤ)) := by
        simpa [Int.toNat_of_nonneg hm_nonneg] using (Set.mem_Ico.mp hm).2
      exact Nat.cast_lt.mp hlt
    have hn_nat : n.toNat ∈ Set.Ico 0 p := by
      refine ⟨Nat.zero_le _, ?_⟩
      have hlt : ((n.toNat : ℤ) < (p : ℤ)) := by
        simpa [Int.toNat_of_nonneg hn_nonneg] using (Set.mem_Ico.mp hn).2
      exact Nat.cast_lt.mp hlt
    have hmn_nat : m.toNat ≠ n.toNat := by
      intro heq
      apply hmn
      have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
      have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn_nonneg
      rw [← hm_eq, ← hn_eq, heq]
    have hdisj := hdisj_nat hm_nat hn_nat hmn_nat
    have hm_smul : (m.toNat : ℤ) • α = m.toNat • α := natCast_zsmul α m.toNat
    have hn_smul : (n.toNat : ℤ) • α = n.toNat • α := natCast_zsmul α n.toNat
    change Disjoint ((zpow (torusRotationEquiv α) m) '' E')
      ((zpow (torusRotationEquiv α) n) '' E')
    rw [torusRotationEquiv_zpow_image_eq_add, torusRotationEquiv_zpow_image_eq_add,
      ← Int.toNat_of_nonneg hm_nonneg, ← Int.toNat_of_nonneg hn_nonneg, hm_smul, hn_smul]
    exact hdisj
  have hBH_ret : ∀ n ∈ bohrHammingBall α k η, (zpow (torusRotationEquiv α) n) '' E ⊆ E' := by
    intro n hn y hy
    rw [torusRotationEquiv_zpow_image_eq_add] at hy
    rcases hy with ⟨x, hx, _, rfl, rfl⟩
    exact hBH_sub ⟨x, hx, n • α, ⟨n, hn, rfl⟩, rfl⟩
  exact ⟨d, α, η, E, E', hkd, hη, hα_ind, ⟨hkd, hη, α, hα_ind, rfl⟩,
    hτ'.mono hE_meas hEE', hτ', hE_gt, hEE', hBH_ret⟩

end TorusRohlin

/-! ### 2. Bohr-Hamming Extension of Finite $\delta$-Nonrecurrent Sets (Lemma 4.3) -/

section BohrHammingExtension

/-- **Lemma 4.3 (`\label{lem:2Pieces}`)**: Let $\delta > 0$ and $k \in \mathbb{N}$. If
$S \subseteq \mathbb{Z}$ is finite and $\delta$-nonrecurrent, then there exist $\eta > 0$ and a
proper Bohr-Hamming ball $BH$ of radius $(k, \eta)$ such that $S + BH$ is
$\delta$-nonrecurrent. -/
theorem exists_properBohrHammingBall_isDeltaNonrecurrent_add {δ : ℝ} (hδ : 0 < δ)
    (k : ℕ) {S : Set ℤ} (hS : S.Finite) (hrec : IsDeltaNonrecurrent δ S) :
    ∃ (d : ℕ) (η : ℝ) (BH : Set ℤ),
      IsProperBohrHammingBall d k η BH ∧ IsDeltaNonrecurrent δ (S + BH) := by
  obtain ⟨p, hp, A, hA_sub, hA_card, hA_disj, hAS_sub⟩ :=
    exists_prime_interval_subset_of_isDeltaNonrecurrent hS hrec
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hδp_pos : 0 < δ * (p : ℝ) := mul_pos hδ hp_pos
  have hA_pos : (0 : ℝ) < (A.ncard : ℝ) := hδp_pos.trans hA_card
  let r : ℝ := δ * (p : ℝ) / (A.ncard : ℝ)
  have hr_lt_one : r < 1 := (div_lt_one hA_pos).mpr hA_card
  let ε : ℝ := (1 - r) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hδ_lt : δ < (A.ncard : ℝ) * ((1 - ε) / (p : ℝ)) := by
    have hr_lt_one_sub : r < 1 - ε := by dsimp [ε]; linarith
    have hmul : r * (A.ncard : ℝ) < (1 - ε) * (A.ncard : ℝ) :=
      mul_lt_mul_of_pos_right hr_lt_one_sub hA_pos
    have hr_mul : r * (A.ncard : ℝ) = δ * (p : ℝ) := div_mul_cancel₀ _ hA_pos.ne'
    rw [hr_mul] at hmul
    have hdiv : δ < (1 - ε) * (A.ncard : ℝ) / (p : ℝ) := (lt_div_iff₀ hp_pos).mpr hmul
    linarith [show (1 - ε) * (A.ncard : ℝ) / (p : ℝ) = (A.ncard : ℝ) * ((1 - ε) / (p : ℝ)) by
      ring]
  obtain ⟨d, α, η, E, E', _, _, _, hBH_prop, hτ, hτ', hE_gt, hEE', hBH_ret⟩ :=
    exists_rohlinTower_torusRotation k hp hε
  have hwitness :
      RohlinWitnessesDeltaNonrecurrence volume (torusRotationEquiv α) p E δ S :=
    ⟨hτ, A, hA_sub, hAS_sub, hA_disj, hδ_lt.trans (mul_lt_mul_of_pos_left hE_gt hA_pos)⟩
  have hunion_rec :=
    isDeltaNonrecurrent_union_add_of_rohlinTower
      (measurePreserving_torusRotationEquiv α) hwitness hτ' hEE'
  have hBH_sub_set :
      bohrHammingBall α k η ⊆ {n : ℤ | (zpow (torusRotationEquiv α) n) '' E ⊆ E'} :=
    fun n hn ↦ hBH_ret n hn
  have hsub_union :
      S + bohrHammingBall α k η ⊆
        S ∪ (S + {n : ℤ | (zpow (torusRotationEquiv α) n) '' E ⊆ E'}) :=
    (Set.add_subset_add_left hBH_sub_set).trans Set.subset_union_right
  exact ⟨d, η, bohrHammingBall α k η, hBH_prop, hunion_rec.anti_right hsub_union⟩

end BohrHammingExtension

/-! ### 3. Main Results: Theorems 1.2, 1.3 and Corollary 1.4 -/

section MainTheorems

/-- **Theorem 1.3 (`\label{thm:Strong}`)**: If $S \subseteq \mathbb{Z}$ is Bohr dense and
$\delta < 1 / 2$, then there exists a Bohr-dense $\delta$-nonrecurrent subset $S' \subseteq S$. -/
theorem exists_subset_isBohrDense_isDeltaNonrecurrent {S : Set ℤ} (hS : IsBohrDense S)
    {δ : ℝ} (hδ : δ < 1 / 2) :
    ∃ S' : Set ℤ, S' ⊆ S ∧ IsBohrDense S' ∧ IsDeltaNonrecurrent δ S' := by
  let δ₀ : ℝ := max δ 0
  have hδ₀_nonneg : 0 ≤ δ₀ := le_max_right δ 0
  have hδ₀_lt_half : δ₀ < 1 / 2 := max_lt hδ (by norm_num)
  let δ' : ℝ := (δ₀ + 1 / 2) / 2
  have hδ₀_lt_δ' : δ₀ < δ' := by dsimp [δ']; linarith
  have hδ'_lt_half : δ' < 1 / 2 := by dsimp [δ']; linarith
  have hδ'_pos : 0 < δ' := lt_of_le_of_lt hδ₀_nonneg hδ₀_lt_δ'
  obtain ⟨s₁, hs₁S, hs₁_odd⟩ :=
    hS {n : ℤ | Odd n} ⟨1, isRankBohrNhd_odd⟩ ⟨1, odd_one⟩
  have hS₀_rec : IsDeltaNonrecurrent δ' ({s₁} : Set ℤ) :=
    (odd_isDeltaNonrecurrent hδ'_lt_half).anti_right (Set.singleton_subset_iff.mpr hs₁_odd)
  let Inv := {T : Set ℤ // T.Nonempty ∧ T ⊆ S ∧ T.Finite ∧ IsDeltaNonrecurrent δ' T}
  have hstep : ∀ (k : ℕ) (cur : Inv),
      ∃ nxt : Inv, cur.1 ⊆ nxt.1 ∧
        ∀ m : ℤ, |m| ≤ (k + 1 : ℤ) →
          IsApproxBohrRecurrent (k + 1) (1 / ((k : ℝ) + 1)) (nxt.1 - {m}) := by
    intro k ⟨T, hT_ne, hT_sub, hT_fin, hT_rec⟩
    obtain ⟨d, η, BH, hBH_prop, hadd_rec⟩ :=
      exists_properBohrHammingBall_isDeltaNonrecurrent_add hδ'_pos (k + 1) hT_fin hT_rec
    obtain ⟨t₀, ht₀⟩ := hT_ne
    have hBH_shift_sub : BH + {t₀} ⊆ T + BH := by
      rintro _ ⟨b, hb, c, hc, rfl⟩
      rw [Set.mem_singleton_iff.mp hc]
      dsimp only
      rw [add_comm b t₀]
      exact Set.add_mem_add ht₀ hb
    have hdense_shift : IsRankBohrDense (k + 1) (S ∩ (BH + {t₀})) :=
      hBH_prop.inter_add_singleton_isRankBohrDense (hS.isRankBohrDense d) t₀
    obtain ⟨F, hF_sub, hF_fin, hF_rec⟩ :=
      exists_finite_subset_sub_isApproxBohrRecurrent (ε := 1 / ((k : ℝ) + 1))
        hdense_shift (k + 1) (by positivity)
    let T' : Set ℤ := T ∪ F
    have hT'_sub_S : T' ⊆ S := Set.union_subset hT_sub (hF_sub.trans Set.inter_subset_left)
    have hT'_sub_add : T' ⊆ T + BH := by
      refine Set.union_subset ?_ ((hF_sub.trans Set.inter_subset_right).trans hBH_shift_sub)
      intro t ht
      simpa using Set.add_mem_add ht hBH_prop.zero_mem
    refine ⟨⟨T', ⟨t₀, Or.inl ht₀⟩, hT'_sub_S, hT_fin.union hF_fin,
      hadd_rec.anti_right hT'_sub_add⟩, Set.subset_union_left, ?_⟩
    intro m hm
    exact (hF_rec m hm).mono (Set.sub_subset_sub_right Set.subset_union_right)
  choose nextFn hnext_sub hnext_rec using hstep
  let seq : ℕ → Inv :=
    Nat.rec ⟨{s₁}, ⟨s₁, rfl⟩, Set.singleton_subset_iff.mpr hs₁S,
      Set.finite_singleton s₁, hS₀_rec⟩ nextFn
  have hseq_mono : Monotone (fun k ↦ (seq k).1) := by
    refine monotone_nat_of_le_succ fun k ↦ ?_
    exact hnext_sub k (seq k)
  let S' : Set ℤ := ⋃ k : ℕ, (seq k).1
  have hS'_sub : S' ⊆ S := Set.iUnion_subset fun k ↦ (seq k).2.2.1
  have hS'_δ₀ : IsDeltaNonrecurrent δ₀ S' := by
    refine isDeltaNonrecurrent_of_forall_finite_subset hδ₀_lt_δ' fun F hFS' hF_fin ↦ ?_
    have hex_N : ∃ N : ℕ, F ⊆ (seq N).1 := by
      revert hFS'
      refine Set.Finite.induction_on F hF_fin ?_ ?_
      · intro _
        exact ⟨0, Set.empty_subset _⟩
      · intro a F₀ _ _ ih hsub
        obtain ⟨N₁, hN₁⟩ := ih (Set.insert_subset_iff.mp hsub).2
        obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp (hsub (Set.mem_insert a F₀))
        refine ⟨max N₁ N₂, Set.insert_subset ?_ ?_⟩
        · exact hseq_mono (le_max_right N₁ N₂) hN₂
        · exact hN₁.trans (hseq_mono (le_max_left N₁ N₂))
    obtain ⟨N, hFN⟩ := hex_N
    exact (seq N).2.2.2.2.anti_right hFN
  have hS'_dense : IsBohrDense S' := by
    rw [isBohrDense_iff_forall_sub_isApproxBohrRecurrent]
    intro d ε hε m
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    let k : ℕ := max d (max m.natAbs K)
    have hdk : d ≤ k + 1 := (le_max_left d _).trans (Nat.le_succ k)
    have hmk : |m| ≤ (k + 1 : ℤ) := by
      have hm_le : m.natAbs ≤ k := (le_max_left m.natAbs K).trans (le_max_right d _)
      have hm_int : (m.natAbs : ℤ) ≤ (k + 1 : ℤ) := by exact_mod_cast hm_le.trans (Nat.le_succ k)
      simpa only [Int.natCast_natAbs] using hm_int
    have hεk : 1 / ((k : ℝ) + 1) ≤ ε := by
      have hK_le : (K : ℝ) ≤ (k : ℝ) + 1 := by
        exact_mod_cast ((le_max_right m.natAbs K).trans (le_max_right d _)).trans (Nat.le_succ k)
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : 1 / ε < (k : ℝ) + 1 := hK.trans_le hK_le
      have h2 : 1 < ((k : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
      exact (div_le_iff₀ hk_pos).mpr (by linarith)
    have hrec_k := hnext_rec k (seq k) m hmk
    have hsub_k : (seq (k + 1)).1 - {m} ⊆ S' - {m} :=
      Set.sub_subset_sub_right (Set.subset_iUnion (fun n ↦ (seq n).1) (k + 1))
    intro d' hd' α ε' hε' hε'le
    exact (hrec_k.mono hsub_k) d' (hd'.trans hdk) α hε' (hεk.trans hε'le)
  exact ⟨S', hS'_sub, hS'_dense, hS'_δ₀.mono_left (le_max_left δ 0)⟩

/-- **Theorem 1.2 (`\label{thm:Main}`, Part 1)**: For every $\varepsilon > 0$, there exist sets
$S, A \subseteq \mathbb{Z}$ such that $S$ is Bohr dense, $d^*(A) > 1 / 2 - \varepsilon$, and
$(A - A) \cap S = \varnothing$. -/
theorem exists_isBohrDense_upperBanachDensityInt_gt_disjoint_sub {ε : ℝ} (hε : 0 < ε) :
    ∃ S A : Set ℤ, IsBohrDense S ∧
      1 / 2 - ε < upperBanachDensityInt A ∧ Disjoint (A - A) S := by
  have huniv : IsBohrDense (Set.univ : Set ℤ) := fun B _ hne ↦ by simpa using hne
  obtain ⟨S, -, hS_dense, A, hA_dens, hdisj⟩ :=
    exists_subset_isBohrDense_isDeltaNonrecurrent huniv (by linarith : 1 / 2 - ε < 1 / 2)
  exact ⟨S, A, hS_dense, hA_dens, hdisj⟩

/-- **Theorem 1.2 (`\label{thm:Main}`, Part 2 / Problem 1.1 `\label{q:Main}`)**: For every
$\varepsilon > 0$, there exists a set $A \subseteq \mathbb{Z}$ with $d^*(A) > 1 / 2 - \varepsilon$
whose difference set $A - A$ contains no nonempty Bohr neighborhood of any integer. -/
theorem exists_upperBanachDensityInt_gt_not_contains_bohrNhd {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set ℤ, 1 / 2 - ε < upperBanachDensityInt A ∧
      ∀ B : Set ℤ, IsBohrNhd B → B.Nonempty → ¬ B ⊆ A - A := by
  obtain ⟨S, A, hS_dense, hA_dens, hdisj⟩ :=
    exists_isBohrDense_upperBanachDensityInt_gt_disjoint_sub hε
  refine ⟨A, hA_dens, fun B hB hBne hBA ↦ ?_⟩
  obtain ⟨x, hxS, hxB⟩ := hS_dense B hB hBne
  exact Set.disjoint_left.mp hdisj (hBA hxB) hxS

private lemma exists_subset_isBohrDense_sub_not_isMeasurableRecurrenceSet
    {T : Set ℤ} (hT : IsBohrDense T) (c : ℤ) :
    ∃ T' : Set ℤ, T' ⊆ T ∧ IsBohrDense T' ∧ ¬ IsMeasurableRecurrenceSet (T' - {c}) := by
  obtain ⟨U, hU_sub, hU_dense, hU_rec⟩ :=
    exists_subset_isBohrDense_isDeltaNonrecurrent
      (hT.sub_singleton c) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨U + {c}, ?_, hU_dense.add_singleton c, ?_⟩
  · rintro _ ⟨u, hu, _, rfl, rfl⟩
    have hu_sub := hU_sub hu
    rw [Set.mem_sub] at hu_sub
    rcases hu_sub with ⟨t, ht, y, hy, htc⟩
    rw [Set.mem_singleton_iff] at hy
    subst hy
    rw [← htc]
    change t - y + y ∈ T
    rwa [sub_add_cancel]
  · have heq : (U + {c}) - {c} = U := by
      ext x
      simp only [Set.mem_sub, Set.mem_add, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨u, hu, _, rfl, rfl⟩, _, rfl, hxc⟩
        have : x = u := by linarith
        rwa [this]
      · intro hx
        exact ⟨x + c, ⟨x, hx, c, rfl, rfl⟩, c, rfl, add_sub_cancel_right x c⟩
    rw [heq]
    exact not_isMeasurableRecurrenceSet_iff_isDeltaNonrecurrent_zero.mpr hU_rec

/-- **Corollary 1.4 (`\label{cor:Strong}`)**: If $S \subseteq \mathbb{Z}$ is Bohr dense, then
there exists a Bohr-dense subset $S' \subseteq S$ such that for every $m \in \mathbb{Z}$, the
punctured translate $(S' - m) \setminus \{0\}$ is not a set of measurable recurrence. -/
theorem exists_subset_isBohrDense_forall_sub_diff_zero_not_isMeasurableRecurrenceSet
    {S : Set ℤ} (hS : IsBohrDense S) :
    ∃ S' : Set ℤ, S' ⊆ S ∧ IsBohrDense S' ∧
      ∀ m : ℤ, ¬ IsMeasurableRecurrenceSet ((S' - {m}) \ {0}) := by
  let Inv := {T : Set ℤ // T ⊆ S ∧ IsBohrDense T}
  have hstep : ∀ (n : ℕ) (cur : Inv),
      ∃ nxt : Inv, nxt.1 ⊆ cur.1 ∧
        ¬ IsMeasurableRecurrenceSet ((nxt.1 - {((n + 1 : ℕ) : ℤ)}) \ {0}) ∧
        ¬ IsMeasurableRecurrenceSet ((nxt.1 - {-((n + 1 : ℕ) : ℤ)}) \ {0}) := by
    intro n ⟨T, hT_sub, hT_dense⟩
    let c : ℤ := ((n + 1 : ℕ) : ℤ)
    obtain ⟨T₁, hT₁_sub, hT₁_dense, hT₁_not_rec⟩ :=
      exists_subset_isBohrDense_sub_not_isMeasurableRecurrenceSet hT_dense c
    obtain ⟨T₂, hT₂_sub, hT₂_dense, hT₂_not_rec⟩ :=
      exists_subset_isBohrDense_sub_not_isMeasurableRecurrenceSet hT₁_dense (-c)
    refine ⟨⟨T₂, hT₂_sub.trans (hT₁_sub.trans hT_sub), hT₂_dense⟩,
      hT₂_sub.trans hT₁_sub, ?_, ?_⟩
    · intro hrec
      apply hT₁_not_rec
      refine hrec.mono (Set.sdiff_subset.trans ?_)
      exact Set.sub_subset_sub_right hT₂_sub
    · intro hrec
      apply hT₂_not_rec
      exact hrec.mono Set.sdiff_subset
  choose nextFn hnext_sub hnext_pos_rec hnext_neg_rec using hstep
  obtain ⟨S₀, hS₀_sub, hS₀_dense, hS₀_not_rec⟩ :=
    exists_subset_isBohrDense_sub_not_isMeasurableRecurrenceSet hS 0
  let seq : ℕ → Inv := Nat.rec ⟨S₀, hS₀_sub, hS₀_dense⟩ nextFn
  have hseq_anti : Antitone (fun n ↦ (seq n).1) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    exact hnext_sub n (seq n)
  obtain ⟨R, hR_prop, hS'_dense⟩ :=
    exists_finite_seq_iUnion_isBohrDense fun n ↦ (seq n).2.2
  let S' : Set ℤ := ⋃ n : ℕ, R n
  have hS'_sub : S' ⊆ S := Set.iUnion_subset fun n ↦ (hR_prop n).1.trans (seq n).2.1
  refine ⟨S', hS'_sub, hS'_dense, fun m ↦ ?_⟩
  let N : ℕ := m.natAbs
  have hSN_not_rec : ¬ IsMeasurableRecurrenceSet (((seq N).1 - {m}) \ {0}) := by
    cases hN : N with
    | zero =>
        have hm0 : m = 0 := Int.natAbs_eq_zero.mp hN
        rw [hm0]
        intro hrec
        exact hS₀_not_rec (hrec.mono Set.sdiff_subset)
    | succ k =>
        rcases Int.natAbs_eq m with hm | hm
        · change m = (N : ℤ) at hm
          rw [hN] at hm
          rw [hm]
          exact hnext_pos_rec k (seq k)
        · change m = -(N : ℤ) at hm
          rw [hN] at hm
          rw [hm]
          exact hnext_neg_rec k (seq k)
  let tail : Set ℤ := ((S' - {m}) \ {0}) ∩ (((seq N).1 - {m}) \ {0})
  let head : Set ℤ := ((S' - {m}) \ {0}) \ (((seq N).1 - {m}) \ {0})
  have hdecomp : (S' - {m}) \ {0} = head ∪ tail := (Set.sdiff_union_inter _ _).symm
  have htail_not_rec : ¬ IsMeasurableRecurrenceSet tail := fun hrec ↦
    hSN_not_rec (hrec.mono Set.inter_subset_right)
  have hhead_fin : head.Finite := by
    have hS'_diff_fin : (S' \ (seq N).1).Finite := by
      refine ((Finset.range N).finite_toSet.biUnion fun n _ ↦ (hR_prop n).2).subset ?_
      intro x ⟨hxS', hxSN⟩
      obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp hxS'
      refine Set.mem_iUnion₂.mpr ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), hxn⟩
      by_contra! hNn
      exact hxSN (hseq_anti hNn ((hR_prop n).1 hxn))
    refine (hS'_diff_fin.sub (Set.finite_singleton m)).subset ?_
    rintro x ⟨⟨hxS'm, hx0⟩, hx_not_SN⟩
    rw [Set.mem_sub] at hxS'm ⊢
    rcases hxS'm with ⟨y, hyS', z, hz, rfl⟩
    exact ⟨y, ⟨hyS', fun hySN ↦ hx_not_SN ⟨⟨y, hySN, z, hz, rfl⟩, hx0⟩⟩, z, hz, rfl⟩
  have hhead_diff_zero : head \ {0} = head := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
    exact fun hx ↦ hx.1.2
  have hhead_not_rec : ¬ IsMeasurableRecurrenceSet head := by
    rw [← hhead_diff_zero]
    exact not_isMeasurableRecurrenceSet_diff_zero_of_finite hhead_fin
  rw [hdecomp]
  exact not_isMeasurableRecurrenceSet_union hhead_not_rec htail_not_rec

end MainTheorems

end Papers.arxiv_2002_06994
