module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Hua Sun, Mingyue Ji, Daniela
   Tuninetti, Giuseppe Caire, "Cache-aided General Linear Function Retrieval", arXiv:2012.14394
   (v1), https://arxiv.org/abs/2012.14394v1, DOI: https://doi.org/10.3390/e23010025. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_14394.LinearElimination
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grouping, Division Lemma, and Finite-Length Achievable Schemes

Formalizes the division lemma (Lemma 1), modular user grouping, corner-point scheme, and
finite-length achievable schemes for both memory regimes from Kai Wan, Hua Sun, Mingyue Ji,
Daniela Tuninetti, and Giuseppe Caire, *Cache-aided General Linear Function Retrieval*
(`arXiv:2012.14394v1`).

## Main declarations

- `Papers.arxiv_2012_14394.division_lemma`, `Papers.arxiv_2012_14394.block_modPos_ne`,
  `Papers.arxiv_2012_14394.div_eq_imp_mod_ne`, `Papers.arxiv_2012_14394.groupSize_le_ceilDiv`:
  Lemma 1 and modular group structure for residue classes modulo `g` and `g + 1`.
- `Papers.arxiv_2012_14394.isUncodedAchievable_mono_mem`,
  `Papers.arxiv_2012_14394.isUncodedAchievable_add`: cache-size monotonicity and
  library-splitting combinators for uncoded retrieval codes.
- `Papers.arxiv_2012_14394.corner_point_achievable`,
  `Papers.arxiv_2012_14394.corner_point_rem_achievable`: finite-length grouped corner-point
  schemes at cache fraction `(g - 1) / g`.
- `Papers.arxiv_2012_14394.case1_rho1_achievable`,
  `Papers.arxiv_2012_14394.case1_rho2_achievable`,
  `Papers.arxiv_2012_14394.case1_ge_achievable`,
  `Papers.arxiv_2012_14394.case2_achievable`: finite-length uncoded-achievable protocols
  matching Theorem 1 across both memory regimes.

## Source correspondence

- `arxiv_revised_manuscript_entropy_cachefunction_v5.tex`:
  Section III (`thm:main achievable scheme` intuition, eqs. `(27)` and `(30)`), Appendix A
  (`app:achieve`, lines 1120–1461), and Appendix B (`sec:division lemma`, Lemma 1, lines
  1405–1495).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2012_14394

section DivisionLemma

/-- For `1 ≤ k` and `0 < a`, `ceilDiv k a - 1 = (k - 1) / a`. -/
lemma ceilDiv_sub_one_eq_div {k a : ℕ} (hk : 1 ≤ k) (ha : 0 < a) :
    ceilDiv k a - 1 = (k - 1) / a := by
  rw [ceilDiv_def]
  simp only [Nat.pos_iff_ne_zero.mp ha, ↓reduceIte]
  have h1 : k + a - 1 = (k - 1) + 1 * a := by omega
  rw [h1, Nat.add_mul_div_right _ _ ha, Nat.add_sub_cancel]

/-- Euclidean representation `k = ((k - 1) / a) * a + modPos k a` for `1 ≤ k` and `0 < a`. -/
lemma eq_div_mul_add_modPos {k a : ℕ} (hk : 1 ≤ k) (ha : 0 < a) :
    k = ((k - 1) / a) * a + modPos k a := by
  have hsub := modPos_sub_one_eq_mod hk ha
  have hpos := modPos_pos k ha
  have hdiv := Nat.div_add_mod (k - 1) a
  have hmul : a * ((k - 1) / a) = ((k - 1) / a) * a := mul_comm _ _
  omega

/-- For `1 ≤ j ≤ a`, `modPos (q * a + j) a = j`. -/
lemma modPos_mul_add_eq {q j a : ℕ} (hj1 : 1 ≤ j) (hja : j ≤ a) :
    modPos (q * a + j) a = j := by
  rw [modPos_def]
  rcases eq_or_lt_of_le hja with rfl | hlt
  · have hdiv : (q * j + j) % j = 0 := by
      rw [show q * j + j = (q + 1) * j by ring, Nat.mul_mod_left]
    simp [hdiv]
  · have hmod : (q * a + j) % a = j := by
      rw [Nat.add_comm (q * a) j, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hj0 : j ≠ 0 := by omega
    simp [hmod, hj0]

/-- Lemma 1 (`lemma:division lemma`, Appendix B): if `k₁` lies in the same `g`-block as `k`
with `k₁ = ((k - 1) / g) * g + j` and `1 ≤ j ≤ g`, `j ≠ modPos k g`, then `k₁` differs from `k`
modulo both `g` and `g + 1` under the positive-representative `modPos` convention. -/
theorem division_lemma {k k₁ g j : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g)
    (hj1 : 1 ≤ j) (hjg : j ≤ g) (hk1 : k₁ = ((k - 1) / g) * g + j)
    (hne : j ≠ modPos k g) :
    modPos k₁ g ≠ modPos k g ∧ modPos k₁ (g + 1) ≠ modPos k (g + 1) := by
  refine ⟨?_, ?_⟩
  · rw [hk1, modPos_mul_add_eq hj1 hjg]
    exact hne
  · intro heq
    have hk_rep : k = ((k - 1) / g) * g + modPos k g := eq_div_mul_add_modPos hk hg
    have hk1_pos : 1 ≤ k₁ := by omega
    have hg1 : 0 < g + 1 := Nat.succ_pos g
    have hk_rep1 : k = ((k - 1) / (g + 1)) * (g + 1) + modPos k (g + 1) :=
      eq_div_mul_add_modPos hk hg1
    have hk1_rep1 : k₁ = ((k₁ - 1) / (g + 1)) * (g + 1) + modPos k₁ (g + 1) :=
      eq_div_mul_add_modPos hk1_pos hg1
    have hdiff1 : (k : ℤ) - (k₁ : ℤ) = (modPos k g : ℤ) - (j : ℤ) := by omega
    have hdiff2 : (k : ℤ) - (k₁ : ℤ) =
        (((k - 1) / (g + 1) : ℤ) - ((k₁ - 1) / (g + 1) : ℤ)) * ((g : ℤ) + 1) := by
      have hk_z : (k : ℤ) =
          ((k - 1) / (g + 1) : ℤ) * ((g : ℤ) + 1) + (modPos k (g + 1) : ℤ) := by
        exact_mod_cast hk_rep1
      have hk1_z : (k₁ : ℤ) =
          ((k₁ - 1) / (g + 1) : ℤ) * ((g : ℤ) + 1) + (modPos k₁ (g + 1) : ℤ) := by
        exact_mod_cast hk1_rep1
      rw [heq] at hk1_z
      linarith
    have hmk_pos : 1 ≤ modPos k g := modPos_pos k hg
    have hmk_le : modPos k g ≤ g := modPos_le k hg
    let d : ℤ := ((k - 1) / (g + 1) : ℤ) - ((k₁ - 1) / (g + 1) : ℤ)
    have hmul : d * ((g : ℤ) + 1) = (modPos k g : ℤ) - (j : ℤ) := by
      dsimp [d]
      linarith
    have hlo : -((g : ℤ) + 1) < d * ((g : ℤ) + 1) := by omega
    have hhi : d * ((g : ℤ) + 1) < (g : ℤ) + 1 := by omega
    rcases (by omega : d = 0 ∨ 1 ≤ d ∨ d ≤ -1) with hd0 | hd1 | hdneg
    · rw [hd0, zero_mul] at hmul
      exact hne (by omega)
    · nlinarith
    · nlinarith

/-- Block membership `(i - 1) * g < k ∧ k ≤ i * g` is equivalent to `1 ≤ k ∧ (k - 1) / g = i - 1`
for `1 ≤ i` and `1 ≤ g`. -/
lemma mem_block_iff_div_eq {i k g : ℕ} (hi : 1 ≤ i) (hg : 1 ≤ g) :
    ((i - 1) * g < k ∧ k ≤ i * g) ↔ (1 ≤ k ∧ (k - 1) / g = i - 1) := by
  constructor
  · rintro ⟨hlt, hle⟩
    have hk : 1 ≤ k := by omega
    refine ⟨hk, ?_⟩
    have hlo : (i - 1) * g ≤ k - 1 := by omega
    have hhi : k - 1 < (i - 1) * g + g := by
      have hi_mul : i * g = (i - 1) * g + g := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hi]
      omega
    have h1 : k - 1 = g * (i - 1) + ((k - 1) - (i - 1) * g) := by
      have hcomm : g * (i - 1) = (i - 1) * g := mul_comm _ _
      omega
    have hrem : (k - 1) - (i - 1) * g < g := by omega
    rw [h1, Nat.mul_add_div hg, Nat.div_eq_of_lt hrem, add_zero]
  · rintro ⟨hk, hdiv⟩
    have hadd := Nat.div_add_mod (k - 1) g
    have hlt := Nat.mod_lt (k - 1) hg
    have hi_mul : i * g = (i - 1) * g + g := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hi]
    have hcomm : g * (i - 1) = (i - 1) * g := mul_comm _ _
    rw [hdiv] at hadd
    omega

/-- Pairwise distinctness corollary of Lemma 1: any two distinct indices `k ≠ k₁` in the same
`g`-block (`(k - 1) / g = (k₁ - 1) / g`) satisfy `modPos k g ≠ modPos k₁ g` and
`modPos k (g + 1) ≠ modPos k₁ (g + 1)`. -/
theorem block_modPos_ne {k k₁ g : ℕ} (hk : 1 ≤ k) (hk₁ : 1 ≤ k₁) (hg : 1 ≤ g)
    (hdiv : (k - 1) / g = (k₁ - 1) / g) (hne : k ≠ k₁) :
    modPos k g ≠ modPos k₁ g ∧ modPos k (g + 1) ≠ modPos k₁ (g + 1) := by
  have hk1_rep : k₁ = ((k - 1) / g) * g + modPos k₁ g := by
    rw [hdiv]
    exact eq_div_mul_add_modPos hk₁ hg
  have hj1 : 1 ≤ modPos k₁ g := modPos_pos k₁ hg
  have hjg : modPos k₁ g ≤ g := modPos_le k₁ hg
  have hmod_ne : modPos k₁ g ≠ modPos k g := by
    intro heq
    apply hne
    have hk_rep := eq_div_mul_add_modPos hk hg
    omega
  have hres := division_lemma hk hg hj1 hjg hk1_rep hmod_ne
  exact ⟨hres.1.symm, hres.2.symm⟩

/-- Zero-indexed `Fin`-compatible corollary of Lemma 1: distinct users `k ≠ k₁` with
`k / g = k₁ / g` lie in distinct residue classes modulo both `g` and `g + 1`. -/
lemma div_eq_imp_mod_ne {k k₁ g : ℕ} (hg : 1 ≤ g) (hdiv : k / g = k₁ / g) (hne : k ≠ k₁) :
    k % g ≠ k₁ % g ∧ k % (g + 1) ≠ k₁ % (g + 1) := by
  have hblock := block_modPos_ne (by omega : 1 ≤ k + 1) (by omega : 1 ≤ k₁ + 1) hg
    (by simpa using hdiv) (by omega)
  have hm1 : modPos (k + 1) g - 1 = k % g := by
    simpa using modPos_sub_one_eq_mod (by omega : 1 ≤ k + 1) hg
  have hm2 : modPos (k₁ + 1) g - 1 = k₁ % g := by
    simpa using modPos_sub_one_eq_mod (by omega : 1 ≤ k₁ + 1) hg
  have hn1 : modPos (k + 1) (g + 1) - 1 = k % (g + 1) := by
    simpa using modPos_sub_one_eq_mod (by omega : 1 ≤ k + 1) (Nat.succ_pos g)
  have hn2 : modPos (k₁ + 1) (g + 1) - 1 = k₁ % (g + 1) := by
    simpa using modPos_sub_one_eq_mod (by omega : 1 ≤ k₁ + 1) (Nat.succ_pos g)
  have hp1 : 1 ≤ modPos (k + 1) g := modPos_pos _ hg
  have hp2 : 1 ≤ modPos (k₁ + 1) g := modPos_pos _ hg
  have hq1 : 1 ≤ modPos (k + 1) (g + 1) := modPos_pos _ (Nat.succ_pos g)
  have hq2 : 1 ≤ modPos (k₁ + 1) (g + 1) := modPos_pos _ (Nat.succ_pos g)
  refine ⟨fun h ↦ hblock.1 (by omega), fun h ↦ hblock.2 (by omega)⟩

private lemma div_lt_ceilDiv {k K g : ℕ} (hk : k < K) (hg : 1 ≤ g) :
    k / g < ceilDiv K g := by
  have hK : 1 ≤ K := by omega
  have hsub : ceilDiv K g - 1 = (K - 1) / g := ceilDiv_sub_one_eq_div hK hg
  have hpos : 1 ≤ ceilDiv K g := by
    rw [ceilDiv_def]
    simp only [Nat.pos_iff_ne_zero.mp hg, ↓reduceIte]
    exact Nat.div_pos (by omega) hg
  have hle : k / g ≤ (K - 1) / g := Nat.div_le_div_right (by omega)
  omega

/-- Each modular group `{k : Fin K | k % g = i}` contains at most `⌈K / g⌉` users. -/
lemma groupSize_le_ceilDiv {K g : ℕ} (hg : 1 ≤ g) (i : Fin g) :
    (Finset.univ.filter fun k : Fin K ↦ (k : ℕ) % g = (i : ℕ)).card ≤ ceilDiv K g := by
  let S : Finset (Fin K) := Finset.univ.filter fun k : Fin K ↦ (k : ℕ) % g = (i : ℕ)
  change S.card ≤ ceilDiv K g
  have hcard : S.card ≤ (Finset.univ : Finset (Fin (ceilDiv K g))).card := by
    refine Finset.card_le_card_of_injOn
      (fun k ↦ ⟨(k : ℕ) / g, div_lt_ceilDiv k.isLt hg⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro k₁ hk₁ k₂ hk₂ heq
    have hm₁ : (k₁ : ℕ) % g = (i : ℕ) := (Finset.mem_filter.mp hk₁).2
    have hm₂ : (k₂ : ℕ) % g = (i : ℕ) := (Finset.mem_filter.mp hk₂).2
    have hd : (k₁ : ℕ) / g = (k₂ : ℕ) / g := by
      simpa [Fin.ext_iff] using congrArg Fin.val heq
    ext
    have h1 := Nat.div_add_mod (k₁ : ℕ) g
    have h2 := Nat.div_add_mod (k₂ : ℕ) g
    rw [hd, hm₁] at h1
    rw [hm₂] at h2
    omega
  simpa using hcard

end DivisionLemma

section AchievabilityCombinators

/-- Monotonicity of uncoded achievability in cache size `M` when `0 < F_len`. -/
theorem isUncodedAchievable_mono_mem {K F_len L M₀ M R : ℕ} {F : Type*} [Semiring F]
    (hM : M₀ ≤ M) (hF : 0 < F_len) (h : IsUncodedAchievable K F_len L M₀ R F) :
    IsUncodedAchievable K F_len L M R F := by
  rcases h with ⟨c, ⟨idx₀, hunc⟩, hdec⟩
  let idx : Fin K → Fin M → Fin F_len :=
    fun k m ↦ if hm : (m : ℕ) < M₀ then idx₀ k ⟨m, hm⟩ else ⟨0, hF⟩
  refine ⟨{
    place := fun k w m ↦
      if hm : (m : ℕ) < M₀ then c.place k w ⟨m, hm⟩ else w ⟨0, hF⟩
    encode := c.encode
    decode := fun k D z x ↦ c.decode k D (fun m₀ ↦ z (Fin.castLE hM m₀)) x
  }, ⟨idx, ?_⟩, ?_⟩
  · intro k w m
    dsimp only [idx]
    split_ifs with hm
    · exact hunc k w ⟨m, hm⟩
    · rfl
  · intro D w k
    have hz : (fun m₀ : Fin M₀ ↦
        (if hm : ((Fin.castLE hM m₀ : Fin M) : ℕ) < M₀ then
          c.place k w ⟨(Fin.castLE hM m₀ : Fin M), hm⟩
        else w ⟨0, hF⟩)) = c.place k w := by
      ext m₀
      simp [m₀.isLt]
    dsimp only
    rw [hz]
    exact hdec D w k

/-- Library-splitting combinator: combining uncoded schemes for `(F₁, M₁, R₁)` and `(F₂, M₂, R₂)`
yields an uncoded scheme for `(F₁ + F₂, M₁ + M₂, R₁ + R₂)`. -/
theorem isUncodedAchievable_add {K F₁ F₂ L M₁ M₂ R₁ R₂ : ℕ} {F : Type*} [Semiring F]
    (h₁ : IsUncodedAchievable K F₁ L M₁ R₁ F)
    (h₂ : IsUncodedAchievable K F₂ L M₂ R₂ F) :
    IsUncodedAchievable K (F₁ + F₂) L (M₁ + M₂) (R₁ + R₂) F := by
  rcases h₁ with ⟨c₁, ⟨idx₁, hunc₁⟩, hdec₁⟩
  rcases h₂ with ⟨c₂, ⟨idx₂, hunc₂⟩, hdec₂⟩
  let eF : Fin F₁ ⊕ Fin F₂ ≃ Fin (F₁ + F₂) := finSumFinEquiv
  let eM : Fin M₁ ⊕ Fin M₂ ≃ Fin (M₁ + M₂) := finSumFinEquiv
  let eR : Fin R₁ ⊕ Fin R₂ ≃ Fin (R₁ + R₂) := finSumFinEquiv
  let w₁ : (Fin (F₁ + F₂) → F) → (Fin F₁ → F) := fun w j ↦ w (eF (Sum.inl j))
  let w₂ : (Fin (F₁ + F₂) → F) → (Fin F₂ → F) := fun w j ↦ w (eF (Sum.inr j))
  let D₁ : (Fin K → Matrix (Fin L) (Fin (F₁ + F₂)) F) → Fin K → Matrix (Fin L) (Fin F₁) F :=
    fun D k ↦ Matrix.of fun l j ↦ D k l (eF (Sum.inl j))
  let D₂ : (Fin K → Matrix (Fin L) (Fin (F₁ + F₂)) F) → Fin K → Matrix (Fin L) (Fin F₂) F :=
    fun D k ↦ Matrix.of fun l j ↦ D k l (eF (Sum.inr j))
  let idx : Fin K → Fin (M₁ + M₂) → Fin (F₁ + F₂) := fun k m ↦
    match eM.symm m with
    | Sum.inl m₁ => eF (Sum.inl (idx₁ k m₁))
    | Sum.inr m₂ => eF (Sum.inr (idx₂ k m₂))
  refine ⟨{
    place := fun k w m ↦
      match eM.symm m with
      | Sum.inl m₁ => c₁.place k (w₁ w) m₁
      | Sum.inr m₂ => c₂.place k (w₂ w) m₂
    encode := fun D w r ↦
      match eR.symm r with
      | Sum.inl r₁ => c₁.encode (D₁ D) (w₁ w) r₁
      | Sum.inr r₂ => c₂.encode (D₂ D) (w₂ w) r₂
    decode := fun k D z x ↦
      c₁.decode k (D₁ D) (fun m₁ ↦ z (eM (Sum.inl m₁))) (fun r₁ ↦ x (eR (Sum.inl r₁))) +
        c₂.decode k (D₂ D) (fun m₂ ↦ z (eM (Sum.inr m₂))) (fun r₂ ↦ x (eR (Sum.inr r₂)))
  }, ⟨idx, ?_⟩, ?_⟩
  · intro k w m
    dsimp only [idx]
    cases eM.symm m with
    | inl m₁ => exact hunc₁ k (w₁ w) m₁
    | inr m₂ => exact hunc₂ k (w₂ w) m₂
  · intro D w k
    have hz₁ : (fun m₁ : Fin M₁ ↦
        match eM.symm (eM (Sum.inl m₁)) with
        | Sum.inl a => c₁.place k (w₁ w) a
        | Sum.inr b => c₂.place k (w₂ w) b) = c₁.place k (w₁ w) := by
      ext m₁; simp
    have hz₂ : (fun m₂ : Fin M₂ ↦
        match eM.symm (eM (Sum.inr m₂)) with
        | Sum.inl a => c₁.place k (w₁ w) a
        | Sum.inr b => c₂.place k (w₂ w) b) = c₂.place k (w₂ w) := by
      ext m₂; simp
    have hx₁ : (fun r₁ : Fin R₁ ↦
        match eR.symm (eR (Sum.inl r₁)) with
        | Sum.inl a => c₁.encode (D₁ D) (w₁ w) a
        | Sum.inr b => c₂.encode (D₂ D) (w₂ w) b) = c₁.encode (D₁ D) (w₁ w) := by
      ext r₁; simp
    have hx₂ : (fun r₂ : Fin R₂ ↦
        match eR.symm (eR (Sum.inr r₂)) with
        | Sum.inl a => c₁.encode (D₁ D) (w₁ w) a
        | Sum.inr b => c₂.encode (D₂ D) (w₂ w) b) = c₂.encode (D₂ D) (w₂ w) := by
      ext r₂; simp
    dsimp only
    rw [hz₁, hz₂, hx₁, hx₂, hdec₁ (D₁ D) (w₁ w) k, hdec₂ (D₂ D) (w₂ w) k]
    ext l
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [← Equiv.sum_comp eF, Fintype.sum_sum_type]
    rfl

end AchievabilityCombinators

section CornerPoint

private def skipEquiv {g : ℕ} (hg : 1 ≤ g) (i : Fin g) : Fin (g - 1) ≃ {j : Fin g // j ≠ i} where
  toFun x :=
    if h : (x : ℕ) < (i : ℕ) then
      ⟨⟨x, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega⟩
    else
      ⟨⟨x + 1, by omega⟩, fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega⟩
  invFun j :=
    if h : (j.1 : ℕ) < (i : ℕ) then ⟨j.1, by omega⟩
    else ⟨j.1 - 1, by have hne := Fin.val_ne_of_ne j.2; omega⟩
  left_inv x := by
    dsimp only
    by_cases h1 : (x : ℕ) < (i : ℕ)
    · simp [h1]
    · have h2 : ¬((x : ℕ) + 1 < (i : ℕ)) := by omega
      simp only [h1, h2, dite_false]; ext; dsimp only; omega
  right_inv j := by
    rcases j with ⟨j, hj⟩
    have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne hj
    dsimp only
    by_cases h1 : (j : ℕ) < (i : ℕ)
    · simp [h1]
    · have h2 : ¬((j : ℕ) - 1 < (i : ℕ)) := by omega
      simp only [h1, h2, dite_false]; ext; dsimp only; omega

private def optionSkipEquiv {g : ℕ} (hg : 1 ≤ g) (i : Fin g) : Option (Fin (g - 1)) ≃ Fin g where
  toFun
    | none => i
    | some x => (skipEquiv hg i x).1
  invFun j := if h : j = i then none else some ((skipEquiv hg i).symm ⟨j, h⟩)
  left_inv o := by
    cases o with
    | none => simp
    | some x =>
      have hne : (skipEquiv hg i x).1 ≠ i := (skipEquiv hg i x).2
      simp [hne]
  right_inv j := by
    by_cases h : j = i
    · simp [h]
    · simp [h]

private lemma sum_fin_eq_add_skipEquiv {g : ℕ} (hg : 1 ≤ g) {M : Type*} [AddCommMonoid M]
    (i : Fin g) (f : Fin g → M) :
    (∑ j : Fin g, f j) = f i + ∑ x : Fin (g - 1), f (skipEquiv hg i x).1 := by
  rw [← Equiv.sum_comp (optionSkipEquiv hg i), Fintype.sum_option]
  rfl

private lemma exists_group_delivery {K g b L' U : ℕ} (grp : Fin K → Fin g)
    (hcard : ∀ i : Fin g, (Finset.univ.filter fun k ↦ grp k = i).card ≤ U)
    {F : Type*} [Semiring F] (A : Fin K → Matrix (Fin L') (Fin b) F) :
    ∃ (pkt : Fin g → (Fin b → F) → (Fin (min (U * L') b) → F))
      (rec : Fin K → (Fin (min (U * L') b) → F) → (Fin L' → F)),
      ∀ (k : Fin K) (u : Fin b → F), rec k (pkt (grp k) u) = (A k).mulVec u := by
  classical
  let G : Fin g → Finset (Fin K) := fun i ↦ Finset.univ.filter fun k ↦ grp k = i
  let eG : ∀ i : Fin g, Fin (G i).card ≃ {k : Fin K // k ∈ G i} :=
    fun i ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe (G i))).symm
  let S : ∀ i : Fin g, Matrix (Fin ((G i).card * L')) (Fin b) F := fun i ↦
    Matrix.of fun tl c ↦
      let p := finProdFinEquiv.symm tl
      A (eG i p.1).1 p.2 c
  have hfac : ∀ i : Fin g,
      ∃ (C : Matrix (Fin ((G i).card * L')) (Fin (min (U * L') b)) F)
        (E : Matrix (Fin (min (U * L') b)) (Fin b) F), C * E = S i := fun i ↦
    exists_matrix_factor_of_min_le (S i)
      (min_le_min_right b (Nat.mul_le_mul_right L' (hcard i)))
  let C : ∀ i : Fin g, Matrix (Fin ((G i).card * L')) (Fin (min (U * L') b)) F :=
    fun i ↦ (hfac i).choose
  let E : ∀ i : Fin g, Matrix (Fin (min (U * L') b)) (Fin b) F :=
    fun i ↦ (hfac i).choose_spec.choose
  have hCE : ∀ i : Fin g, C i * E i = S i := fun i ↦ (hfac i).choose_spec.choose_spec
  refine ⟨fun i u ↦ (E i).mulVec u, fun k p l ↦
    let i := grp k
    let hk : k ∈ G i := Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
    let t : Fin (G i).card := (eG i).symm ⟨k, hk⟩
    ((C i).mulVec p) (finProdFinEquiv (t, l)), ?_⟩
  intro k u
  ext l
  dsimp only
  let i := grp k
  let hk : k ∈ G i := Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩
  let t : Fin (G i).card := (eG i).symm ⟨k, hk⟩
  rw [Matrix.mulVec_mulVec, hCE i]
  change ((S i).mulVec u) (finProdFinEquiv (t, l)) = ((A k).mulVec u) l
  simp only [Matrix.mulVec, dotProduct, S, Matrix.of_apply, Equiv.symm_apply_apply]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have het : (eG i t).1 = k := congrArg Subtype.val ((eG i).apply_symm_apply ⟨k, hk⟩)
  rw [het]

private noncomputable def groupPkt {K g b L' U : ℕ} (grp : Fin K → Fin g)
    (hcard : ∀ i : Fin g, (Finset.univ.filter fun k ↦ grp k = i).card ≤ U)
    {F : Type*} [Semiring F] (A : Fin K → Matrix (Fin L') (Fin b) F) :
    Fin g → (Fin b → F) → (Fin (min (U * L') b) → F) :=
  (exists_group_delivery grp hcard A).choose

private noncomputable def groupRec {K g b L' U : ℕ} (grp : Fin K → Fin g)
    (hcard : ∀ i : Fin g, (Finset.univ.filter fun k ↦ grp k = i).card ≤ U)
    {F : Type*} [Semiring F] (A : Fin K → Matrix (Fin L') (Fin b) F) :
    Fin K → (Fin (min (U * L') b) → F) → (Fin L' → F) :=
  (exists_group_delivery grp hcard A).choose_spec.choose

private lemma groupRec_groupPkt {K g b L' U : ℕ} (grp : Fin K → Fin g)
    (hcard : ∀ i : Fin g, (Finset.univ.filter fun k ↦ grp k = i).card ≤ U)
    {F : Type*} [Semiring F] (A : Fin K → Matrix (Fin L') (Fin b) F)
    (k : Fin K) (u : Fin b → F) :
    groupRec grp hcard A k (groupPkt grp hcard A (grp k) u) = (A k).mulVec u :=
  (exists_group_delivery grp hcard A).choose_spec.choose_spec k u

private noncomputable def groupBlockDelivery {K g b L' U : ℕ} (hg : 1 ≤ g)
    (grp : Fin K → Fin g)
    (hcard : ∀ i : Fin g, (Finset.univ.filter fun k ↦ grp k = i).card ≤ U)
    {F : Type*} [Ring F] (A : Fin K → Matrix (Fin L') (Fin b) F)
    (k : Fin K) (known : ∀ j : Fin g, j ≠ grp k → (Fin b → F))
    (X : Fin (min (U * L') b) → F) : Fin L' → F :=
  let cachedPkts := ∑ x : Fin (g - 1),
    let j := skipEquiv hg (grp k) x
    groupPkt grp hcard A j.1 (known j.1 j.2)
  groupRec grp hcard A k (X - cachedPkts)

private lemma groupBlockDelivery_correct {K g b L' U : ℕ} (hg : 1 ≤ g)
    (grp : Fin K → Fin g)
    (hcard : ∀ i : Fin g, (Finset.univ.filter fun k ↦ grp k = i).card ≤ U)
    {F : Type*} [Ring F] (A : Fin K → Matrix (Fin L') (Fin b) F)
    (v : Fin g → (Fin b → F)) (k : Fin K)
    (known : ∀ j : Fin g, j ≠ grp k → (Fin b → F))
    (hknown : ∀ j (hj : j ≠ grp k), known j hj = v j) :
    groupBlockDelivery hg grp hcard A k known (∑ i : Fin g, groupPkt grp hcard A i (v i)) =
      (A k).mulVec (v (grp k)) := by
  dsimp only [groupBlockDelivery]
  have hsum : (∑ i : Fin g, groupPkt grp hcard A i (v i)) =
      groupPkt grp hcard A (grp k) (v (grp k)) +
        ∑ x : Fin (g - 1), groupPkt grp hcard A (skipEquiv hg (grp k) x).1
          (known (skipEquiv hg (grp k) x).1 (skipEquiv hg (grp k) x).2) := by
    rw [sum_fin_eq_add_skipEquiv hg (grp k) (fun i ↦ groupPkt grp hcard A i (v i))]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hknown _ (skipEquiv hg (grp k) x).2]
  rw [hsum, add_sub_cancel_right]
  exact groupRec_groupPkt grp hcard A k (v (grp k))

/-- Corner-point achievable scheme (eqs. `(27)` and `(30)`, Appendix A): for `1 ≤ g`, partitioning
a library of length `g * b` into `g` blocks of size `b` and grouping users modulo `g` yields an
uncoded protocol with cache size `(g - 1) * b` and downlink load `min (⌈K / g⌉ * L) b` over any
ring `F`. -/
theorem corner_point_achievable {K g b L : ℕ} (hg : 1 ≤ g) {F : Type*} [Ring F] :
    IsUncodedAchievable K (g * b) L ((g - 1) * b) (min (ceilDiv K g * L) b) F := by
  classical
  let eF : Fin g × Fin b ≃ Fin (g * b) := finProdFinEquiv
  let eM : Fin (g - 1) × Fin b ≃ Fin ((g - 1) * b) := finProdFinEquiv
  let grp : Fin K → Fin g := fun k ↦ ⟨(k : ℕ) % g, Nat.mod_lt _ hg⟩
  have hcard : ∀ i : Fin g, (Finset.univ.filter fun k ↦ grp k = i).card ≤ ceilDiv K g := by
    intro i
    have hfilt : (Finset.univ.filter fun k : Fin K ↦ grp k = i) =
        Finset.univ.filter fun k : Fin K ↦ (k : ℕ) % g = (i : ℕ) := by
      ext k
      simp [grp, Fin.ext_iff]
    rw [hfilt]
    exact groupSize_le_ceilDiv hg i
  let subVec : (Fin (g * b) → F) → Fin g → (Fin b → F) := fun w i r ↦ w (eF (i, r))
  let subMat : Matrix (Fin L) (Fin (g * b)) F → Fin g → Matrix (Fin L) (Fin b) F :=
    fun M i ↦ Matrix.of fun l r ↦ M l (eF (i, r))
  let A : (Fin K → Matrix (Fin L) (Fin (g * b)) F) → Fin K → Matrix (Fin L) (Fin b) F :=
    fun D k ↦ subMat (D k) (grp k)
  let idx : Fin K → Fin ((g - 1) * b) → Fin (g * b) := fun k m ↦
    let p := eM.symm m
    eF ((skipEquiv hg (grp k) p.1).1, p.2)
  let readBlock : ∀ k : Fin K, (Fin ((g - 1) * b) → F) → ∀ j : Fin g, j ≠ grp k → (Fin b → F) :=
    fun k z j hj r ↦ z (eM ((skipEquiv hg (grp k)).symm ⟨j, hj⟩, r))
  refine ⟨{
    place := fun k w m ↦ w (idx k m)
    encode := fun D w ↦ ∑ i : Fin g, groupPkt grp hcard (A D) i (subVec w i)
    decode := fun k D z x ↦
      groupBlockDelivery hg grp hcard (A D) k (readBlock k z) x +
        ∑ t : Fin (g - 1),
          let j := skipEquiv hg (grp k) t
          (subMat (D k) j.1).mulVec (readBlock k z j.1 j.2)
  }, ⟨idx, fun _ _ _ ↦ rfl⟩, ?_⟩
  intro D w k
  have hknown : ∀ j (hj : j ≠ grp k), readBlock k (fun m ↦ w (idx k m)) j hj = subVec w j := by
    intro j hj
    ext r
    simp [readBlock, idx, subVec]
  have hmiss : groupBlockDelivery hg grp hcard (A D) k
      (readBlock k (fun m ↦ w (idx k m)))
      (∑ i : Fin g, groupPkt grp hcard (A D) i (subVec w i)) =
      (subMat (D k) (grp k)).mulVec (subVec w (grp k)) :=
    groupBlockDelivery_correct hg grp hcard (A D) (subVec w) k _ hknown
  dsimp only
  rw [hmiss]
  have hcached : (∑ t : Fin (g - 1),
      (subMat (D k) (skipEquiv hg (grp k) t).1).mulVec
        (readBlock k (fun m ↦ w (idx k m)) (skipEquiv hg (grp k) t).1
          (skipEquiv hg (grp k) t).2)) =
      ∑ t : Fin (g - 1),
        (subMat (D k) (skipEquiv hg (grp k) t).1).mulVec
          (subVec w (skipEquiv hg (grp k) t).1) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hknown _ (skipEquiv hg (grp k) t).2]
  rw [hcached, ← sum_fin_eq_add_skipEquiv hg (grp k)
    (fun i ↦ (subMat (D k) i).mulVec (subVec w i))]
  ext l
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, subMat, subVec, Matrix.of_apply]
  rw [← Equiv.sum_comp eF, Fintype.sum_prod_type]

/-- Arbitrary-length variant of `corner_point_achievable`: splitting `F_len = g * (F_len / g) +
F_len % g` and storing the `F_len % g` remainder symbols in every cache achieves load
`min (⌈K / g⌉ * L) (F_len / g)` with cache size `(g - 1) * (F_len / g) + F_len % g`. -/
theorem corner_point_rem_achievable {K F_len g L : ℕ} (hg : 1 ≤ g) {F : Type*} [Ring F] :
    IsUncodedAchievable K F_len L ((g - 1) * (F_len / g) + F_len % g)
      (min (ceilDiv K g * L) (F_len / g)) F := by
  have h1 : IsUncodedAchievable K (g * (F_len / g)) L ((g - 1) * (F_len / g))
      (min (ceilDiv K g * L) (F_len / g)) F := corner_point_achievable hg
  have h2 : IsUncodedAchievable K (F_len % g) L (F_len % g) (F_len % g - F_len % g) F :=
    baseline_achievable_all_symbols le_rfl
  rw [Nat.sub_self] at h2
  have hcomb := isUncodedAchievable_add h1 h2
  have hdiv : g * (F_len / g) + F_len % g = F_len := Nat.div_add_mod F_len g
  rwa [hdiv, add_zero] at hcomb

end CornerPoint

section Case1AndCase2

/-- Case 1, subcase `ρ₁` (Appendix A, lines 1302–1353): for `1 ≤ g` and library split
`F_len = g * b₁ + (g + 1) * b₂`, cache size `M = (g - 1) * b₁ + g * b₂` achieves downlink load
`R₁ = b₁ + min (⌈K / (g + 1)⌉ * L) b₂` over any ring `F`. -/
theorem case1_rho1_achievable {K g b₁ b₂ L : ℕ} (hg : 1 ≤ g) {F : Type*} [Ring F] :
    IsUncodedAchievable K (g * b₁ + (g + 1) * b₂) L ((g - 1) * b₁ + g * b₂)
      (b₁ + min (ceilDiv K (g + 1) * L) b₂) F := by
  have h1 : IsUncodedAchievable K (g * b₁) L ((g - 1) * b₁) b₁ F :=
    isUncodedAchievable_mono_load (Nat.min_le_right _ _) (corner_point_achievable hg)
  have h2 : IsUncodedAchievable K ((g + 1) * b₂) L (g * b₂)
      (min (ceilDiv K (g + 1) * L) b₂) F := by
    simpa [Nat.succ_sub_one] using corner_point_achievable (K := K) (b := b₂) (L := L)
      (by omega : 1 ≤ g + 1) (F := F)
  exact isUncodedAchievable_add h1 h2

private lemma mem_case1_ge_bound {g b₁ b₂ : ℕ} (hg : 1 ≤ g) :
    let F_len := g * b₁ + (g + 1) * b₂
    (g - 1) * (F_len / g) + F_len % g ≤ (g - 1) * b₁ + g * b₂ := by
  intro F_len
  let q := F_len / g
  let r := F_len % g
  let M₀ := (g - 1) * q + r
  let M := (g - 1) * b₁ + g * b₂
  change M₀ ≤ M
  have hr_lt : r < g := Nat.mod_lt F_len hg
  have hdiv : g * q + r = F_len := Nat.div_add_mod F_len g
  have hgM₀ : g * M₀ = (g - 1) * F_len + r := by
    have hmul : g * M₀ = g * ((g - 1) * q + r) := rfl
    have hstep : g * ((g - 1) * q + r) = (g - 1) * (g * q + r) + r := by
      have hg1 : 1 ≤ g := hg
      zify [hg1]
      ring
    rw [hmul, hstep, hdiv]
  have hgM : g * M = (g - 1) * F_len + b₂ := by
    have hstep : g * ((g - 1) * b₁ + g * b₂) =
        (g - 1) * (g * b₁ + (g + 1) * b₂) + b₂ := by
      zify [hg]
      ring
    exact hstep
  by_contra hnot
  have hlt : M + 1 ≤ M₀ := Nat.lt_of_not_ge hnot
  have hmul_le : g * M + g ≤ g * M₀ := by
    calc
      g * M + g = g * (M + 1) := by ring
      _ ≤ g * M₀ := Nat.mul_le_mul_left g hlt
  omega

/-- Case 1, subcase `α / g ≥ ⌈K / g⌉ * λ` (Appendix A, lines 1231–1240): when
`⌈K / g⌉ * L ≤ b₁`, cache size `M = (g - 1) * b₁ + g * b₂` on `F_len = g * b₁ + (g + 1) * b₂`
achieves downlink load `⌈K / g⌉ * L` over any ring `F`. -/
theorem case1_ge_achievable {K g b₁ b₂ L : ℕ} (hg : 1 ≤ g)
    (hle : ceilDiv K g * L ≤ b₁) {F : Type*} [Ring F] :
    IsUncodedAchievable K (g * b₁ + (g + 1) * b₂) L ((g - 1) * b₁ + g * b₂)
      (ceilDiv K g * L) F := by
  let F_len := g * b₁ + (g + 1) * b₂
  let M := (g - 1) * b₁ + g * b₂
  change IsUncodedAchievable K F_len L M (ceilDiv K g * L) F
  have hq : b₁ ≤ F_len / g := by
    have hle_F : g * b₁ ≤ F_len := Nat.le_add_right _ _
    have hdiv_le : (g * b₁) / g ≤ F_len / g := Nat.div_le_div_right hle_F
    rwa [Nat.mul_div_right _ hg] at hdiv_le
  have hmin : min (ceilDiv K g * L) (F_len / g) = ceilDiv K g * L :=
    min_eq_left (le_trans hle hq)
  have hbase : IsUncodedAchievable K F_len L ((g - 1) * (F_len / g) + F_len % g)
      (ceilDiv K g * L) F := by
    have hrem := corner_point_rem_achievable (K := K) (F_len := F_len) (L := L) hg (F := F)
    rwa [hmin] at hrem
  rcases Nat.eq_zero_or_pos F_len with hF0 | hFpos
  · have hb1 : b₁ = 0 := by
      have : g * b₁ = 0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
    have hb2 : b₂ = 0 := by
      have : (g + 1) * b₂ = 0 := by omega
      exact (Nat.mul_eq_zero.mp this).resolve_left (by omega)
    have hM0 : M = 0 := by simp [M, hb1, hb2]
    have hM0' : (g - 1) * (F_len / g) + F_len % g = M := by simp [hF0, hM0]
    rwa [hM0'] at hbase
  · exact isUncodedAchievable_mono_mem (mem_case1_ge_bound hg) hFpos hbase

/-- Case 2 (Appendix A, lines 1450–1461): for `F_len = K * b₁ + b₂`, cache size
`M = (K - 1) * b₁ + b₂` achieves downlink load `min b₁ L` over any ring `F`. -/
theorem case2_achievable {K b₁ b₂ L : ℕ} {F : Type*} [Ring F] :
    IsUncodedAchievable K (K * b₁ + b₂) L ((K - 1) * b₁ + b₂) (min b₁ L) F := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · refine ⟨{
      place := fun k ↦ Fin.elim0 k
      encode := fun _ _ _ ↦ 0
      decode := fun k ↦ Fin.elim0 k
    }, ⟨fun k ↦ Fin.elim0 k, fun k ↦ Fin.elim0 k⟩, fun _ _ k ↦ Fin.elim0 k⟩
  · have h1 : IsUncodedAchievable K (K * b₁) L ((K - 1) * b₁) (min (ceilDiv K K * L) b₁) F :=
      corner_point_achievable hK
    have hcd : ceilDiv K K = 1 := by
      rw [ceilDiv_def]
      simp only [Nat.pos_iff_ne_zero.mp hK, ↓reduceIte]
      have h1 : K + K - 1 = (K - 1) + 1 * K := by omega
      rw [h1, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt (by omega), zero_add]
    rw [hcd, one_mul, min_comm] at h1
    have h2 : IsUncodedAchievable K b₂ L b₂ (b₂ - b₂) F :=
      baseline_achievable_all_symbols le_rfl
    rw [Nat.sub_self] at h2
    have hcomb := isUncodedAchievable_add h1 h2
    rwa [add_zero] at hcomb

private lemma mulVec_split_case1 {g b₁ b₂ L : ℕ} {F : Type*} [Semiring F]
    (eF : Fin (g * b₁) ⊕ Fin ((g + 1) * b₂) ≃ Fin (g * b₁ + (g + 1) * b₂))
    (eF₁ : Fin g × Fin b₁ ≃ Fin (g * b₁))
    (eF₂ : Fin (g + 1) × Fin b₂ ≃ Fin ((g + 1) * b₂))
    (Dk : Matrix (Fin L) (Fin (g * b₁ + (g + 1) * b₂)) F)
    (w : Fin (g * b₁ + (g + 1) * b₂) → F) :
    Dk.mulVec w =
      (∑ i : Fin g, (Matrix.of fun l r ↦ Dk l (eF (Sum.inl (eF₁ (i, r))))).mulVec
        (fun r ↦ w (eF (Sum.inl (eF₁ (i, r)))))) +
      (∑ j : Fin (g + 1), (Matrix.of fun l r ↦ Dk l (eF (Sum.inr (eF₂ (j, r))))).mulVec
        (fun r ↦ w (eF (Sum.inr (eF₂ (j, r)))))) := by
  ext l
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [← Equiv.sum_comp eF, Fintype.sum_sum_type, ← Equiv.sum_comp eF₁, ← Equiv.sum_comp eF₂,
    Fintype.sum_prod_type, Fintype.sum_prod_type]

/-- Case 1, subcase `ρ₂` (Appendix A, lines 1359–1441): for `1 ≤ g` and library split
`F_len = g * b₁ + (g + 1) * b₂`, cache size `M = (g - 1) * b₁ + g * b₂` achieves downlink load
`R₂ = ⌈K / g⌉ * min b₁ L + min (⌈K / (g + 1)⌉ * (L - b₁)) b₂` over any field `F`. -/
theorem case1_rho2_achievable {K g b₁ b₂ L : ℕ} (hg : 1 ≤ g) {F : Type*} [Field F] :
    IsUncodedAchievable K (g * b₁ + (g + 1) * b₂) L ((g - 1) * b₁ + g * b₂)
      (ceilDiv K g * min b₁ L + min (ceilDiv K (g + 1) * (L - b₁)) b₂) F := by
  classical
  let F_len := g * b₁ + (g + 1) * b₂
  let M := (g - 1) * b₁ + g * b₂
  let L₁ := min b₁ L
  let L₂ := L - b₁
  let R₁ := ceilDiv K g * L₁
  let R₂ := min (ceilDiv K (g + 1) * L₂) b₂
  let eF : Fin (g * b₁) ⊕ Fin ((g + 1) * b₂) ≃ Fin F_len := finSumFinEquiv
  let eF₁ : Fin g × Fin b₁ ≃ Fin (g * b₁) := finProdFinEquiv
  let eF₂ : Fin (g + 1) × Fin b₂ ≃ Fin ((g + 1) * b₂) := finProdFinEquiv
  let eM : Fin ((g - 1) * b₁) ⊕ Fin (g * b₂) ≃ Fin M := finSumFinEquiv
  let eM₁ : Fin (g - 1) × Fin b₁ ≃ Fin ((g - 1) * b₁) := finProdFinEquiv
  let eM₂ : Fin g × Fin b₂ ≃ Fin (g * b₂) := finProdFinEquiv
  have hL : L₁ + L₂ = L := by dsimp [L₁, L₂]; omega
  let eL : Fin L₁ ⊕ Fin L₂ ≃ Fin L := finSumFinEquiv.trans (finCongr hL)
  let eR : Fin R₁ ⊕ Fin R₂ ≃ Fin (R₁ + R₂) := finSumFinEquiv
  let eR₁ : Fin (ceilDiv K g) × Fin L₁ ≃ Fin R₁ := finProdFinEquiv
  let grp₁ : Fin K → Fin g := fun k ↦ ⟨(k : ℕ) % g, Nat.mod_lt _ hg⟩
  let grp₂ : Fin K → Fin (g + 1) := fun k ↦ ⟨(k : ℕ) % (g + 1), Nat.mod_lt _ (Nat.succ_pos g)⟩
  have hcard₂ : ∀ j : Fin (g + 1), (Finset.univ.filter fun k ↦ grp₂ k = j).card ≤
      ceilDiv K (g + 1) := by
    intro j
    have hfilt : (Finset.univ.filter fun k : Fin K ↦ grp₂ k = j) =
        Finset.univ.filter fun k : Fin K ↦ (k : ℕ) % (g + 1) = (j : ℕ) := by
      ext k; simp [grp₂, Fin.ext_iff]
    rw [hfilt]
    exact groupSize_le_ceilDiv (by omega : 1 ≤ g + 1) j
  let w₁ : (Fin F_len → F) → Fin g → (Fin b₁ → F) := fun w i r ↦ w (eF (Sum.inl (eF₁ (i, r))))
  let w₂ : (Fin F_len → F) → Fin (g + 1) → (Fin b₂ → F) :=
    fun w j r ↦ w (eF (Sum.inr (eF₂ (j, r))))
  let D₁ : Matrix (Fin L) (Fin F_len) F → Fin g → Matrix (Fin L) (Fin b₁) F :=
    fun Dk i ↦ Matrix.of fun l r ↦ Dk l (eF (Sum.inl (eF₁ (i, r))))
  let D₂ : Matrix (Fin L) (Fin F_len) F → Fin (g + 1) → Matrix (Fin L) (Fin b₂) F :=
    fun Dk j ↦ Matrix.of fun l r ↦ Dk l (eF (Sum.inr (eF₂ (j, r))))
  let hT_ex : ∀ (D : Fin K → Matrix (Fin L) (Fin F_len) F) (k : Fin K),
      ∃ T : Matrix (Fin L) (Fin L) F, IsUnit T.det ∧
        (∀ i : Fin L, b₁ ≤ (i : ℕ) → ∀ r : Fin b₁, (T * D₁ (D k) (grp₁ k)) i r = 0) ∧
        (∀ v : Fin L → F, T⁻¹.mulVec (T.mulVec v) = v) :=
    fun D k ↦ exists_invertible_elim_left_block (D₁ (D k) (grp₁ k))
  let Tmat : (Fin K → Matrix (Fin L) (Fin F_len) F) → Fin K → Matrix (Fin L) (Fin L) F :=
    fun D k ↦ (hT_ex D k).choose
  have hT_zero : ∀ D k (i : Fin L), b₁ ≤ (i : ℕ) → ∀ r : Fin b₁,
      (Tmat D k * D₁ (D k) (grp₁ k)) i r = 0 :=
    fun D k ↦ (hT_ex D k).choose_spec.2.1
  have hT_inv : ∀ D k (v : Fin L → F), (Tmat D k)⁻¹.mulVec ((Tmat D k).mulVec v) = v :=
    fun D k ↦ (hT_ex D k).choose_spec.2.2
  let topVec : (Fin K → Matrix (Fin L) (Fin F_len) F) → Fin K →
      (Fin b₁ → F) → (Fin b₂ → F) → (Fin L₁ → F) := fun D k v₁ v₂ r ↦
    ((Tmat D k).mulVec ((D₁ (D k) (grp₁ k)).mulVec v₁ +
      (D₂ (D k) (grp₂ k)).mulVec v₂)) (eL (Sum.inl r))
  let botMat : (Fin K → Matrix (Fin L) (Fin F_len) F) → Fin K →
      Matrix (Fin L₂) (Fin b₂) F := fun D k ↦
    Matrix.of fun r c ↦ ((Tmat D k) * D₂ (D k) (grp₂ k)) (eL (Sum.inr r)) c
  let blockUsers : Fin (ceilDiv K g) → Finset (Fin K) :=
    fun q ↦ Finset.univ.filter fun k : Fin K ↦ (k : ℕ) / g = (q : ℕ)
  let idx : Fin K → Fin M → Fin F_len := fun k m ↦
    match eM.symm m with
    | Sum.inl m₁ =>
      let p := eM₁.symm m₁
      eF (Sum.inl (eF₁ ((skipEquiv hg (grp₁ k) p.1).1, p.2)))
    | Sum.inr m₂ =>
      let p := eM₂.symm m₂
      let p1 : Fin ((g + 1) - 1) := p.1
      eF (Sum.inr (eF₂ ((skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k) p1).1, p.2)))
  let readW1 : ∀ k : Fin K, (Fin M → F) → ∀ i : Fin g, i ≠ grp₁ k → (Fin b₁ → F) :=
    fun k z i hi r ↦ z (eM (Sum.inl (eM₁ ((skipEquiv hg (grp₁ k)).symm ⟨i, hi⟩, r))))
  let readW2 : ∀ k : Fin K, (Fin M → F) → ∀ j : Fin (g + 1), j ≠ grp₂ k → (Fin b₂ → F) :=
    fun k z j hj r ↦
      let t : Fin g := (skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k)).symm ⟨j, hj⟩
      z (eM (Sum.inr (eM₂ (t, r))))
  refine ⟨{
    place := fun k w m ↦ w (idx k m)
    encode := fun D w r ↦
      match eR.symm r with
      | Sum.inl r₁ =>
        let p := eR₁.symm r₁
        (∑ k ∈ blockUsers p.1, topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) p.2
      | Sum.inr r₂ =>
        (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) r₂
    decode := fun k₀ D z x ↦
      let q₀ : Fin (ceilDiv K g) := ⟨(k₀ : ℕ) / g, div_lt_ceilDiv k₀.isLt hg⟩
      let x₁ : Fin L₁ → F := fun r ↦ x (eR (Sum.inl (eR₁ (q₀, r))))
      let x₂ : Fin R₂ → F := fun r ↦ x (eR (Sum.inr r))
      let peerSum : Fin L₁ → F := ∑ k ∈ (blockUsers q₀).erase k₀,
        if h : grp₁ k ≠ grp₁ k₀ ∧ grp₂ k ≠ grp₂ k₀ then
          topVec D k (readW1 k₀ z (grp₁ k) h.1) (readW2 k₀ z (grp₂ k) h.2)
        else 0
      let decTop : Fin L₁ → F := x₁ - peerSum
      let decBot : Fin L₂ → F :=
        groupBlockDelivery (by omega : 1 ≤ g + 1) grp₂ hcard₂ (botMat D) k₀ (readW2 k₀ z) x₂
      let bPrime : Fin L → F := fun l ↦
        match eL.symm l with
        | Sum.inl r => decTop r
        | Sum.inr r => decBot r
      let B_k₀ := (Tmat D k₀)⁻¹.mulVec bPrime
      let cached1 : Fin L → F := ∑ t : Fin (g - 1),
        let j := skipEquiv hg (grp₁ k₀) t
        (D₁ (D k₀) j.1).mulVec (readW1 k₀ z j.1 j.2)
      let cached2 : Fin L → F := ∑ t : Fin g,
        let j := skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k₀) t
        (D₂ (D k₀) j.1).mulVec (readW2 k₀ z j.1 j.2)
      B_k₀ + cached1 + cached2
  }, ⟨idx, fun _ _ _ ↦ rfl⟩, ?_⟩
  intro D w k₀
  have hread1 : ∀ i (hi : i ≠ grp₁ k₀), readW1 k₀ (fun m ↦ w (idx k₀ m)) i hi = w₁ w i := by
    intro i hi; ext r; simp [readW1, idx, w₁]
  have hread2 : ∀ j (hj : j ≠ grp₂ k₀), readW2 k₀ (fun m ↦ w (idx k₀ m)) j hj = w₂ w j := by
    intro j hj; ext r; simp [readW2, idx, w₂]
  let q₀ : Fin (ceilDiv K g) := ⟨(k₀ : ℕ) / g, div_lt_ceilDiv k₀.isLt hg⟩
  have hk₀_mem : k₀ ∈ blockUsers q₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, rfl⟩
  have hx1_eq : (fun r : Fin L₁ ↦
      (match eR.symm (eR (Sum.inl (eR₁ (q₀, r)))) with
      | Sum.inl r₁ =>
        (∑ k ∈ blockUsers (eR₁.symm r₁).1,
          topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) (eR₁.symm r₁).2
      | Sum.inr r₂ => (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) r₂)) =
      ∑ k ∈ blockUsers q₀, topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k)) := by
    ext r; simp
  have hpeer_eq : (∑ k ∈ (blockUsers q₀).erase k₀,
      if h : grp₁ k ≠ grp₁ k₀ ∧ grp₂ k ≠ grp₂ k₀ then
        topVec D k (readW1 k₀ (fun m ↦ w (idx k₀ m)) (grp₁ k) h.1)
          (readW2 k₀ (fun m ↦ w (idx k₀ m)) (grp₂ k) h.2)
      else 0) =
      ∑ k ∈ (blockUsers q₀).erase k₀, topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : k ≠ k₀ := Finset.ne_of_mem_erase hk
    have hk_div : (k : ℕ) / g = (k₀ : ℕ) / g := (Finset.mem_filter.mp
      (Finset.mem_of_mem_erase hk)).2
    have hmod_ne := div_eq_imp_mod_ne hg hk_div (Fin.val_ne_of_ne hk_ne)
    have hpair : grp₁ k ≠ grp₁ k₀ ∧ grp₂ k ≠ grp₂ k₀ :=
      ⟨fun h ↦ hmod_ne.1 (congrArg Fin.val h), fun h ↦ hmod_ne.2 (congrArg Fin.val h)⟩
    rw [dite_eq_left hpair, hread1 _ hpair.1, hread2 _ hpair.2]
  have htop_eq : (∑ k ∈ blockUsers q₀, topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) -
      (∑ k ∈ (blockUsers q₀).erase k₀, topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) =
      topVec D k₀ (w₁ w (grp₁ k₀)) (w₂ w (grp₂ k₀)) := by
    rw [← Finset.add_sum_erase (blockUsers q₀)
      (fun k ↦ topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) hk₀_mem]
    exact add_sub_cancel_right _ _
  have hx2_eq : (fun r₂ : Fin R₂ ↦
      (match eR.symm (eR (Sum.inr r₂)) with
      | Sum.inl r₁ =>
        (∑ k ∈ blockUsers (eR₁.symm r₁).1,
          topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) (eR₁.symm r₁).2
      | Sum.inr r₂' => (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) r₂')) =
      ∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j) := by
    ext r₂; simp
  have hbot_eq : groupBlockDelivery (by omega : 1 ≤ g + 1) grp₂ hcard₂ (botMat D) k₀
      (readW2 k₀ (fun m ↦ w (idx k₀ m)))
      (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) =
      (botMat D k₀).mulVec (w₂ w (grp₂ k₀)) :=
    groupBlockDelivery_correct (by omega : 1 ≤ g + 1) grp₂ hcard₂ (botMat D) (w₂ w) k₀
      _ hread2
  have hbPrime_eq : (fun l : Fin L ↦
      match eL.symm l with
      | Sum.inl r => topVec D k₀ (w₁ w (grp₁ k₀)) (w₂ w (grp₂ k₀)) r
      | Sum.inr r => (botMat D k₀).mulVec (w₂ w (grp₂ k₀)) r) =
      (Tmat D k₀).mulVec ((D₁ (D k₀) (grp₁ k₀)).mulVec (w₁ w (grp₁ k₀)) +
        (D₂ (D k₀) (grp₂ k₀)).mulVec (w₂ w (grp₂ k₀))) := by
    ext l
    obtain ⟨s, rfl⟩ := eL.surjective l
    rw [Equiv.symm_apply_apply]
    cases s with
    | inl r => rfl
    | inr r =>
      have hi : b₁ ≤ (eL (Sum.inr r) : ℕ) := by
        have hr : (r : ℕ) < L - b₁ := r.isLt
        have hval : (eL (Sum.inr r) : ℕ) = L₁ + (r : ℕ) := by simp [eL]
        have hL1 : L₁ = b₁ := min_eq_left (by omega)
        omega
      rw [elim_left_block_sum_eq_right (hT_zero D k₀) (w₁ w (grp₁ k₀)) (w₂ w (grp₂ k₀)) hi]
      rfl
  have hB_eq : (Tmat D k₀)⁻¹.mulVec ((Tmat D k₀).mulVec
      ((D₁ (D k₀) (grp₁ k₀)).mulVec (w₁ w (grp₁ k₀)) +
        (D₂ (D k₀) (grp₂ k₀)).mulVec (w₂ w (grp₂ k₀)))) =
      (D₁ (D k₀) (grp₁ k₀)).mulVec (w₁ w (grp₁ k₀)) +
        (D₂ (D k₀) (grp₂ k₀)).mulVec (w₂ w (grp₂ k₀)) :=
    hT_inv D k₀ _
  have hcached1 : (∑ t : Fin (g - 1),
      (D₁ (D k₀) (skipEquiv hg (grp₁ k₀) t).1).mulVec
        (readW1 k₀ (fun m ↦ w (idx k₀ m)) (skipEquiv hg (grp₁ k₀) t).1
          (skipEquiv hg (grp₁ k₀) t).2)) =
      ∑ t : Fin (g - 1),
        (D₁ (D k₀) (skipEquiv hg (grp₁ k₀) t).1).mulVec
          (w₁ w (skipEquiv hg (grp₁ k₀) t).1) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hread1 _ (skipEquiv hg (grp₁ k₀) t).2]
  have hcached2 : (∑ t : Fin g,
      (D₂ (D k₀) (skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k₀) t).1).mulVec
        (readW2 k₀ (fun m ↦ w (idx k₀ m))
          (skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k₀) t).1
          (skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k₀) t).2)) =
      ∑ t : Fin g,
        (D₂ (D k₀) (skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k₀) t).1).mulVec
          (w₂ w (skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k₀) t).1) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hread2 _ (skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k₀) t).2]
  have hdec_top : (fun r : Fin L₁ ↦
      (match eR.symm (eR (Sum.inl (eR₁ (q₀, r)))) with
      | Sum.inl r₁ =>
        (∑ k ∈ blockUsers (eR₁.symm r₁).1,
          topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) (eR₁.symm r₁).2
      | Sum.inr r₂ => (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) r₂)) -
      (∑ k ∈ (blockUsers q₀).erase k₀,
        if h : grp₁ k ≠ grp₁ k₀ ∧ grp₂ k ≠ grp₂ k₀ then
          topVec D k (readW1 k₀ (fun m ↦ w (idx k₀ m)) (grp₁ k) h.1)
            (readW2 k₀ (fun m ↦ w (idx k₀ m)) (grp₂ k) h.2)
        else 0) =
      topVec D k₀ (w₁ w (grp₁ k₀)) (w₂ w (grp₂ k₀)) := by
    rw [hx1_eq, hpeer_eq, htop_eq]
  have hdec_bot : groupBlockDelivery (by omega : 1 ≤ g + 1) grp₂ hcard₂ (botMat D) k₀
      (readW2 k₀ (fun m ↦ w (idx k₀ m)))
      (fun r₂ : Fin R₂ ↦
        (match eR.symm (eR (Sum.inr r₂)) with
        | Sum.inl r₁ =>
          (∑ k ∈ blockUsers (eR₁.symm r₁).1,
            topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) (eR₁.symm r₁).2
        | Sum.inr r₂' => (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) r₂')) =
      (botMat D k₀).mulVec (w₂ w (grp₂ k₀)) := by
    rw [hx2_eq, hbot_eq]
  have hL_eq : (fun l : Fin L ↦
      match eL.symm l with
      | Sum.inl r =>
        ((fun r' : Fin L₁ ↦
            (match eR.symm (eR (Sum.inl (eR₁ (q₀, r')))) with
            | Sum.inl r₁ =>
              (∑ k ∈ blockUsers (eR₁.symm r₁).1,
                topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) (eR₁.symm r₁).2
            | Sum.inr r₂ =>
              (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) r₂)) -
          (∑ k ∈ (blockUsers q₀).erase k₀,
            if h : grp₁ k ≠ grp₁ k₀ ∧ grp₂ k ≠ grp₂ k₀ then
              topVec D k (readW1 k₀ (fun m ↦ w (idx k₀ m)) (grp₁ k) h.1)
                (readW2 k₀ (fun m ↦ w (idx k₀ m)) (grp₂ k) h.2)
            else 0)) r
      | Sum.inr r =>
        groupBlockDelivery (by omega : 1 ≤ g + 1) grp₂ hcard₂ (botMat D) k₀
          (readW2 k₀ (fun m ↦ w (idx k₀ m)))
          (fun r₂ : Fin R₂ ↦
            (match eR.symm (eR (Sum.inr r₂)) with
            | Sum.inl r₁ =>
              (∑ k ∈ blockUsers (eR₁.symm r₁).1,
                topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) (eR₁.symm r₁).2
            | Sum.inr r₂' =>
              (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) r₂')) r) =
      (Tmat D k₀).mulVec ((D₁ (D k₀) (grp₁ k₀)).mulVec (w₁ w (grp₁ k₀)) +
        (D₂ (D k₀) (grp₂ k₀)).mulVec (w₂ w (grp₂ k₀))) := by
    rw [← hbPrime_eq]
    ext l
    cases eL.symm l with
    | inl r => exact congr_fun hdec_top r
    | inr r => exact congr_fun hdec_bot r
  dsimp only
  have hstep1 : ((Tmat D k₀)⁻¹.mulVec fun l : Fin L ↦
      match eL.symm l with
      | Sum.inl r =>
        ((fun r' : Fin L₁ ↦
            (match eR.symm (eR (Sum.inl (eR₁ (q₀, r')))) with
            | Sum.inl r₁ =>
              (∑ k ∈ blockUsers (eR₁.symm r₁).1,
                topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) (eR₁.symm r₁).2
            | Sum.inr r₂ =>
              (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) r₂)) -
          (∑ k ∈ (blockUsers q₀).erase k₀,
            if h : grp₁ k ≠ grp₁ k₀ ∧ grp₂ k ≠ grp₂ k₀ then
              topVec D k (readW1 k₀ (fun m ↦ w (idx k₀ m)) (grp₁ k) h.1)
                (readW2 k₀ (fun m ↦ w (idx k₀ m)) (grp₂ k) h.2)
            else 0)) r
      | Sum.inr r =>
        groupBlockDelivery (by omega : 1 ≤ g + 1) grp₂ hcard₂ (botMat D) k₀
          (readW2 k₀ (fun m ↦ w (idx k₀ m)))
          (fun r₂ : Fin R₂ ↦
            (match eR.symm (eR (Sum.inr r₂)) with
            | Sum.inl r₁ =>
              (∑ k ∈ blockUsers (eR₁.symm r₁).1,
                topVec D k (w₁ w (grp₁ k)) (w₂ w (grp₂ k))) (eR₁.symm r₁).2
            | Sum.inr r₂' =>
              (∑ j : Fin (g + 1), groupPkt grp₂ hcard₂ (botMat D) j (w₂ w j)) r₂')) r) =
      (D₁ (D k₀) (grp₁ k₀)).mulVec (w₁ w (grp₁ k₀)) +
        (D₂ (D k₀) (grp₂ k₀)).mulVec (w₂ w (grp₂ k₀)) := by
    rw [hL_eq, hB_eq]
  rw [hstep1]
  rw [hcached1, hcached2]
  rw [mulVec_split_case1 eF eF₁ eF₂ (D k₀) w]
  rw [sum_fin_eq_add_skipEquiv hg (grp₁ k₀) (fun i ↦ (D₁ (D k₀) i).mulVec (w₁ w i))]
  rw [sum_fin_eq_add_skipEquiv (by omega : 1 ≤ g + 1) (grp₂ k₀)
    (fun j ↦ (D₂ (D k₀) j).mulVec (w₂ w j))]
  ext l
  simp only [Pi.add_apply, Finset.sum_apply]
  abel

end Case1AndCase2

end Papers.arxiv_2012_14394
