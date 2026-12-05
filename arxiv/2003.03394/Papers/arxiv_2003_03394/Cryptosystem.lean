module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ikram Ullah, Umar Hayat, Miguel D.
   Bustamante, "Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads",
   arXiv:2003.03394 (v1), https://arxiv.org/abs/2003.03394v1, DOI:
   https://doi.org/10.3390/e22040454. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2003_03394.Defs
import Mathlib.Data.List.Sort

/-!
# Total Ordering, Triad Generation, Encryption Bijection, and Complexity

Formalization of the lexicographic total order $\lesssim$ on auxiliary-parameterized quasi-resonant
wave triads, the grid-based triad generation procedure and its pre-sortedness on ascending
arithmetic progressions, the discrepancy caused by the outer-loop `break` in the printed triad
generation pseudocode, two-stage diffusion/confusion image encryption and decryption invertibility,
and the $\max\{\mathcal{O}(n_1 n_2 n_3), p^2\}$ worst-case time-complexity bound for
`arXiv:2003.03394v1` (*Image Encryption Using Elliptic Curves and Rossby/Drift Wave Triads* by
Ikram Ullah, Umar Hayat, and Miguel D. Bustamante).

## Main declarations

- `Papers.arxiv_2003_03394.triadLe_refl`, `triadLe_antisymm`, `triadLe_trans`, `triadLe_total`,
  `instLinearOrderParameterizedTriad`: reflexivity, antisymmetry, transitivity, totality, and the
  resulting `LinearOrder` instance on `ParameterizedTriad` (and subsets thereof).
- `Papers.arxiv_2003_03394.takeAdmissibleWithSteps`, `alg2GenerateTriads`,
  `alg2GenerateTriads_pairwise_triadLe`, `alg2GenerateTriads_fst_eq_takeAdmissible_of_arithProg`:
  repaired candidate-grid triad generation, box/detuning admissibility, sortedness, and
  pre-sortedness on strictly ascending arithmetic progressions.
- `Papers.arxiv_2003_03394.alg2LiteralTriads`,
  `alg2LiteralTriads_length_lt_target_counterexample`: printed outer-`break` variant and
  Section 4.3 counterexample showing fewer than $mn$ triads are generated.
- `Papers.arxiv_2003_03394.decryptImage_encryptImage`, `encryptImage_decryptImage`,
  `encryptImageEquiv`: invertibility of two-stage image encryption and decryption.
- `Papers.arxiv_2003_03394.schemeTotalSteps`, `schemeTotalSteps_le_six_mul_max`,
  `schemeWorstCaseSteps_isBigO`: concrete step-count bound and
  $\max\{\mathcal{O}(n_1 n_2 n_3), p^2\}$ asymptotic complexity of the encryption scheme.

## Source correspondence

- Ordering $\lesssim$ on quasi-resonant triads and total-order proof
  (`entropy-750414-english.tex:252-268`).
- Triad generation procedure (, `entropy-750414-english.tex:355-396`).
- Diffusion, confusion, and decryption equations
  (`entropy-750414-english.tex:417-424, 550-556`).
- Worst-case time complexity $\max\{\mathcal{O}(n_1 n_2 n_3), p^2\}$
  (`entropy-750414-english.tex:425-430`).

## Formalization Notes

In the printed pseudocode of  (`entropy-750414-english.tex:389`), an unconditional
`break` exits the outer loop over $(a, b)$ after scanning only the first parameter pair, yielding
at most $\#\mathcal{A}_3$ triads (`59 < 65536` for $256 \times 256$ images); see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2003_03394

/-! ### Total Lexicographic Order on Parameterized Triads -/

/-- Reflexivity of the lexicographic relation $\Delta \lesssim \Delta'$ on parameterized triads. -/
theorem triadLe_refl (Δ : ParameterizedTriad) : triadLe Δ Δ := by
  rw [triadLe_iff]
  exact Or.inr (Or.inr ⟨rfl, rfl, le_rfl⟩)

/-- Antisymmetry of $\Delta \lesssim \Delta'$ on parameterized triads, deduced from equality of
$(a, b, k_3)$ and the nearest-integer parameterization equations. -/
theorem triadLe_antisymm {Δ Δ' : ParameterizedTriad}
    (h₁ : triadLe Δ Δ') (h₂ : triadLe Δ' Δ) : Δ = Δ' := by
  rw [triadLe_iff] at h₁ h₂
  have ha : Δ.a = Δ'.a := by
    rcases h₁ with ha₁ | ⟨ha₁, _⟩ | ⟨ha₁, _, _⟩ <;>
      rcases h₂ with ha₂ | ⟨ha₂, _⟩ | ⟨ha₂, _, _⟩ <;>
      linarith
  have hb : Δ.b = Δ'.b := by
    rcases h₁ with ha₁ | ⟨_, hb₁⟩ | ⟨_, hb₁, _⟩ <;>
      rcases h₂ with ha₂ | ⟨_, hb₂⟩ | ⟨_, hb₂, _⟩ <;>
      linarith
  have hk₃ : Δ.triad.k₃ = Δ'.triad.k₃ := by
    rcases h₁ with ha₁ | ⟨_, hb₁⟩ | ⟨_, _, hk₁⟩ <;>
      rcases h₂ with ha₂ | ⟨_, hb₂⟩ | ⟨_, _, hk₂⟩ <;>
      linarith
  have hmp := (WaveTriad.matchesParams_iff Δ.a Δ.b Δ.triad).mp Δ.matchesParams
  have hmp' := (WaveTriad.matchesParams_iff Δ'.a Δ'.b Δ'.triad).mp Δ'.matchesParams
  rw [ha, hb, hk₃] at hmp
  obtain ⟨hk₁, hl₃, hl₁, hk₂, hl₂⟩ := hmp
  obtain ⟨hk₁', hl₃', hl₁', hk₂', hl₂'⟩ := hmp'
  have htriad : Δ.triad = Δ'.triad := by
    refine WaveTriad.ext (hk₁.trans hk₁'.symm) (hl₁.trans hl₁'.symm) ?_ ?_ hk₃
      (hl₃.trans hl₃'.symm)
    · rw [hk₂, hk₂', hk₁, hk₁']
    · rw [hl₂, hl₂', hl₃, hl₃', hl₁, hl₁']
  exact ParameterizedTriad.ext ha hb htriad

/-- Transitivity of the lexicographic relation $\Delta \lesssim \Delta'$ on parameterized triads. -/
theorem triadLe_trans {Δ₁ Δ₂ Δ₃ : ParameterizedTriad}
    (h₁₂ : triadLe Δ₁ Δ₂) (h₂₃ : triadLe Δ₂ Δ₃) : triadLe Δ₁ Δ₃ := by
  rw [triadLe_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with ha₁ | ⟨ha₁, hb₁⟩ | ⟨ha₁, hb₁, hk₁⟩
  · rcases h₂₃ with ha₂ | ⟨ha₂, _⟩ | ⟨ha₂, _, _⟩
    · exact Or.inl (lt_trans ha₁ ha₂)
    · exact Or.inl (ha₂ ▸ ha₁)
    · exact Or.inl (ha₂ ▸ ha₁)
  · rcases h₂₃ with ha₂ | ⟨ha₂, hb₂⟩ | ⟨ha₂, hb₂, _⟩
    · exact Or.inl (ha₁ ▸ ha₂)
    · exact Or.inr (Or.inl ⟨ha₁.trans ha₂, lt_trans hb₁ hb₂⟩)
    · exact Or.inr (Or.inl ⟨ha₁.trans ha₂, hb₂ ▸ hb₁⟩)
  · rcases h₂₃ with ha₂ | ⟨ha₂, hb₂⟩ | ⟨ha₂, hb₂, hk₂⟩
    · exact Or.inl (ha₁ ▸ ha₂)
    · exact Or.inr (Or.inl ⟨ha₁.trans ha₂, hb₁ ▸ hb₂⟩)
    · exact Or.inr (Or.inr ⟨ha₁.trans ha₂, hb₁.trans hb₂, le_trans hk₁ hk₂⟩)

/-- Totality of the lexicographic relation $\Delta \lesssim \Delta'$ on parameterized triads. -/
theorem triadLe_total (Δ Δ' : ParameterizedTriad) : triadLe Δ Δ' ∨ triadLe Δ' Δ := by
  rw [triadLe_iff, triadLe_iff]
  rcases lt_trichotomy Δ.a Δ'.a with ha | ha | ha
  · exact Or.inl (Or.inl ha)
  · rcases lt_trichotomy Δ.b Δ'.b with hb | hb | hb
    · exact Or.inl (Or.inr (Or.inl ⟨ha, hb⟩))
    · rcases le_total Δ.triad.k₃ Δ'.triad.k₃ with hk | hk
      · exact Or.inl (Or.inr (Or.inr ⟨ha, hb, hk⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ha.symm, hb.symm, hk⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨ha.symm, hb⟩))
  · exact Or.inr (Or.inl ha)

/-- Total lexicographic order $\lesssim$ on auxiliary-parameterized wave triads. -/
instance instLinearOrderParameterizedTriad : LinearOrder ParameterizedTriad where
  le := triadLe
  le_refl := triadLe_refl
  le_trans _ _ _ := triadLe_trans
  le_antisymm _ _ := triadLe_antisymm
  le_total := triadLe_total
  toDecidableLE := instDecidableRelTriadLe

@[simp]
lemma parameterizedTriad_le_iff (Δ Δ' : ParameterizedTriad) :
    Δ ≤ Δ' ↔ triadLe Δ Δ' :=
  Iff.rfl

@[simp]
lemma parameterizedTriad_lt_iff (Δ Δ' : ParameterizedTriad) :
    Δ < Δ' ↔
      Δ.a < Δ'.a ∨ (Δ.a = Δ'.a ∧ Δ.b < Δ'.b) ∨
        (Δ.a = Δ'.a ∧ Δ.b = Δ'.b ∧ Δ.triad.k₃ < Δ'.triad.k₃) := by
  rw [lt_iff_le_not_ge, parameterizedTriad_le_iff, parameterizedTriad_le_iff, triadLe_iff,
    triadLe_iff]
  constructor
  · rintro ⟨h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩, hnot⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · refine Or.inr (Or.inr ⟨h1, h2, lt_of_le_not_ge h3 ?_⟩)
      intro hk
      exact hnot (Or.inr (Or.inr ⟨h1.symm, h2.symm, hk⟩))
  · rintro (h1 | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · refine ⟨Or.inl h1, ?_⟩
      rintro (h' | ⟨h', _⟩ | ⟨h', _, _⟩) <;> linarith
    · refine ⟨Or.inr (Or.inl ⟨h1, h2⟩), ?_⟩
      rintro (h' | ⟨_, h'⟩ | ⟨_, h', _⟩) <;> linarith
    · refine ⟨Or.inr (Or.inr ⟨h1, h2, le_of_lt h3⟩), ?_⟩
      rintro (h' | ⟨_, h'⟩ | ⟨_, _, h'⟩) <;> linarith

/-- Restriction of the total lexicographic order $\lesssim$ to any subset $T$ of parameterized
triads. -/
theorem subset_triadLe_iff (T : Set ParameterizedTriad)
    (x y : { Δ : ParameterizedTriad // Δ ∈ T }) :
    x ≤ y ↔ triadLe x.1 y.1 :=
  Iff.rfl

/-! ### Candidate-Grid Triad Generation, Pre-Sortedness, and Outer-Break Discrepancy -/

/-- Scan candidate parameter triples `(a, b, k₃)` and collect up to `rem` admissible
parameterized triads together with the number of candidate evaluations performed. -/
def takeAdmissibleWithSteps (δ : ℕ) (L : ℤ) :
    ℕ → List (ℚ × ℚ × ℤ) → List ParameterizedTriad × ℕ
  | 0, _ => ([], 0)
  | _ + 1, [] => ([], 0)
  | rem + 1, (a, b, k₃) :: rest =>
    let cand := mkParameterizedTriad a b k₃
    if isAdmissibleTriad δ L cand.triad then
      let recRes := takeAdmissibleWithSteps δ L rem rest
      (cand :: recRes.1, recRes.2 + 1)
    else
      let recRes := takeAdmissibleWithSteps δ L (rem + 1) rest
      (recRes.1, recRes.2 + 1)

@[simp]
lemma takeAdmissibleWithSteps_zero (δ : ℕ) (L : ℤ) (xs : List (ℚ × ℚ × ℤ)) :
    takeAdmissibleWithSteps δ L 0 xs = ([], 0) := by
  cases xs <;> rfl

@[simp]
lemma takeAdmissibleWithSteps_nil (δ : ℕ) (L : ℤ) (rem : ℕ) :
    takeAdmissibleWithSteps δ L rem [] = ([], 0) := by
  cases rem <;> rfl

lemma takeAdmissibleWithSteps_cons (δ : ℕ) (L : ℤ) (rem : ℕ) (x : ℚ × ℚ × ℤ)
    (rest : List (ℚ × ℚ × ℤ)) :
    takeAdmissibleWithSteps δ L (rem + 1) (x :: rest) =
      let cand := mkParameterizedTriad x.1 x.2.1 x.2.2
      if isAdmissibleTriad δ L cand.triad then
        let recRes := takeAdmissibleWithSteps δ L rem rest
        (cand :: recRes.1, recRes.2 + 1)
      else
        let recRes := takeAdmissibleWithSteps δ L (rem + 1) rest
        (recRes.1, recRes.2 + 1) := by
  rcases x with ⟨a, b, k₃⟩
  rfl

private theorem takeAdmissibleWithSteps_length_le (δ : ℕ) (L : ℤ) (rem : ℕ)
    (xs : List (ℚ × ℚ × ℤ)) :
    (takeAdmissibleWithSteps δ L rem xs).1.length ≤ rem := by
  induction xs generalizing rem with
  | nil => simp
  | cons x rest ih =>
    cases rem with
    | zero => simp
    | succ r =>
      rw [takeAdmissibleWithSteps_cons]
      dsimp only
      split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih r)
      · exact ih (r + 1)

private theorem takeAdmissibleWithSteps_steps_le (δ : ℕ) (L : ℤ) (rem : ℕ)
    (xs : List (ℚ × ℚ × ℤ)) :
    (takeAdmissibleWithSteps δ L rem xs).2 ≤ xs.length := by
  induction xs generalizing rem with
  | nil => simp
  | cons x rest ih =>
    cases rem with
    | zero => simp
    | succ r =>
      rw [takeAdmissibleWithSteps_cons]
      dsimp only
      split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih r)
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih (r + 1))

private theorem takeAdmissibleWithSteps_length_le_steps (δ : ℕ) (L : ℤ) (rem : ℕ)
    (xs : List (ℚ × ℚ × ℤ)) :
    (takeAdmissibleWithSteps δ L rem xs).1.length ≤ (takeAdmissibleWithSteps δ L rem xs).2 := by
  induction xs generalizing rem with
  | nil => simp
  | cons x rest ih =>
    cases rem with
    | zero => simp
    | succ r =>
      rw [takeAdmissibleWithSteps_cons]
      dsimp only
      split_ifs
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (ih r)
      · exact Nat.le_succ_of_le (ih (r + 1))

private theorem mem_takeAdmissibleWithSteps {δ : ℕ} {L : ℤ} {rem : ℕ}
    {xs : List (ℚ × ℚ × ℤ)} {Δ : ParameterizedTriad}
    (hΔ : Δ ∈ (takeAdmissibleWithSteps δ L rem xs).1) :
    isAdmissibleTriad δ L Δ.triad = true ∧
      ∃ x ∈ xs, Δ = mkParameterizedTriad x.1 x.2.1 x.2.2 := by
  induction xs generalizing rem with
  | nil => simp at hΔ
  | cons x rest ih =>
    cases rem with
    | zero => simp at hΔ
    | succ r =>
      rw [takeAdmissibleWithSteps_cons] at hΔ
      dsimp only at hΔ
      split_ifs at hΔ with hadm
      · simp only [List.mem_cons] at hΔ
        rcases hΔ with rfl | hmem
        · exact ⟨hadm, x, List.mem_cons_self, rfl⟩
        · obtain ⟨h1, y, hy, h2⟩ := ih hmem
          exact ⟨h1, y, List.mem_cons_of_mem x hy, h2⟩
      · obtain ⟨h1, y, hy, h2⟩ := ih hΔ
        exact ⟨h1, y, List.mem_cons_of_mem x hy, h2⟩

private theorem takeAdmissibleWithSteps_pairwise_lt (δ : ℕ) (L : ℤ) (rem : ℕ)
    {xs : List (ℚ × ℚ × ℤ)}
    (hxs : xs.Pairwise fun x y ↦
      mkParameterizedTriad x.1 x.2.1 x.2.2 < mkParameterizedTriad y.1 y.2.1 y.2.2) :
    (takeAdmissibleWithSteps δ L rem xs).1.Pairwise (· < ·) := by
  induction xs generalizing rem with
  | nil => simp
  | cons x rest ih =>
    rw [List.pairwise_cons] at hxs
    cases rem with
    | zero => simp
    | succ r =>
      rw [takeAdmissibleWithSteps_cons]
      dsimp only
      split_ifs
      · rw [List.pairwise_cons]
        refine ⟨?_, ih r hxs.2⟩
        intro Δ hΔ
        obtain ⟨_, y, hy, rfl⟩ := mem_takeAdmissibleWithSteps hΔ
        exact hxs.1 y hy
      · exact ih (r + 1) hxs.2

private def candidateTriadGrid (A₁ A₂ : List ℚ) (A₃ : List ℤ) : List (ℚ × ℚ × ℤ) :=
  A₁.flatMap fun a ↦ A₂.flatMap fun b ↦ A₃.map fun k₃ ↦ (a, b, k₃)

private theorem candidateTriadGrid_length (A₁ A₂ : List ℚ) (A₃ : List ℤ) :
    (candidateTriadGrid A₁ A₂ A₃).length = A₁.length * A₂.length * A₃.length := by
  induction A₁ with
  | nil => simp [candidateTriadGrid]
  | cons a rest₁ ih₁ =>
    have hinner :
        (A₂.flatMap fun b ↦ A₃.map fun k₃ ↦ (a, b, k₃)).length = A₂.length * A₃.length := by
      induction A₂ with
      | nil => simp
      | cons b rest₂ _ =>
        simp [Nat.succ_mul, Nat.add_comm]
    simp only [candidateTriadGrid] at ih₁ ⊢
    rw [List.flatMap_cons, List.length_append, hinner, ih₁, List.length_cons, Nat.succ_mul,
      Nat.add_mul, Nat.add_comm]

/-- Generate up to `targetCount` admissible quasi-resonant parameterized triads over the
parameter grid `A₁ × A₂ × A₃`, sorted with respect to the total lexicographic order $\lesssim$,
together with the total candidate evaluation step count. -/
def alg2GenerateTriads (A₁ A₂ : List ℚ) (A₃ : List ℤ) (δ : ℕ) (L : ℤ) (targetCount : ℕ) :
    List ParameterizedTriad × ℕ :=
  let res := takeAdmissibleWithSteps δ L targetCount (candidateTriadGrid A₁ A₂ A₃)
  (res.1.mergeSort (· ≤ ·), A₁.length * A₂.length + res.2)

lemma alg2GenerateTriads_def (A₁ A₂ : List ℚ) (A₃ : List ℤ) (δ : ℕ) (L : ℤ)
    (targetCount : ℕ) :
    alg2GenerateTriads A₁ A₂ A₃ δ L targetCount =
      let res := takeAdmissibleWithSteps δ L targetCount
        (A₁.flatMap fun a ↦ A₂.flatMap fun b ↦ A₃.map fun k₃ ↦ (a, b, k₃))
      (res.1.mergeSort (· ≤ ·), A₁.length * A₂.length + res.2) := by
  rfl

/-- Every triad emitted by `alg2GenerateTriads` satisfies the strict box bound
$0 < |k_i|, |l_i| < L$ and the strict detuning bound
$|\omega_1 + \omega_2 - \omega_3| < \delta^{-1}$. -/
theorem mem_alg2GenerateTriads {A₁ A₂ : List ℚ} {A₃ : List ℤ} {δ : ℕ} {L : ℤ}
    {targetCount : ℕ} {Δ : ParameterizedTriad}
    (hΔ : Δ ∈ (alg2GenerateTriads A₁ A₂ A₃ δ L targetCount).1) :
    Δ.triad.InStrictBox L ∧ |Δ.triad.detuningMismatch| < (δ : ℚ)⁻¹ := by
  rw [alg2GenerateTriads_def] at hΔ
  dsimp only at hΔ
  have hmem : Δ ∈ (takeAdmissibleWithSteps δ L targetCount (candidateTriadGrid A₁ A₂ A₃)).1 :=
    (List.mergeSort_perm _ _).mem_iff.mp hΔ
  exact (isAdmissibleTriad_eq_true_iff δ L Δ.triad).mp (mem_takeAdmissibleWithSteps hmem).1

/-- Every triad emitted by `alg2GenerateTriads` with $\delta > 0$ and $k_3 > 0$ is a quasi-resonant
Rossby wave triad. -/
theorem mem_alg2GenerateTriads_isQuasiResonant {A₁ A₂ : List ℚ} {A₃ : List ℤ} {δ : ℕ} {L : ℤ}
    {targetCount : ℕ} {Δ : ParameterizedTriad}
    (hΔ : Δ ∈ (alg2GenerateTriads A₁ A₂ A₃ δ L targetCount).1) (hk₃ : 0 < Δ.triad.k₃) :
    Δ.triad.IsQuasiResonant (δ : ℚ) := by
  obtain ⟨hbox, hdet⟩ := mem_alg2GenerateTriads hΔ
  rw [WaveTriad.inStrictBox_iff] at hbox
  obtain ⟨⟨hk₁, _⟩, _, ⟨hk₂, _⟩, _, ⟨hk₃', _⟩, _⟩ := hbox
  have hmp := (WaveTriad.matchesParams_iff Δ.a Δ.b Δ.triad).mp Δ.matchesParams
  obtain ⟨_, _, _, hk₂eq, hl₂eq⟩ := hmp
  rw [WaveTriad.isQuasiResonant_iff, WaveTriad.isNonzeroModes_iff, WaveTriad.isWavevectorSum_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, le_of_lt hdet, hk₃⟩
  · intro h
    have : Δ.triad.k₁ = 0 := congrArg Prod.fst h
    simp [this] at hk₁
  · intro h
    have : Δ.triad.k₂ = 0 := congrArg Prod.fst h
    simp [this] at hk₂
  · intro h
    have : Δ.triad.k₃ = 0 := congrArg Prod.fst h
    simp [this] at hk₃'
  · omega
  · omega

/-- The number of triads returned by `alg2GenerateTriads` never exceeds `targetCount`. -/
theorem alg2GenerateTriads_length_le (A₁ A₂ : List ℚ) (A₃ : List ℤ) (δ : ℕ) (L : ℤ)
    (targetCount : ℕ) :
    (alg2GenerateTriads A₁ A₂ A₃ δ L targetCount).1.length ≤ targetCount := by
  rw [alg2GenerateTriads_def]
  dsimp only
  rw [List.length_mergeSort]
  exact takeAdmissibleWithSteps_length_le δ L targetCount _

/-- The triad list returned by `alg2GenerateTriads` is sorted with respect to $\lesssim$. -/
theorem alg2GenerateTriads_pairwise_triadLe (A₁ A₂ : List ℚ) (A₃ : List ℤ) (δ : ℕ) (L : ℤ)
    (targetCount : ℕ) :
    (alg2GenerateTriads A₁ A₂ A₃ δ L targetCount).1.Pairwise triadLe := by
  rw [alg2GenerateTriads_def]
  dsimp only
  exact List.pairwise_mergeSort' (· ≤ ·) _

private lemma arithProgRat_eq_map (A step : ℚ) (n : ℕ) :
    arithProgRat A step n = (List.range n).map (fun i : ℕ ↦ A + (i : ℚ) * step) := by
  rw [arithProgRat_def]
  induction n with
  | zero => simp
  | succ k ih => simpa [List.range_succ] using ih

private lemma arithProgInt_eq_map (A : ℤ) (step n : ℕ) :
    arithProgInt A step n = (List.range n).map (fun i : ℕ ↦ A + (i : ℤ) * (step : ℤ)) := by
  rw [arithProgInt_def]
  induction n with
  | zero => simp
  | succ k ih => simpa [List.range_succ] using ih

private theorem pairwise_arithProgRat (A step : ℚ) (hstep : 0 < step) (n : ℕ) :
    (arithProgRat A step n).Pairwise (· < ·) := by
  rw [arithProgRat_eq_map]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_map, List.mem_range, List.map_cons, List.map_nil,
      List.mem_singleton] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    subst hy
    have hi' : (i : ℚ) < (k : ℚ) := Nat.cast_lt.mpr hi
    nlinarith

private theorem pairwise_arithProgInt (A : ℤ) (step : ℕ) (hstep : 0 < step) (n : ℕ) :
    (arithProgInt A step n).Pairwise (· < ·) := by
  rw [arithProgInt_eq_map]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy
    simp only [List.mem_map, List.mem_range, List.map_cons, List.map_nil,
      List.mem_singleton] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    subst hy
    have hi' : (i : ℤ) < (k : ℤ) := Nat.cast_lt.mpr hi
    have hs : (0 : ℤ) < (step : ℤ) := Int.natCast_pos.mpr hstep
    nlinarith

private theorem pairwise_candidateTriadGrid {A₁ A₂ : List ℚ} {A₃ : List ℤ}
    (h₁ : A₁.Pairwise (· < ·)) (h₂ : A₂.Pairwise (· < ·)) (h₃ : A₃.Pairwise (· < ·)) :
    (candidateTriadGrid A₁ A₂ A₃).Pairwise fun x y ↦
      mkParameterizedTriad x.1 x.2.1 x.2.2 < mkParameterizedTriad y.1 y.2.1 y.2.2 := by
  rw [candidateTriadGrid, List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    rw [List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro b _
      rw [List.pairwise_map]
      refine h₃.imp ?_
      intro k k' hk
      rw [parameterizedTriad_lt_iff]
      simp only [mkParameterizedTriad_a, mkParameterizedTriad_b, mkParameterizedTriad_triad,
        waveTriadOfParams_k₃]
      exact Or.inr (Or.inr ⟨trivial, trivial, hk⟩)
    · refine h₂.imp ?_
      intro b b' hb x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨k, _, rfl⟩ := hx
      obtain ⟨k', _, rfl⟩ := hy
      rw [parameterizedTriad_lt_iff]
      simp only [mkParameterizedTriad_a, mkParameterizedTriad_b]
      exact Or.inr (Or.inl ⟨trivial, hb⟩)
  · refine h₁.imp ?_
    intro a a' ha x hx y hy
    simp only [List.mem_flatMap, List.mem_map] at hx hy
    obtain ⟨b, _, k, _, rfl⟩ := hx
    obtain ⟨b', _, k', _, rfl⟩ := hy
    rw [parameterizedTriad_lt_iff]
    simp only [mkParameterizedTriad_a]
    exact Or.inl ha

/-- When $\mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3$ are strictly ascending arithmetic
progressions, the candidate scan already produces triads in strictly ascending order $\lesssim$, so
the final sort leaves the generated list unchanged. -/
theorem alg2GenerateTriads_fst_eq_takeAdmissible_of_arithProg
    {a₀ α₁ b₀ α₂ : ℚ} {k₀ : ℤ} {a₃ n₁ n₂ n₃ : ℕ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (ha₃ : 0 < a₃) (δ : ℕ) (L : ℤ) (targetCount : ℕ) :
    let A₁ := arithProgRat a₀ α₁ n₁
    let A₂ := arithProgRat b₀ α₂ n₂
    let A₃ := arithProgInt k₀ a₃ n₃
    (alg2GenerateTriads A₁ A₂ A₃ δ L targetCount).1 =
      (takeAdmissibleWithSteps δ L targetCount
        (A₁.flatMap fun a ↦ A₂.flatMap fun b ↦ A₃.map fun k₃ ↦ (a, b, k₃))).1 := by
  intro A₁ A₂ A₃
  have hgrid := pairwise_candidateTriadGrid (pairwise_arithProgRat a₀ α₁ hα₁ n₁)
    (pairwise_arithProgRat b₀ α₂ hα₂ n₂) (pairwise_arithProgInt k₀ a₃ ha₃ n₃)
  have hlt : (takeAdmissibleWithSteps δ L targetCount (candidateTriadGrid A₁ A₂ A₃)).1.Pairwise
      (· < ·) :=
    takeAdmissibleWithSteps_pairwise_lt δ L targetCount hgrid
  have hle : (takeAdmissibleWithSteps δ L targetCount (candidateTriadGrid A₁ A₂ A₃)).1.Pairwise
      (· ≤ ·) :=
    hlt.imp fun h ↦ le_of_lt h
  rw [alg2GenerateTriads_def]
  dsimp only
  exact List.mergeSort_eq_self (· ≤ ·) hle

/-- As-printed triad generation loop in which an unconditional `break` exits the outer loop after
scanning only the first parameter pair $(a, b) \in \mathcal{A}_1 \times \mathcal{A}_2$. -/
def alg2LiteralTriads (A₁ A₂ : List ℚ) (A₃ : List ℤ) (δ : ℕ) (L : ℤ) (targetCount : ℕ) :
    List ParameterizedTriad :=
  match A₁, A₂ with
  | [], _ => []
  | _, [] => []
  | a :: _, b :: _ =>
    let raw := (takeAdmissibleWithSteps δ L targetCount (A₃.map fun k₃ ↦ (a, b, k₃))).1
    raw.mergeSort (· ≤ ·)

lemma alg2LiteralTriads_def (A₁ A₂ : List ℚ) (A₃ : List ℤ) (δ : ℕ) (L : ℤ) (targetCount : ℕ) :
    alg2LiteralTriads A₁ A₂ A₃ δ L targetCount =
      match A₁, A₂ with
      | [], _ => []
      | _, [] => []
      | a :: _, b :: _ =>
        let raw := (takeAdmissibleWithSteps δ L targetCount (A₃.map fun k₃ ↦ (a, b, k₃))).1
        raw.mergeSort (· ≤ ·) := by
  rfl

/-- Because the printed outer `break` aborts after the first pair $(a, b)$, `alg2LiteralTriads`
can never emit more than `#A₃` triads. -/
theorem alg2LiteralTriads_length_le (A₁ A₂ : List ℚ) (A₃ : List ℤ) (δ : ℕ) (L : ℤ)
    (targetCount : ℕ) :
    (alg2LiteralTriads A₁ A₂ A₃ δ L targetCount).length ≤ A₃.length := by
  rw [alg2LiteralTriads_def]
  cases A₁ with
  | nil => simp
  | cons a rest₁ =>
    cases A₂ with
    | nil => simp
    | cons b rest₂ =>
      dsimp only
      rw [List.length_mergeSort]
      calc
        (takeAdmissibleWithSteps δ L targetCount (A₃.map fun k₃ ↦ (a, b, k₃))).1.length
          ≤ (takeAdmissibleWithSteps δ L targetCount (A₃.map fun k₃ ↦ (a, b, k₃))).2 :=
          takeAdmissibleWithSteps_length_le_steps δ L targetCount _
        _ ≤ (A₃.map fun k₃ ↦ (a, b, k₃)).length :=
          takeAdmissibleWithSteps_steps_le δ L targetCount _
        _ = A₃.length := by simp

/-- Counterexample on the $256 \times 256$ image benchmark parameters
($\mathcal{A}_3 = \{401, 406, \dots, 691\}$ of size $59$): the printed outer-`break` triad
generation loop produces at most $59$ triads, strictly fewer than the $256 \times 256 = 65536$
triads required for image diffusion. -/
theorem alg2LiteralTriads_length_lt_target_counterexample :
    let A₁ := arithProgRat (-10541 / 10000) (2 / 1000) 102
    let A₂ := arithProgRat (-10541 / 10000) (19 / 1000) 11
    let A₃ := arithProgInt 401 5 59
    (alg2LiteralTriads A₁ A₂ A₃ 1000 90000 (256 * 256)).length ≤ 59 ∧
      (alg2LiteralTriads A₁ A₂ A₃ 1000 90000 (256 * 256)).length < 256 * 256 := by
  intro A₁ A₂ A₃
  have hlen : A₃.length = 59 := by
    simp [A₃, arithProgInt_def]
  have hle : (alg2LiteralTriads A₁ A₂ A₃ 1000 90000 (256 * 256)).length ≤ 59 :=
    hlen ▸ alg2LiteralTriads_length_le A₁ A₂ A₃ 1000 90000 (256 * 256)
  exact ⟨hle, Nat.lt_of_le_of_lt hle (by omega)⟩

/-! ### Two-Stage Encryption and Decryption Invertibility -/

/-- Decryption inverts two-stage diffusion and S-box confusion on every $m \times n$ 8-bit image. -/
theorem decryptImage_encryptImage {m n : ℕ} (β : Fin (m * n) → ZMod 256)
    (ζ : Equiv.Perm (ZMod 256)) (P : Matrix (Fin m) (Fin n) (ZMod 256)) :
    decryptImage β ζ (encryptImage β ζ P) = P := by
  ext row col
  simp [add_sub_cancel_left]

/-- Encryption inverts decryption on every $m \times n$ 8-bit cipher image. -/
theorem encryptImage_decryptImage {m n : ℕ} (β : Fin (m * n) → ZMod 256)
    (ζ : Equiv.Perm (ZMod 256)) (C : Matrix (Fin m) (Fin n) (ZMod 256)) :
    encryptImage β ζ (decryptImage β ζ C) = C := by
  ext row col
  simp

/-- Two-stage image encryption as a bijection on $m \times n$ matrices over $\mathrm{ZMod}\ 256$,
with inverse given by S-box inversion and modular key subtraction. -/
def encryptImageEquiv {m n : ℕ} (β : Fin (m * n) → ZMod 256) (ζ : Equiv.Perm (ZMod 256)) :
    Matrix (Fin m) (Fin n) (ZMod 256) ≃ Matrix (Fin m) (Fin n) (ZMod 256) where
  toFun := encryptImage β ζ
  invFun := decryptImage β ζ
  left_inv := decryptImage_encryptImage β ζ
  right_inv := encryptImage_decryptImage β ζ

@[simp]
lemma encryptImageEquiv_apply {m n : ℕ} (β : Fin (m * n) → ZMod 256)
    (ζ : Equiv.Perm (ZMod 256)) (P : Matrix (Fin m) (Fin n) (ZMod 256)) :
    encryptImageEquiv β ζ P = encryptImage β ζ P := by
  rfl

@[simp]
lemma encryptImageEquiv_symm_apply {m n : ℕ} (β : Fin (m * n) → ZMod 256)
    (ζ : Equiv.Perm (ZMod 256)) (C : Matrix (Fin m) (Fin n) (ZMod 256)) :
    (encryptImageEquiv β ζ).symm C = decryptImage β ζ C := by
  rfl

/-! ### Worst-Case Step Count and Asymptotic Complexity -/

/-- Total candidate evaluation steps in `alg2GenerateTriads` are bounded by
$n_1 n_2 + n_1 n_2 n_3$. -/
theorem alg2GenerateTriads_steps_le (A₁ A₂ : List ℚ) (A₃ : List ℤ) (δ : ℕ) (L : ℤ)
    (targetCount : ℕ) :
    (alg2GenerateTriads A₁ A₂ A₃ δ L targetCount).2 ≤
      A₁.length * A₂.length + A₁.length * A₂.length * A₃.length := by
  rw [alg2GenerateTriads_def]
  dsimp only
  refine Nat.add_le_add_left ?_ _
  calc
    (takeAdmissibleWithSteps δ L targetCount (candidateTriadGrid A₁ A₂ A₃)).2
      ≤ (candidateTriadGrid A₁ A₂ A₃).length :=
      takeAdmissibleWithSteps_steps_le δ L targetCount _
    _ = A₁.length * A₂.length * A₃.length :=
      candidateTriadGrid_length A₁ A₂ A₃

/-- When $\mathcal{A}_3$ is nonempty ($1 \le n_3$), total triad generation steps are bounded by
$2 n_1 n_2 n_3$. -/
theorem alg2GenerateTriads_steps_le_two_mul {A₁ A₂ : List ℚ} {A₃ : List ℤ}
    (hA₃ : 1 ≤ A₃.length) (δ : ℕ) (L : ℤ) (targetCount : ℕ) :
    (alg2GenerateTriads A₁ A₂ A₃ δ L targetCount).2 ≤
      2 * (A₁.length * A₂.length * A₃.length) := by
  have h1 : A₁.length * A₂.length ≤ A₁.length * A₂.length * A₃.length := by
    simpa using Nat.mul_le_mul_left (A₁.length * A₂.length) hA₃
  have h2 := alg2GenerateTriads_steps_le A₁ A₂ A₃ δ L targetCount
  omega

/-- Upper bound $p (\lfloor (p - 1)/2 \rfloor + 1)$ on the inner-loop iterations of Mordell curve
S-box construction over $\mathbb{F}_p$. -/
def alg1SBoxStepBound (p : ℕ) : ℕ :=
  p * ((p - 1) / 2 + 1)

lemma alg1SBoxStepBound_def (p : ℕ) :
    alg1SBoxStepBound p = p * ((p - 1) / 2 + 1) := by
  rfl

/-- For every $p \ge 1$, the S-box inner-loop bound $p (\lfloor (p - 1)/2 \rfloor + 1)$ is at most
$p^2$. -/
theorem alg1SBoxStepBound_le_sq {p : ℕ} (hp : 1 ≤ p) :
    alg1SBoxStepBound p ≤ p ^ 2 := by
  rw [alg1SBoxStepBound_def, sq]
  exact Nat.mul_le_mul_left p (by omega)

/-- Worst-case total operation count combining parameter-pair evaluation ($n_1 n_2$), candidate
triad search ($n_1 n_2 n_3$), pseudo-random sequence / diffusion / confusion ($3 mn$), and S-box
construction ($p (\lfloor (p - 1)/2 \rfloor + 1)$). -/
def schemeTotalSteps (n₁ n₂ n₃ m n p : ℕ) : ℕ :=
  n₁ * n₂ + n₁ * n₂ * n₃ + 3 * (m * n) + alg1SBoxStepBound p

lemma schemeTotalSteps_def (n₁ n₂ n₃ m n p : ℕ) :
    schemeTotalSteps n₁ n₂ n₃ m n p =
      n₁ * n₂ + n₁ * n₂ * n₃ + 3 * (m * n) + p * ((p - 1) / 2 + 1) := by
  rfl

/-- Actual combined step count of triad generation, image-sized pseudo-random/diffusion/confusion
passes, and S-box construction is bounded by `schemeTotalSteps`. -/
theorem actualSchemeSteps_le_schemeTotalSteps {A₁ A₂ : List ℚ} {A₃ : List ℤ}
    (δ : ℕ) (L : ℤ) (m n p sboxSteps : ℕ) (hsbox : sboxSteps ≤ alg1SBoxStepBound p) :
    (alg2GenerateTriads A₁ A₂ A₃ δ L (m * n)).2 + 3 * (m * n) + sboxSteps ≤
      schemeTotalSteps A₁.length A₂.length A₃.length m n p := by
  have htriad := alg2GenerateTriads_steps_le A₁ A₂ A₃ δ L (m * n)
  rw [schemeTotalSteps_def, ← alg1SBoxStepBound_def]
  omega

/-- Under the key-size condition $mn \le n_1 n_2 n_3$ with $n_3 \ge 1$ and $p \ge 1$, the total
worst-case operation count is bounded by $6 \max\{n_1 n_2 n_3, p^2\}$. -/
theorem schemeTotalSteps_le_six_mul_max {n₁ n₂ n₃ m n p : ℕ}
    (hmn : m * n ≤ n₁ * n₂ * n₃) (hn₃ : 1 ≤ n₃) (hp : 1 ≤ p) :
    schemeTotalSteps n₁ n₂ n₃ m n p ≤ 6 * max (n₁ * n₂ * n₃) (p ^ 2) := by
  have h12 : n₁ * n₂ ≤ n₁ * n₂ * n₃ := by
    simpa using Nat.mul_le_mul_left (n₁ * n₂) hn₃
  have hsbox : alg1SBoxStepBound p ≤ p ^ 2 := alg1SBoxStepBound_le_sq hp
  rw [schemeTotalSteps_def, ← alg1SBoxStepBound_def]
  have hmax1 : n₁ * n₂ * n₃ ≤ max (n₁ * n₂ * n₃) (p ^ 2) := le_max_left _ _
  have hmax2 : p ^ 2 ≤ max (n₁ * n₂ * n₃) (p ^ 2) := le_max_right _ _
  omega

/-- Actual combined step count of triad generation, image passes, and S-box construction is
bounded by $6 \max\{n_1 n_2 n_3, p^2\}$ whenever $mn \le n_1 n_2 n_3$, $n_3 \ge 1$, $p \ge 1$,
and the S-box inner loop takes at most $p (\lfloor (p - 1)/2 \rfloor + 1)$ iterations. -/
theorem actualSchemeSteps_le_six_mul_max {A₁ A₂ : List ℚ} {A₃ : List ℤ}
    (δ : ℕ) (L : ℤ) (m n p sboxSteps : ℕ)
    (hmn : m * n ≤ A₁.length * A₂.length * A₃.length)
    (hA₃ : 1 ≤ A₃.length) (hp : 1 ≤ p) (hsbox : sboxSteps ≤ alg1SBoxStepBound p) :
    (alg2GenerateTriads A₁ A₂ A₃ δ L (m * n)).2 + 3 * (m * n) + sboxSteps ≤
      6 * max (A₁.length * A₂.length * A₃.length) (p ^ 2) :=
  (actualSchemeSteps_le_schemeTotalSteps δ L m n p sboxSteps hsbox).trans
    (schemeTotalSteps_le_six_mul_max hmn hA₃ hp)

/-- Worst-case total step count as a function of grid sizes $(n_1, n_2, n_3)$ and S-box prime $p$
at the maximum image pixel count $mn = n_1 n_2 n_3$. -/
def schemeWorstCaseSteps (q : ℕ × ℕ × ℕ × ℕ) : ℝ :=
  (schemeTotalSteps q.1 q.2.1 q.2.2.1 (q.1 * q.2.1) q.2.2.1 q.2.2.2 : ℝ)

lemma schemeWorstCaseSteps_def (q : ℕ × ℕ × ℕ × ℕ) :
    schemeWorstCaseSteps q =
      (schemeTotalSteps q.1 q.2.1 q.2.2.1 (q.1 * q.2.1) q.2.2.1 q.2.2.2 : ℝ) := by
  rfl

/-- Asymptotic worst-case time complexity $\max\{\mathcal{O}(n_1 n_2 n_3), p^2\}$ of the
proposed encryption scheme along `Filter.atTop`. -/
theorem schemeWorstCaseSteps_isBigO :
    schemeWorstCaseSteps =O[Filter.atTop]
      (fun q : ℕ × ℕ × ℕ × ℕ ↦ (max (q.1 * q.2.1 * q.2.2.1) (q.2.2.2 ^ 2) : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (6 : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop (1, 1, 1, 1)] with q hq
  obtain ⟨_, _, hn₃, hp⟩ := hq
  have hsteps :
      schemeTotalSteps q.1 q.2.1 q.2.2.1 (q.1 * q.2.1) q.2.2.1 q.2.2.2 ≤
        6 * max (q.1 * q.2.1 * q.2.2.1) (q.2.2.2 ^ 2) :=
    schemeTotalSteps_le_six_mul_max le_rfl hn₃ hp
  have hcast :
      (schemeTotalSteps q.1 q.2.1 q.2.2.1 (q.1 * q.2.1) q.2.2.1 q.2.2.2 : ℝ) ≤
        6 * (max (q.1 * q.2.1 * q.2.2.1) (q.2.2.2 ^ 2) : ℝ) := by
    exact_mod_cast hsteps
  have hnonneg : (0 : ℝ) ≤ max ((q.1 : ℝ) * q.2.1 * q.2.2.1) ((q.2.2.2 : ℝ) ^ 2) :=
    le_max_of_le_left (by positivity)
  rw [schemeWorstCaseSteps_def, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg hnonneg]
  exact hcast

end Papers.arxiv_2003_03394
