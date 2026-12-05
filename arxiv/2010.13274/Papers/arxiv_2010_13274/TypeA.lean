module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saúl A. Blanco, Charles Buehrle,
   "Presentations of Coxeter groups of type $A$, $B$, and $D$ using prefix-reversal generators",
   arXiv:2010.13274, https://arxiv.org/abs/2010.13274. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2010_13274.Defs

/-!
# Prefix-Reversal Presentation of the Symmetric Group $A_{n-1} = S_n$

This module formalizes Section 3 of Blanco and Buehrle's paper, establishing the finite group
presentation of the symmetric group $S_n$ (`Equiv.Perm (Fin n)`) on the unsigned prefix-reversal
generators $r_2, \dots, r_n$ with relator set `(R1)`–`(R6)` (`prefixReversalRelatorsA n`) for
$n > 3$.

## Main declarations

* `Papers.arxiv_2010_13274.ascProd`, `Papers.arxiv_2010_13274.descProd`,
  `Papers.arxiv_2010_13274.prefixRevProd`: ascending Coxeter blocks $s_1 \cdots s_m$, descending
  Coxeter blocks $s_m \cdots s_1$, and prefix-reversal rewrite products
  $s_1 (s_2 s_1) \cdots (s_m \cdots s_1)$.
* `Papers.arxiv_2010_13274.prefixReversal_rewrite_of_relators`: reusable algebraic derivation of
  $r_{i+2} = s_1 (s_2 s_1) \cdots (s_{i+1} \cdots s_1)$ from involutivity, $(r_2 r_3)^3 = 1$, the
  length-7 inductive step relation, and $s_{i+1} = r_{i+2} r_2 r_{i+2}$.
* `Papers.arxiv_2010_13274.transition_prefixReversal_eq`,
  `Papers.arxiv_2010_13274.transition_mul_one_apart`,
  `Papers.arxiv_2010_13274.transition_mul_two_apart`,
  `Papers.arxiv_2010_13274.transition_conj_three`: the four transition identities expressing
  $r_k$, $r_{k+1} r_k$, $r_{k+2} r_k$, and $r_k r_3 r_k$ in terms of Coxeter generators.
* `Papers.arxiv_2010_13274.coxeter_comm_prefixReversal`,
  `Papers.arxiv_2010_13274.coxeter_mul_prefixReversal_eq`: commutation and index-reversal
  identities between Coxeter generators $s_j$ and prefix reversals $r_\ell$.
* `Papers.arxiv_2010_13274.isFiniteTietzeEquivA`: finite Tietze equivalence between
  `coxeterRelatorsA n` and `prefixReversalRelatorsA n` for $3 < n$.
* `Papers.arxiv_2010_13274.prefixReversalPresentationA`,
  `Papers.arxiv_2010_13274.prefixReversalPresentedEquivPerm`: finite presentation of
  `Equiv.Perm (Fin n)` on `prefixReversalA` with relators `prefixReversalRelatorsA n` and induced
  isomorphism `PresentedGroup (prefixReversalRelatorsA n) ≃* Equiv.Perm (Fin n)` for $3 < n$.

## Source correspondence

*  — `transition_prefixReversal_eq`, `transition_mul_one_apart`,
  `transition_mul_two_apart`, `transition_conj_three`.
*  — `coxeter_comm_prefixReversal`,
  `coxeter_comm_prefixReversal_of_lt`, `coxeter_mul_prefixReversal_eq`.
*  (–) — `isFiniteTietzeEquivA`,
  `prefixReversalPresentationA`, `prefixReversalPresentedEquivPerm`,
  `prefixReversalPresentationA_witness_four`, `prefixReversalPresentationA_witness_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2010_13274

/-! ### Section 1: Ascending, Descending, and Rewrite Coxeter Products -/

/-- Ascending product $s_1 s_2 \cdots s_m$ of indexed generators `s : Fin (n - 1) → G` for
`m ≤ n - 1` (equal to `1` when `m = 0`). -/
def ascProd {G : Type*} [Group G] {n : ℕ} (s : Fin (n - 1) → G) :
    (m : ℕ) → m ≤ n - 1 → G
  | 0, _ => 1
  | m + 1, hm => ascProd s m (by omega) * s ⟨m, by omega⟩

@[simp, grind =]
theorem ascProd_zero {G : Type*} [Group G] {n : ℕ} (s : Fin (n - 1) → G) (hm : 0 ≤ n - 1) :
    ascProd s 0 hm = 1 := (rfl)

@[simp, grind =]
theorem ascProd_succ {G : Type*} [Group G] {n : ℕ} (s : Fin (n - 1) → G) (m : ℕ)
    (hm : m + 1 ≤ n - 1) :
    ascProd s (m + 1) hm = ascProd s m (by omega) * s ⟨m, by omega⟩ := (rfl)

/-- Descending product $s_m s_{m-1} \cdots s_1$ of indexed generators `s : Fin (n - 1) → G` for
`m ≤ n - 1` (equal to `1` when `m = 0`). -/
def descProd {G : Type*} [Group G] {n : ℕ} (s : Fin (n - 1) → G) :
    (m : ℕ) → m ≤ n - 1 → G
  | 0, _ => 1
  | m + 1, hm => s ⟨m, by omega⟩ * descProd s m (by omega)

@[simp, grind =]
theorem descProd_zero {G : Type*} [Group G] {n : ℕ} (s : Fin (n - 1) → G) (hm : 0 ≤ n - 1) :
    descProd s 0 hm = 1 := (rfl)

@[simp, grind =]
theorem descProd_succ {G : Type*} [Group G] {n : ℕ} (s : Fin (n - 1) → G) (m : ℕ)
    (hm : m + 1 ≤ n - 1) :
    descProd s (m + 1) hm = s ⟨m, by omega⟩ * descProd s m (by omega) := (rfl)

/-- Prefix-reversal rewrite product $s_1 (s_2 s_1) \cdots (s_m \cdots s_1)$ of indexed generators
`s : Fin (n - 1) → G` for `m ≤ n - 1` (corresponding to $r_{m+1}$, equal to `1` when `m = 0`). -/
def prefixRevProd {G : Type*} [Group G] {n : ℕ} (s : Fin (n - 1) → G) :
    (m : ℕ) → m ≤ n - 1 → G
  | 0, _ => 1
  | m + 1, hm => prefixRevProd s m (by omega) * descProd s (m + 1) hm

@[simp, grind =]
theorem prefixRevProd_zero {G : Type*} [Group G] {n : ℕ} (s : Fin (n - 1) → G)
    (hm : 0 ≤ n - 1) :
    prefixRevProd s 0 hm = 1 := (rfl)

@[simp, grind =]
theorem prefixRevProd_succ {G : Type*} [Group G] {n : ℕ} (s : Fin (n - 1) → G) (m : ℕ)
    (hm : m + 1 ≤ n - 1) :
    prefixRevProd s (m + 1) hm = prefixRevProd s m (by omega) * descProd s (m + 1) hm := (rfl)

/-- Group homomorphisms preserve `ascProd`. -/
theorem map_ascProd {G H : Type*} [Group G] [Group H] (φ : G →* H) {n : ℕ}
    (s : Fin (n - 1) → G) (m : ℕ) (hm : m ≤ n - 1) :
    φ (ascProd s m hm) = ascProd (φ ∘ s) m hm := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

/-- Group homomorphisms preserve `descProd`. -/
theorem map_descProd {G H : Type*} [Group G] [Group H] (φ : G →* H) {n : ℕ}
    (s : Fin (n - 1) → G) (m : ℕ) (hm : m ≤ n - 1) :
    φ (descProd s m hm) = descProd (φ ∘ s) m hm := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

/-- Group homomorphisms preserve `prefixRevProd`. -/
theorem map_prefixRevProd {G H : Type*} [Group G] [Group H] (φ : G →* H) {n : ℕ}
    (s : Fin (n - 1) → G) (m : ℕ) (hm : m ≤ n - 1) :
    φ (prefixRevProd s m hm) = prefixRevProd (φ ∘ s) m hm := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih, map_descProd]

private lemma inv_descProd_of_sq_eq_one {G : Type*} [Group G] {n : ℕ} {s : Fin (n - 1) → G}
    (hsq : ∀ i : Fin (n - 1), s i ^ 2 = 1) (m : ℕ) (hm : m ≤ n - 1) :
    (descProd s m hm)⁻¹ = ascProd s m hm := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hinv : (s ⟨m, by omega⟩)⁻¹ = s ⟨m, by omega⟩ :=
      inv_eq_of_mul_eq_one_right (by simpa [sq] using hsq ⟨m, by omega⟩)
    rw [descProd_succ, mul_inv_rev, ih (by omega), hinv, ascProd_succ]

/-! ### Section 2: Concrete Evaluation in `Equiv.Perm (Fin n)` -/

private lemma val_descProd_adjTransposition {n : ℕ} (m : ℕ) (hm : m ≤ n - 1)
    (x : Fin n) :
    (descProd (adjTransposition (n := n)) m hm x).val =
      if x.val = 0 then m else if x.val ≤ m then x.val - 1 else x.val := by
  induction m generalizing x with
  | zero =>
    simp only [descProd_zero, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ m ih =>
    rw [descProd_succ, Equiv.Perm.mul_apply, adjTransposition_def,
      TauCeti.BraidGroup.val_transposition_apply]
    have hy := ih (by omega) x
    dsimp only
    rw [hy]
    split_ifs <;> omega

private lemma prefixRevProd_adjTransposition_eq_revRangePerm {n : ℕ} (hn : 1 ≤ n) (m : ℕ)
    (hm : m ≤ n - 1) :
    prefixRevProd (adjTransposition (n := n)) m hm =
      SignedPerm.revRangePerm ⟨0, hn⟩ ⟨m, by omega⟩ := by
  induction m with
  | zero =>
    ext x
    simp only [prefixRevProd_zero, Equiv.Perm.one_apply, SignedPerm.val_revRangePerm, Fin.le_def]
    split_ifs <;> omega
  | succ m ih =>
    ext x
    rw [prefixRevProd_succ, ih (by omega), Equiv.Perm.mul_apply, SignedPerm.val_revRangePerm,
      SignedPerm.val_revRangePerm]
    have hz := val_descProd_adjTransposition (m + 1) hm x
    simp only [Fin.le_def]
    rw [hz]
    split_ifs <;> omega

/-- In `Equiv.Perm (Fin n)`, the rewrite product `prefixRevProd adjTransposition (i + 1)` evaluates
to the concrete prefix reversal `prefixReversalA i`. -/
theorem prefixRevProd_adjTransposition {n : ℕ} (i : Fin (n - 1)) :
    prefixRevProd (adjTransposition (n := n)) (i.val + 1) (by have := i.isLt; omega) =
      prefixReversalA i := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  rw [prefixRevProd_adjTransposition_eq_revRangePerm hn (i.val + 1) (by have := i.isLt; omega),
    prefixReversalA_def]

/-- In `Equiv.Perm (Fin n)`, conjugating `prefixReversalA 0` ($r_2$) by `prefixReversalA i`
($r_{i+2}$) yields `adjTransposition i` ($s_{i+1}$). -/
theorem prefixReversalA_conj_zero {n : ℕ} (i : Fin (n - 1)) :
    prefixReversalA i * prefixReversalA ⟨0, by have := i.isLt; omega⟩ * prefixReversalA i =
      adjTransposition i := by
  ext x
  simp only [Equiv.Perm.mul_apply, val_prefixReversalA_apply, adjTransposition_def,
    TauCeti.BraidGroup.val_transposition_apply]
  split_ifs <;> omega

private lemma val_adjTransposition_apply {n : ℕ} (i : Fin (n - 1)) (x : Fin n) :
    (adjTransposition i x).val =
      if x.val = i.val then i.val + 1 else if x.val = i.val + 1 then i.val else x.val := by
  rw [adjTransposition_def, TauCeti.BraidGroup.val_transposition_apply]

/-- Every relator in `prefixReversalRelatorsA n` evaluates to `1` in `Equiv.Perm (Fin n)` under
`prefixReversalA`. -/
theorem lift_prefixReversalA_eq_one (n : ℕ) {w : FreeGroup (Fin (n - 1))}
    (hw : w ∈ prefixReversalRelatorsA n) :
    FreeGroup.lift (prefixReversalA (n := n)) w = 1 := by
  rw [prefixReversalRelatorsA_def] at hw
  rcases hw with (((((⟨k, hk, rfl⟩ | ⟨h3, rfl⟩) | ⟨k, hk, rfl⟩) |
      ⟨ℓ, hℓ, k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩)
  · simp [sq]
  · simp only [rWordA_def, map_pow, map_mul, FreeGroup.lift_apply_of]
    ext x
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    set y1 := prefixReversalA (n := n) ⟨3 - 2, by omega⟩ x
    set y2 := prefixReversalA (n := n) ⟨2 - 2, by omega⟩ y1
    set y3 := prefixReversalA (n := n) ⟨3 - 2, by omega⟩ y2
    set y4 := prefixReversalA (n := n) ⟨2 - 2, by omega⟩ y3
    set y5 := prefixReversalA (n := n) ⟨3 - 2, by omega⟩ y4
    set y6 := prefixReversalA (n := n) ⟨2 - 2, by omega⟩ y5
    have h1 := val_prefixReversalA_apply (n := n) ⟨3 - 2, by omega⟩ x
    have h2 := val_prefixReversalA_apply (n := n) ⟨2 - 2, by omega⟩ y1
    have h3' := val_prefixReversalA_apply (n := n) ⟨3 - 2, by omega⟩ y2
    have h4 := val_prefixReversalA_apply (n := n) ⟨2 - 2, by omega⟩ y3
    have h5 := val_prefixReversalA_apply (n := n) ⟨3 - 2, by omega⟩ y4
    have h6 := val_prefixReversalA_apply (n := n) ⟨2 - 2, by omega⟩ y5
    dsimp only at h1 h2 h3' h4 h5 h6
    grind
  · simp only [Set.mem_Icc] at hk
    simp only [rWordA_def, map_pow, map_mul, FreeGroup.lift_apply_of]
    have hpow4 : (prefixReversalA (n := n) ⟨2 - 2, by omega⟩ *
        prefixReversalA ⟨k - 2, by omega⟩) ^ 4 =
        (prefixReversalA ⟨0, by omega⟩ *
          (prefixReversalA ⟨k - 2, by omega⟩ * prefixReversalA ⟨0, by omega⟩ *
            prefixReversalA ⟨k - 2, by omega⟩)) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [hpow4, prefixReversalA_conj_zero]
    ext x
    simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    set y1 := adjTransposition (n := n) ⟨k - 2, by omega⟩ x
    set y2 := prefixReversalA (n := n) ⟨0, by omega⟩ y1
    set y3 := adjTransposition (n := n) ⟨k - 2, by omega⟩ y2
    set y4 := prefixReversalA (n := n) ⟨0, by omega⟩ y3
    have h1 := val_adjTransposition_apply (n := n) ⟨k - 2, by omega⟩ x
    have h2 := val_prefixReversalA_apply (n := n) ⟨0, by omega⟩ y1
    have h3 := val_adjTransposition_apply (n := n) ⟨k - 2, by omega⟩ y2
    have h4 := val_prefixReversalA_apply (n := n) ⟨0, by omega⟩ y3
    dsimp only at h1 h2 h3 h4
    grind
  · simp only [Set.mem_Icc] at hℓ hk
    simp only [rWordA_def, map_mul, FreeGroup.lift_apply_of]
    have hconj1 := prefixReversalA_conj_zero (n := n) ⟨k - 2, by omega⟩
    have hconj2 := prefixReversalA_conj_zero (n := n) ⟨ℓ - k + 2 - 2, by omega⟩
    have hfact : prefixReversalA (n := n) ⟨ℓ - 2, by omega⟩ *
        prefixReversalA ⟨ℓ - k + 2 - 2, by omega⟩ * prefixReversalA ⟨2 - 2, by omega⟩ *
        prefixReversalA ⟨ℓ - k + 2 - 2, by omega⟩ * prefixReversalA ⟨ℓ - 2, by omega⟩ *
        prefixReversalA ⟨k - 2, by omega⟩ * prefixReversalA ⟨2 - 2, by omega⟩ *
        prefixReversalA ⟨k - 2, by omega⟩ =
        prefixReversalA ⟨ℓ - 2, by omega⟩ * adjTransposition ⟨ℓ - k + 2 - 2, by omega⟩ *
          prefixReversalA ⟨ℓ - 2, by omega⟩ * adjTransposition ⟨k - 2, by omega⟩ := by
      calc _ = prefixReversalA (n := n) ⟨ℓ - 2, by omega⟩ *
              (prefixReversalA ⟨ℓ - k + 2 - 2, by omega⟩ * prefixReversalA ⟨0, by omega⟩ *
                prefixReversalA ⟨ℓ - k + 2 - 2, by omega⟩) *
              prefixReversalA ⟨ℓ - 2, by omega⟩ *
              (prefixReversalA ⟨k - 2, by omega⟩ * prefixReversalA ⟨0, by omega⟩ *
                prefixReversalA ⟨k - 2, by omega⟩) := by simp only [mul_assoc]
        _ = _ := by rw [hconj1, hconj2]
    rw [hfact]
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    set y1 := adjTransposition (n := n) ⟨k - 2, by omega⟩ x
    set y2 := prefixReversalA (n := n) ⟨ℓ - 2, by omega⟩ y1
    set y3 := adjTransposition (n := n) ⟨ℓ - k + 2 - 2, by omega⟩ y2
    set y4 := prefixReversalA (n := n) ⟨ℓ - 2, by omega⟩ y3
    have h1 := val_adjTransposition_apply (n := n) ⟨k - 2, by omega⟩ x
    have h2 := val_prefixReversalA_apply (n := n) ⟨ℓ - 2, by omega⟩ y1
    have h3 := val_adjTransposition_apply (n := n) ⟨ℓ - k + 2 - 2, by omega⟩ y2
    have h4 := val_prefixReversalA_apply (n := n) ⟨ℓ - 2, by omega⟩ y3
    dsimp only at h1 h2 h3 h4
    grind
  · simp only [Set.mem_Icc] at hk
    simp only [rWordA_def, map_mul, FreeGroup.lift_apply_of]
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    set y1 := prefixReversalA (n := n) ⟨k + 1 - 2, by omega⟩ x
    set y2 := prefixReversalA (n := n) ⟨k - 2, by omega⟩ y1
    set y3 := prefixReversalA (n := n) ⟨k + 1 - 2, by omega⟩ y2
    set y4 := prefixReversalA (n := n) ⟨2 - 2, by omega⟩ y3
    set y5 := prefixReversalA (n := n) ⟨k + 1 - 2, by omega⟩ y4
    set y6 := prefixReversalA (n := n) ⟨k - 1 - 2, by omega⟩ y5
    set y7 := prefixReversalA (n := n) ⟨k - 2, by omega⟩ y6
    have h1 := val_prefixReversalA_apply (n := n) ⟨k + 1 - 2, by omega⟩ x
    have h2 := val_prefixReversalA_apply (n := n) ⟨k - 2, by omega⟩ y1
    have h3 := val_prefixReversalA_apply (n := n) ⟨k + 1 - 2, by omega⟩ y2
    have h4 := val_prefixReversalA_apply (n := n) ⟨2 - 2, by omega⟩ y3
    have h5 := val_prefixReversalA_apply (n := n) ⟨k + 1 - 2, by omega⟩ y4
    have h6 := val_prefixReversalA_apply (n := n) ⟨k - 1 - 2, by omega⟩ y5
    have h7 := val_prefixReversalA_apply (n := n) ⟨k - 2, by omega⟩ y6
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    grind
  · simp only [Set.mem_Icc] at hk
    simp only [rWordA_def, sq, map_mul, FreeGroup.lift_apply_of]
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    set y1 := prefixReversalA (n := n) ⟨k + 1 - 2, by omega⟩ x
    set y2 := prefixReversalA (n := n) ⟨k - 1 - 2, by omega⟩ y1
    set y3 := prefixReversalA (n := n) ⟨k + 1 - 2, by omega⟩ y2
    set y4 := prefixReversalA (n := n) ⟨3 - 2, by omega⟩ y3
    set y5 := prefixReversalA (n := n) ⟨k + 1 - 2, by omega⟩ y4
    set y6 := prefixReversalA (n := n) ⟨k - 1 - 2, by omega⟩ y5
    set y7 := prefixReversalA (n := n) ⟨k - 2, by omega⟩ y6
    set y8 := prefixReversalA (n := n) ⟨k - 1 - 2, by omega⟩ y7
    set y9 := prefixReversalA (n := n) ⟨k - 2, by omega⟩ y8
    have h1 := val_prefixReversalA_apply (n := n) ⟨k + 1 - 2, by omega⟩ x
    have h2 := val_prefixReversalA_apply (n := n) ⟨k - 1 - 2, by omega⟩ y1
    have h3 := val_prefixReversalA_apply (n := n) ⟨k + 1 - 2, by omega⟩ y2
    have h4 := val_prefixReversalA_apply (n := n) ⟨3 - 2, by omega⟩ y3
    have h5 := val_prefixReversalA_apply (n := n) ⟨k + 1 - 2, by omega⟩ y4
    have h6 := val_prefixReversalA_apply (n := n) ⟨k - 1 - 2, by omega⟩ y5
    have h7 := val_prefixReversalA_apply (n := n) ⟨k - 2, by omega⟩ y6
    have h8 := val_prefixReversalA_apply (n := n) ⟨k - 1 - 2, by omega⟩ y7
    have h9 := val_prefixReversalA_apply (n := n) ⟨k - 2, by omega⟩ y8
    dsimp only at h1 h2 h3 h4 h5 h6 h7 h8 h9
    grind

/-! ### Section 3: Algebraic Rewrite Recovery and Transition Identities -/

private lemma rWordA_sq_mem {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) :
    (rWordA (n := n) k hk) ^ 2 ∈ prefixReversalRelatorsA n := by
  rw [prefixReversalRelatorsA_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordA_two_three_mem {n : ℕ} (h3 : 3 ≤ n) :
    (rWordA (n := n) 2 (by omega) * rWordA 3 (by omega)) ^ 3 ∈ prefixReversalRelatorsA n := by
  rw [prefixReversalRelatorsA_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨h3, rfl⟩

private lemma rWordA_two_k_mem {n : ℕ} (k : ℕ) (hk : 4 ≤ k ∧ k ≤ n) :
    (rWordA (n := n) 2 (by omega) * rWordA k (by omega)) ^ 4 ∈ prefixReversalRelatorsA n := by
  rw [prefixReversalRelatorsA_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordA_four_mem {n : ℕ} (ℓ : ℕ) (hℓ : 4 ≤ ℓ ∧ ℓ ≤ n) (k : ℕ)
    (hk : 3 ≤ k ∧ k ≤ ℓ - 1) :
    rWordA (n := n) ℓ (by omega) * rWordA (ℓ - k + 2) (by omega) * rWordA 2 (by omega) *
      rWordA (ℓ - k + 2) (by omega) * rWordA ℓ (by omega) * rWordA k (by omega) *
      rWordA 2 (by omega) * rWordA k (by omega) ∈ prefixReversalRelatorsA n := by
  rw [prefixReversalRelatorsA_def]
  exact Or.inl <| Or.inl <| Or.inr ⟨ℓ, Set.mem_Icc.mpr hℓ, k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordA_five_mem {n : ℕ} (k : ℕ) (hk : 3 ≤ k ∧ k ≤ n - 1) :
    rWordA (n := n) k (by omega) * rWordA (k - 1) (by omega) * rWordA (k + 1) (by omega) *
      rWordA 2 (by omega) * rWordA (k + 1) (by omega) * rWordA k (by omega) *
      rWordA (k + 1) (by omega) ∈ prefixReversalRelatorsA n := by
  rw [prefixReversalRelatorsA_def]
  exact Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

/-- Reusable algebraic recovery of `r i = prefixRevProd s (i + 1)` from involutivity `r_k^2 = 1`,
`(r_2 r_3)^3 = 1`, the length-7 step identity
`r_k r_{k-1} r_{k+1} r_2 r_{k+1} r_k r_{k+1} = 1`, and `s_{i+1} = r_{i+2} r_2 r_{i+2}`.
Shared by both the type-$A$ and type-$D$ Tietze equivalences. -/
theorem prefixReversal_rewrite_of_relators {G : Type*} [Group G] {n : ℕ} (hn : 3 ≤ n)
    (r s : Fin (n - 1) → G)
    (hr_sq : ∀ i : Fin (n - 1), r i ^ 2 = 1)
    (hr23 : (r ⟨0, by omega⟩ * r ⟨1, by omega⟩) ^ 3 = 1)
    (hr_step : ∀ (k : ℕ) (hk : k ∈ Set.Icc 3 (n - 1)),
      r ⟨k - 2, by simp [Set.mem_Icc] at hk; omega⟩ *
        r ⟨k - 3, by simp [Set.mem_Icc] at hk; omega⟩ *
        r ⟨k - 1, by simp [Set.mem_Icc] at hk; omega⟩ *
        r ⟨0, by omega⟩ *
        r ⟨k - 1, by simp [Set.mem_Icc] at hk; omega⟩ *
        r ⟨k - 2, by simp [Set.mem_Icc] at hk; omega⟩ *
        r ⟨k - 1, by simp [Set.mem_Icc] at hk; omega⟩ = 1)
    (hs : ∀ i : Fin (n - 1), s i = r i * r ⟨0, by omega⟩ * r i) :
    ∀ i : Fin (n - 1),
      r i = prefixRevProd s (i.val + 1) (by have := i.isLt; omega) := by
  have hmul_self : ∀ i : Fin (n - 1), r i * r i = 1 := fun i ↦ by simpa [sq] using hr_sq i
  have hinv : ∀ i : Fin (n - 1), (r i)⁻¹ = r i := fun i ↦ inv_eq_of_mul_eq_one_right (hmul_self i)
  suffices hmain : ∀ m : ℕ, (hm : 1 ≤ m ∧ m ≤ n - 1) →
      r ⟨m - 1, by omega⟩ = prefixRevProd s m hm.2 by
    intro i
    exact hmain (i.val + 1) ⟨by omega, by have := i.isLt; omega⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    rcases (by omega : m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | hm3
    · simp only [Nat.sub_self, prefixRevProd_succ, prefixRevProd_zero, descProd_succ,
        descProd_zero, one_mul, mul_one, hs, hmul_self]
    · simp only [prefixRevProd_succ, prefixRevProd_zero, descProd_succ, descProd_zero, one_mul,
        mul_one, hs]
      set a := r ⟨0, by omega⟩
      set b := r ⟨1, by omega⟩
      have ha2 : a * a = 1 := hmul_self ⟨0, by omega⟩
      have hb2 : b * b = 1 := hmul_self ⟨1, by omega⟩
      have hab3 : a * b * a * b * a * b = 1 := by
        simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hr23
      calc b = 1 * b := (one_mul b).symm
        _ = (a * b * a * b * a * b) * b := by rw [hab3]
        _ = a * b * a * b * a := by simp only [mul_assoc, hb2, mul_one]
        _ = (a * a * a) * ((b * a * b) * (a * a * a)) := by
            simp only [ha2, one_mul, mul_assoc]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 3 := ⟨m - 3, by omega⟩
      have ih1 := ih (t + 2) (by omega) ⟨by omega, by omega⟩
      have ih2 := ih (t + 1) (by omega) ⟨by omega, by omega⟩
      have ht21 : (⟨t + 2 - 1, by omega⟩ : Fin (n - 1)) = ⟨t + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have ht31 : (⟨t + 3 - 1, by omega⟩ : Fin (n - 1)) = ⟨t + 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [Nat.add_sub_cancel] at ih2
      rw [ht21] at ih1
      rw [ht31]
      have hdesc : descProd s (t + 2) (by omega) =
          r ⟨t, by omega⟩ * r ⟨t + 1, by omega⟩ := by
        calc descProd s (t + 2) (by omega)
          _ = r ⟨t, by omega⟩ * (r ⟨t, by omega⟩ * descProd s (t + 2) (by omega)) := by
              rw [← mul_assoc, hmul_self, one_mul]
          _ = r ⟨t, by omega⟩ * (prefixRevProd s (t + 1) (by omega) *
                descProd s (t + 2) (by omega)) := by rw [ih2]
          _ = r ⟨t, by omega⟩ * r ⟨t + 1, by omega⟩ := by rw [← prefixRevProd_succ, ← ih1]
      rw [prefixRevProd_succ, ← ih1, descProd_succ, ← mul_assoc, hdesc, hs ⟨t + 2, by omega⟩]
      have hrel := hr_step (t + 3) (Set.mem_Icc.mpr ⟨by omega, hm.2⟩)
      have hidx2 : (⟨t + 3 - 2, by omega⟩ : Fin (n - 1)) = ⟨t + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hidx3 : (⟨t + 3 - 3, by omega⟩ : Fin (n - 1)) = ⟨t, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx2, hidx3, ht31] at hrel
      have hrel_inv : (r ⟨t + 1, by omega⟩ * r ⟨t, by omega⟩ * r ⟨t + 2, by omega⟩ *
          r ⟨0, by omega⟩ * r ⟨t + 2, by omega⟩ * r ⟨t + 1, by omega⟩ *
          r ⟨t + 2, by omega⟩)⁻¹ = 1 := by
        rw [hrel, inv_one]
      simp only [mul_inv_rev, hinv, mul_assoc] at hrel_inv ⊢
      calc r ⟨t + 2, by omega⟩
        _ = r ⟨t + 2, by omega⟩ * 1 := (mul_one _).symm
        _ = r ⟨t + 2, by omega⟩ * (r ⟨t + 2, by omega⟩ * (r ⟨t + 1, by omega⟩ *
              (r ⟨t + 2, by omega⟩ * (r ⟨0, by omega⟩ * (r ⟨t + 2, by omega⟩ *
                (r ⟨t, by omega⟩ * r ⟨t + 1, by omega⟩)))))) := by rw [hrel_inv]
        _ = (r ⟨t + 2, by omega⟩ * r ⟨t + 2, by omega⟩) * (r ⟨t + 1, by omega⟩ *
              (r ⟨t + 2, by omega⟩ * (r ⟨0, by omega⟩ * (r ⟨t + 2, by omega⟩ *
                (r ⟨t, by omega⟩ * r ⟨t + 1, by omega⟩))))) := by simp only [mul_assoc]
        _ = _ := by rw [hmul_self, one_mul]

/-- Universal homomorphism `(Equiv.Perm (Fin n)) →* G` induced by a family `s : Fin (n - 1) → G`
satisfying `coxeterRelatorsA n`, mapping `adjTransposition i` to `s i`. -/
private noncomputable def liftFromPerm {G : Type*} [Group G] {n : ℕ} {s : Fin (n - 1) → G}
    (hs_rel : ∀ w ∈ coxeterRelatorsA n, FreeGroup.lift s w = 1) :
    Equiv.Perm (Fin n) →* G :=
  (PresentedGroup.toGroup hs_rel).comp (coxeterPresentedEquivPerm n).symm.toMonoidHom

private lemma liftFromPerm_adjTransposition {G : Type*} [Group G] {n : ℕ} {s : Fin (n - 1) → G}
    (hs_rel : ∀ w ∈ coxeterRelatorsA n, FreeGroup.lift s w = 1) (i : Fin (n - 1)) :
    liftFromPerm hs_rel (adjTransposition i) = s i := by
  have heq : (coxeterPresentedEquivPerm n).symm (adjTransposition i) = PresentedGroup.of i := by
    apply (coxeterPresentedEquivPerm n).injective
    simp
  simp [liftFromPerm, heq]

private lemma liftFromPerm_prefixReversalA {G : Type*} [Group G] {n : ℕ} {s : Fin (n - 1) → G}
    (hs_rel : ∀ w ∈ coxeterRelatorsA n, FreeGroup.lift s w = 1) (i : Fin (n - 1)) :
    liftFromPerm hs_rel (prefixReversalA i) =
      prefixRevProd s (i.val + 1) (by have := i.isLt; omega) := by
  rw [← prefixRevProd_adjTransposition i, map_prefixRevProd]
  have hcomp : liftFromPerm hs_rel ∘ adjTransposition = s :=
    funext fun j ↦ liftFromPerm_adjTransposition hs_rel j
  rw [hcomp]

/-- First transition identity: for $3 < n$ and $k \in [2, n]$, $r_k$ equals the Coxeter rewrite
product $s_1 (s_2 s_1) \cdots (s_{k-1} \cdots s_1)$ whenever `r` satisfies `prefixReversalRelatorsA`
and `s_{i+1} = r_{i+2} r_2 r_{i+2}`. -/
theorem transition_prefixReversal_eq {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r s : Fin (n - 1) → G)
    (hr_rel : ∀ w ∈ prefixReversalRelatorsA n, FreeGroup.lift r w = 1)
    (hs : ∀ i : Fin (n - 1), s i = r i * r ⟨0, by omega⟩ * r i)
    (k : ℕ) (hk : k ∈ Set.Icc 2 n) :
    r ⟨k - 2, by simp [Set.mem_Icc] at hk; omega⟩ =
      prefixRevProd s (k - 1) (by simp [Set.mem_Icc] at hk; omega) := by
  have hk' := Set.mem_Icc.mp hk
  have hr_sq : ∀ i : Fin (n - 1), r i ^ 2 = 1 := fun i ↦ by
    simpa [rWordA_def] using hr_rel _ (rWordA_sq_mem (i.val + 2) ⟨by omega, by
      have := i.isLt; omega⟩)
  have hr23 : (r ⟨0, by omega⟩ * r ⟨1, by omega⟩) ^ 3 = 1 := by
    simpa [rWordA_def] using hr_rel _ (rWordA_two_three_mem (by omega))
  have hr_step : ∀ (m : ℕ) (hm : m ∈ Set.Icc 3 (n - 1)),
      r ⟨m - 2, by simp [Set.mem_Icc] at hm; omega⟩ *
        r ⟨m - 3, by simp [Set.mem_Icc] at hm; omega⟩ *
        r ⟨m - 1, by simp [Set.mem_Icc] at hm; omega⟩ *
        r ⟨0, by omega⟩ *
        r ⟨m - 1, by simp [Set.mem_Icc] at hm; omega⟩ *
        r ⟨m - 2, by simp [Set.mem_Icc] at hm; omega⟩ *
        r ⟨m - 1, by simp [Set.mem_Icc] at hm; omega⟩ = 1 := fun m hm ↦ by
    have hm' := Set.mem_Icc.mp hm
    have h := hr_rel _ (rWordA_five_mem m hm')
    simp only [rWordA_def, map_mul, FreeGroup.lift_apply_of] at h
    have h1 : m - 1 - 2 = m - 3 := by omega
    have h2 : m + 1 - 2 = m - 1 := by omega
    simpa only [h1, h2, mul_assoc] using h
  have hrew := prefixReversal_rewrite_of_relators (by omega) r s hr_sq hr23 hr_step hs
    ⟨k - 2, by omega⟩
  have hk_eq : (⟨k - 2, by omega⟩ : Fin (n - 1)).val + 1 = k - 1 := by
    change k - 2 + 1 = k - 1; omega
  simpa [hk_eq] using hrew

/-- Second transition identity: for $3 < n$ and $k \in [2, n - 1]$, $r_{k+1} r_k$ equals the
ascending Coxeter block $s_1 s_2 \cdots s_k$. -/
theorem transition_mul_one_apart {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r s : Fin (n - 1) → G)
    (hr_rel : ∀ w ∈ prefixReversalRelatorsA n, FreeGroup.lift r w = 1)
    (hs_rel : ∀ w ∈ coxeterRelatorsA n, FreeGroup.lift s w = 1)
    (hs : ∀ i : Fin (n - 1), s i = r i * r ⟨0, by omega⟩ * r i)
    (k : ℕ) (hk : k ∈ Set.Icc 2 (n - 1)) :
    r ⟨k - 1, by simp [Set.mem_Icc] at hk; omega⟩ *
      r ⟨k - 2, by simp [Set.mem_Icc] at hk; omega⟩ =
        ascProd s k (by simp [Set.mem_Icc] at hk; omega) := by
  have hk' := Set.mem_Icc.mp hk
  have hr1 := transition_prefixReversal_eq hn r s hr_rel hs (k + 1)
    (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hr0 := transition_prefixReversal_eq hn r s hr_rel hs k
    (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hidx : (⟨k - 1, by omega⟩ : Fin (n - 1)) = ⟨k + 1 - 2, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  simp only [Nat.add_sub_cancel] at hr1
  rw [hidx, hr1, hr0]
  have hperm : prefixReversalA (n := n) ⟨k - 1, by omega⟩ * prefixReversalA ⟨k - 2, by omega⟩ =
      ascProd adjTransposition k hk'.2 := by
    have hdesc_inv : (descProd (adjTransposition (n := n)) k hk'.2)⁻¹ =
        ascProd adjTransposition k hk'.2 :=
      inv_descProd_of_sq_eq_one (fun i ↦ by simp [sq]) k hk'.2
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    have hprod : prefixReversalA (n := n) ⟨m + 1, by omega⟩ =
        prefixReversalA ⟨m, by omega⟩ * descProd adjTransposition (m + 2) hk'.2 := by
      rw [← prefixRevProd_adjTransposition ⟨m + 1, by omega⟩,
        ← prefixRevProd_adjTransposition ⟨m, by omega⟩]
      rfl
    have hdesc_eq : descProd (adjTransposition (n := n)) (m + 2) hk'.2 =
        prefixReversalA ⟨m, by omega⟩ * prefixReversalA ⟨m + 1, by omega⟩ := by
      rw [hprod, ← mul_assoc, prefixReversalA_mul_self, one_mul]
    simp only [show m + 2 - 1 = m + 1 from rfl, show m + 2 - 2 = m from rfl]
    rw [← hdesc_inv, hdesc_eq, mul_inv_rev, prefixReversalA_inv, prefixReversalA_inv]
  have hmap := congrArg (liftFromPerm hs_rel) hperm
  rw [map_mul, liftFromPerm_prefixReversalA, liftFromPerm_prefixReversalA, map_ascProd] at hmap
  have hcomp : liftFromPerm hs_rel ∘ adjTransposition = s :=
    funext fun j ↦ liftFromPerm_adjTransposition hs_rel j
  rw [hcomp] at hmap
  have ha1 : (⟨k - 1, by omega⟩ : Fin (n - 1)).val + 1 = k := by change k - 1 + 1 = k; omega
  have ha2 : (⟨k - 2, by omega⟩ : Fin (n - 1)).val + 1 = k - 1 := by
    change k - 2 + 1 = k - 1; omega
  simpa [ha1, ha2] using hmap

/-- Third transition identity: for $3 < n$ and $k \in [2, n - 2]$,
$r_{k+2} r_k = (s_1 \cdots s_{k+1})(s_1 \cdots s_k)$. -/
theorem transition_mul_two_apart {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r s : Fin (n - 1) → G)
    (hr_rel : ∀ w ∈ prefixReversalRelatorsA n, FreeGroup.lift r w = 1)
    (hs_rel : ∀ w ∈ coxeterRelatorsA n, FreeGroup.lift s w = 1)
    (hs : ∀ i : Fin (n - 1), s i = r i * r ⟨0, by omega⟩ * r i)
    (k : ℕ) (hk : k ∈ Set.Icc 2 (n - 2)) :
    r ⟨k, by simp [Set.mem_Icc] at hk; omega⟩ *
      r ⟨k - 2, by simp [Set.mem_Icc] at hk; omega⟩ =
        ascProd s (k + 1) (by simp [Set.mem_Icc] at hk; omega) *
          ascProd s k (by simp [Set.mem_Icc] at hk; omega) := by
  have hk' := Set.mem_Icc.mp hk
  have h1 := transition_mul_one_apart hn r s hr_rel hs_rel hs (k + 1)
    (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h0 := transition_mul_one_apart hn r s hr_rel hs_rel hs k
    (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hr_mid : r ⟨k - 1, by omega⟩ * r ⟨k - 1, by omega⟩ = 1 := by
    have h := hr_rel _ (rWordA_sq_mem (k + 1) ⟨by omega, by omega⟩)
    simp only [rWordA_def, sq, map_mul, FreeGroup.lift_apply_of] at h
    have hidx : (⟨k + 1 - 2, by omega⟩ : Fin (n - 1)) = ⟨k - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [hidx] at h
  simp only [Nat.add_sub_cancel] at h1
  have hidx : (⟨k + 1 - 2, by omega⟩ : Fin (n - 1)) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hidx] at h1
  calc r ⟨k, by omega⟩ * r ⟨k - 2, by omega⟩
    _ = r ⟨k, by omega⟩ * (r ⟨k - 1, by omega⟩ * r ⟨k - 1, by omega⟩) *
          r ⟨k - 2, by omega⟩ := by rw [hr_mid, mul_one]
    _ = (r ⟨k, by omega⟩ * r ⟨k - 1, by omega⟩) *
          (r ⟨k - 1, by omega⟩ * r ⟨k - 2, by omega⟩) := by simp only [mul_assoc]
    _ = ascProd s (k + 1) (by omega) * ascProd s k (by omega) := by rw [h1, h0]

/-- Fourth transition identity: for $3 < n$ and $k \in [3, n]$,
$r_k r_3 r_k = s_{k-2} s_{k-1} s_{k-2}$. -/
theorem transition_conj_three {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r s : Fin (n - 1) → G)
    (hr_rel : ∀ w ∈ prefixReversalRelatorsA n, FreeGroup.lift r w = 1)
    (hs_rel : ∀ w ∈ coxeterRelatorsA n, FreeGroup.lift s w = 1)
    (hs : ∀ i : Fin (n - 1), s i = r i * r ⟨0, by omega⟩ * r i)
    (k : ℕ) (hk : k ∈ Set.Icc 3 n) :
    r ⟨k - 2, by simp [Set.mem_Icc] at hk; omega⟩ * r ⟨1, by omega⟩ *
      r ⟨k - 2, by simp [Set.mem_Icc] at hk; omega⟩ =
        s ⟨k - 3, by simp [Set.mem_Icc] at hk; omega⟩ *
          s ⟨k - 2, by simp [Set.mem_Icc] at hk; omega⟩ *
          s ⟨k - 3, by simp [Set.mem_Icc] at hk; omega⟩ := by
  have hk' := Set.mem_Icc.mp hk
  have hrk := transition_prefixReversal_eq hn r s hr_rel hs k
    (Set.mem_Icc.mpr ⟨by omega, hk'.2⟩)
  have hr3 := transition_prefixReversal_eq hn r s hr_rel hs 3
    (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hperm : prefixReversalA (n := n) ⟨k - 2, by omega⟩ * prefixReversalA ⟨1, by omega⟩ *
      prefixReversalA ⟨k - 2, by omega⟩ =
        adjTransposition ⟨k - 3, by omega⟩ * adjTransposition ⟨k - 2, by omega⟩ *
          adjTransposition ⟨k - 3, by omega⟩ := by
    ext x
    simp only [Equiv.Perm.mul_apply, val_prefixReversalA_apply, adjTransposition_def,
      TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  have hmap := congrArg (liftFromPerm hs_rel) hperm
  simp only [map_mul, liftFromPerm_prefixReversalA, liftFromPerm_adjTransposition] at hmap
  have hk_add : (⟨k - 2, by omega⟩ : Fin (n - 1)).val + 1 = k - 1 := by
    change k - 2 + 1 = k - 1; omega
  rw [hrk, hr3]
  simpa [hk_add] using hmap

/-! ### Section 4: Commutation and Index-Reversal Between $s_j$ and $r_\ell$ -/

/-- Extended 1-based prefix-reversal evaluation for $i \in [1, n]$, where $i = 1$ evaluates to `1`
(the identity reversal $r_1 = e$) and $i \in [2, n]$ evaluates to `r ⟨i - 2, _⟩`. -/
def extPrefixRev {G : Type*} [One G] {n : ℕ} (r : Fin (n - 1) → G) (i : ℕ)
    (hi : i ∈ Set.Icc 1 n) : G :=
  if h1 : i = 1 then 1 else r ⟨i - 2, by simp [Set.mem_Icc] at hi; omega⟩

@[simp, grind =]
theorem extPrefixRev_one {G : Type*} [One G] {n : ℕ} (r : Fin (n - 1) → G)
    (hi : 1 ∈ Set.Icc 1 n) :
    extPrefixRev r 1 hi = 1 := by
  simp [extPrefixRev]

@[simp, grind =]
theorem extPrefixRev_of_two_le {G : Type*} [One G] {n : ℕ} (r : Fin (n - 1) → G)
    {i : ℕ} (hi : i ∈ Set.Icc 1 n) (h2 : 2 ≤ i) :
    extPrefixRev r i hi = r ⟨i - 2, by simp [Set.mem_Icc] at hi; omega⟩ := by
  rw [extPrefixRev, dite_eq_right (by omega)]

/-- Commutation between Coxeter generators and shorter prefix reversals: for $3 < n$,
$j \in [2, n - 1]$, and $i \in [1, j - 1]$, $s_j r_i = r_i s_j$. -/
theorem coxeter_comm_prefixReversal {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r s : Fin (n - 1) → G)
    (hs_rel : ∀ w ∈ coxeterRelatorsA n, FreeGroup.lift s w = 1)
    (hr : ∀ idx : Fin (n - 1),
      r idx = prefixRevProd s (idx.val + 1) (by have := idx.isLt; omega))
    (j : ℕ) (hj : j ∈ Set.Icc 2 (n - 1)) (i : ℕ) (hi : i ∈ Set.Icc 1 (j - 1)) :
    s ⟨j - 1, by simp [Set.mem_Icc] at hj; omega⟩ *
      extPrefixRev r i (Set.mem_Icc.mpr ⟨(Set.mem_Icc.mp hi).1, by
        simp [Set.mem_Icc] at hj hi; omega⟩) =
        extPrefixRev r i (Set.mem_Icc.mpr ⟨(Set.mem_Icc.mp hi).1, by
          simp [Set.mem_Icc] at hj hi; omega⟩) *
          s ⟨j - 1, by simp [Set.mem_Icc] at hj; omega⟩ := by
  have hj' := Set.mem_Icc.mp hj
  have hi' := Set.mem_Icc.mp hi
  rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi2
  · simp
  · rw [extPrefixRev_of_two_le _ _ hi2, hr ⟨i - 2, by omega⟩]
    have hperm : adjTransposition (n := n) ⟨j - 1, by omega⟩ *
        prefixReversalA ⟨i - 2, by omega⟩ =
          prefixReversalA ⟨i - 2, by omega⟩ * adjTransposition ⟨j - 1, by omega⟩ := by
      ext x
      simp only [Equiv.Perm.mul_apply, val_prefixReversalA_apply, adjTransposition_def,
        TauCeti.BraidGroup.val_transposition_apply]
      split_ifs <;> omega
    have hmap := congrArg (liftFromPerm hs_rel) hperm
    simp only [map_mul, liftFromPerm_adjTransposition, liftFromPerm_prefixReversalA] at hmap
    exact hmap

/-- Direct `Fin`-indexed specialization of `coxeter_comm_prefixReversal` for $j \in [3, n - 1]$
and $i \in [2, j - 1]$. -/
theorem coxeter_comm_prefixReversal_of_lt {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r s : Fin (n - 1) → G)
    (hs_rel : ∀ w ∈ coxeterRelatorsA n, FreeGroup.lift s w = 1)
    (hr : ∀ idx : Fin (n - 1),
      r idx = prefixRevProd s (idx.val + 1) (by have := idx.isLt; omega))
    (j : ℕ) (hj : j ∈ Set.Icc 3 (n - 1)) (i : ℕ) (hi : i ∈ Set.Icc 2 (j - 1)) :
    s ⟨j - 1, by simp [Set.mem_Icc] at hj; omega⟩ *
      r ⟨i - 2, by simp [Set.mem_Icc] at hj hi; omega⟩ =
        r ⟨i - 2, by simp [Set.mem_Icc] at hj hi; omega⟩ *
          s ⟨j - 1, by simp [Set.mem_Icc] at hj; omega⟩ := by
  have hj' := Set.mem_Icc.mp hj
  have hi' := Set.mem_Icc.mp hi
  have h := coxeter_comm_prefixReversal hn r s hs_rel hr j
    (Set.mem_Icc.mpr ⟨by omega, hj'.2⟩) i (Set.mem_Icc.mpr ⟨by omega, hi'.2⟩)
  rwa [extPrefixRev_of_two_le _ _ hi'.1] at h

/-- Index-reversal conjugation between Coxeter generators and longer prefix reversals: for
$3 < n$, $\ell \in [2, n]$, and $k \in [1, \ell - 1]$, $s_k r_\ell = r_\ell s_{\ell - k}$. -/
theorem coxeter_mul_prefixReversal_eq {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r s : Fin (n - 1) → G)
    (hs_rel : ∀ w ∈ coxeterRelatorsA n, FreeGroup.lift s w = 1)
    (hr : ∀ idx : Fin (n - 1),
      r idx = prefixRevProd s (idx.val + 1) (by have := idx.isLt; omega))
    (ℓ : ℕ) (hℓ : ℓ ∈ Set.Icc 2 n) (k : ℕ) (hk : k ∈ Set.Icc 1 (ℓ - 1)) :
    s ⟨k - 1, by simp [Set.mem_Icc] at hℓ hk; omega⟩ *
      r ⟨ℓ - 2, by simp [Set.mem_Icc] at hℓ; omega⟩ =
        r ⟨ℓ - 2, by simp [Set.mem_Icc] at hℓ; omega⟩ *
          s ⟨ℓ - k - 1, by simp [Set.mem_Icc] at hℓ hk; omega⟩ := by
  have hℓ' := Set.mem_Icc.mp hℓ
  have hk' := Set.mem_Icc.mp hk
  rw [hr ⟨ℓ - 2, by omega⟩]
  have hperm : adjTransposition (n := n) ⟨k - 1, by omega⟩ *
      prefixReversalA ⟨ℓ - 2, by omega⟩ =
        prefixReversalA ⟨ℓ - 2, by omega⟩ * adjTransposition ⟨ℓ - k - 1, by omega⟩ := by
    ext x
    simp only [Equiv.Perm.mul_apply, val_prefixReversalA_apply, adjTransposition_def,
      TauCeti.BraidGroup.val_transposition_apply]
    split_ifs <;> omega
  have hmap := congrArg (liftFromPerm hs_rel) hperm
  simp only [map_mul, liftFromPerm_adjTransposition, liftFromPerm_prefixReversalA] at hmap
  exact hmap

/-! ### Section 5: Tietze Equivalence and Prefix-Reversal Presentation of $S_n$ -/

/-- Free-group substitution expressing $s_{i+1} = r_{i+2} r_2 r_{i+2}$ on `Fin (n - 1)`. -/
def coxeterToPrefixWordA {n : ℕ} (i : Fin (n - 1)) : FreeGroup (Fin (n - 1)) :=
  FreeGroup.of i * FreeGroup.of ⟨0, by have := i.isLt; omega⟩ * FreeGroup.of i

/-- Free-group substitution expressing $r_{i+2} = s_1 (s_2 s_1) \cdots (s_{i+1} \cdots s_1)$ on
`Fin (n - 1)`. -/
def prefixToCoxeterWordA {n : ℕ} (i : Fin (n - 1)) : FreeGroup (Fin (n - 1)) :=
  prefixRevProd FreeGroup.of (i.val + 1) (by have := i.isLt; omega)

private lemma coxeterRelatorsA_mem_normalClosure_prefixReversalRelatorsA {n : ℕ} (hn : 3 < n) :
    ∀ w ∈ coxeterRelatorsA n,
      FreeGroup.lift coxeterToPrefixWordA w ∈
        Subgroup.normalClosure (prefixReversalRelatorsA n) := by
  let Q := PresentedGroup (prefixReversalRelatorsA n)
  let r : Fin (n - 1) → Q := PresentedGroup.of
  let s : Fin (n - 1) → Q := fun i ↦ r i * r ⟨0, by omega⟩ * r i
  have hlift_eq_mk : FreeGroup.lift r = PresentedGroup.mk (prefixReversalRelatorsA n) :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  have hr_rel : ∀ w ∈ prefixReversalRelatorsA n, FreeGroup.lift r w = 1 :=
    fun w hw ↦ by
      rw [hlift_eq_mk]
      exact PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hw)
  have hr_sq : ∀ i : Fin (n - 1), r i * r i = 1 := fun i ↦ by
    simpa [rWordA_def, sq] using hr_rel _
      (rWordA_sq_mem (i.val + 2) ⟨by omega, by have := i.isLt; omega⟩)
  have hr_inv : ∀ i : Fin (n - 1), (r i)⁻¹ = r i :=
    fun i ↦ inv_eq_of_mul_eq_one_right (hr_sq i)
  have hs_sq : ∀ i : Fin (n - 1), s i * s i = 1 := fun i ↦ by
    dsimp only [s]
    calc r i * r ⟨0, by omega⟩ * r i * (r i * r ⟨0, by omega⟩ * r i)
      _ = r i * r ⟨0, by omega⟩ * (r i * r i) * r ⟨0, by omega⟩ * r i := by
          simp only [mul_assoc]
      _ = r i * (r ⟨0, by omega⟩ * r ⟨0, by omega⟩) * r i := by
          rw [hr_sq i, mul_one]; simp only [mul_assoc]
      _ = 1 := by rw [hr_sq, mul_one, hr_sq]
  have hs0 : s ⟨0, by omega⟩ = r ⟨0, by omega⟩ := by
    dsimp only [s]; rw [hr_sq, one_mul]
  have hr23 : (r ⟨0, by omega⟩ * r ⟨1, by omega⟩) ^ 3 = 1 := by
    simpa [rWordA_def] using hr_rel _ (rWordA_two_three_mem (by omega))
  have hr2k_pow4 : ∀ (k : ℕ) (hk : 4 ≤ k ∧ k ≤ n),
      (r ⟨0, by omega⟩ * r ⟨k - 2, by omega⟩) ^ 4 = 1 := fun k hk ↦ by
    simpa [rWordA_def] using hr_rel _ (rWordA_two_k_mem k hk)
  have hr4_conj : ∀ (ℓ : ℕ) (hℓ : 4 ≤ ℓ ∧ ℓ ≤ n) (k : ℕ) (hk : 3 ≤ k ∧ k ≤ ℓ - 1),
      s ⟨k - 2, by omega⟩ =
        r ⟨ℓ - 2, by omega⟩ * s ⟨ℓ - k, by omega⟩ * r ⟨ℓ - 2, by omega⟩ := by
    intro ℓ hℓ k hk
    have h := hr_rel _ (rWordA_four_mem ℓ hℓ k hk)
    simp only [rWordA_def, map_mul, FreeGroup.lift_apply_of] at h
    have hidx : (⟨ℓ - k + 2 - 2, by omega⟩ : Fin (n - 1)) = ⟨ℓ - k, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx] at h
    have hprod : (r ⟨ℓ - 2, by omega⟩ * s ⟨ℓ - k, by omega⟩ * r ⟨ℓ - 2, by omega⟩) *
        s ⟨k - 2, by omega⟩ = 1 := by
      dsimp only [s]; simpa only [mul_assoc] using h
    calc s ⟨k - 2, by omega⟩
      _ = 1 * s ⟨k - 2, by omega⟩ := (one_mul _).symm
      _ = ((r ⟨ℓ - 2, by omega⟩ * s ⟨ℓ - k, by omega⟩ * r ⟨ℓ - 2, by omega⟩) *
            s ⟨k - 2, by omega⟩) * s ⟨k - 2, by omega⟩ := by rw [hprod]
      _ = (r ⟨ℓ - 2, by omega⟩ * s ⟨ℓ - k, by omega⟩ * r ⟨ℓ - 2, by omega⟩) *
            (s ⟨k - 2, by omega⟩ * s ⟨k - 2, by omega⟩) := by simp only [mul_assoc]
      _ = _ := by rw [hs_sq, mul_one]
  have hmk_lift : ∀ w : FreeGroup (Fin (n - 1)),
      PresentedGroup.mk (prefixReversalRelatorsA n) (FreeGroup.lift coxeterToPrefixWordA w) =
        FreeGroup.lift s w := by
    intro w
    have hext := FreeGroup.ext_hom
      ((PresentedGroup.mk (prefixReversalRelatorsA n)).comp
        (FreeGroup.lift coxeterToPrefixWordA))
      (FreeGroup.lift s)
      fun i ↦ by simp [coxeterToPrefixWordA, s, r, PresentedGroup.of]
    exact DFunLike.congr_fun hext w
  intro w hw
  rw [← PresentedGroup.mk_eq_one_iff, hmk_lift]
  rw [coxeterRelatorsA_def] at hw
  rcases hw with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
  · simp [sq, hs_sq]
  · simp only [Set.mem_Icc] at hi
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi2
    · rw [hs0]
      dsimp only [s]
      have heq : (r ⟨0, by omega⟩ * (r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r ⟨1, by omega⟩)) ^ 3 =
          ((r ⟨0, by omega⟩ * r ⟨1, by omega⟩) ^ 3) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [heq, hr23, one_pow]
    · have hsi := hr4_conj (i + 2) ⟨by omega, by omega⟩ (i + 1) ⟨by omega, by omega⟩
      have hi_idx1 : (⟨i + 1 - 2, by omega⟩ : Fin (n - 1)) = ⟨i - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hi_idx2 : (⟨i + 2 - 2, by omega⟩ : Fin (n - 1)) = ⟨i, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hi_idx3 : (⟨i + 2 - (i + 1), by omega⟩ : Fin (n - 1)) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hi_idx1, hi_idx2, hi_idx3] at hsi
      rw [hsi]
      dsimp only [s]
      set a := r ⟨0, by omega⟩
      set b := r ⟨1, by omega⟩
      set d := r ⟨i, by omega⟩
      have hd2 : d * d = 1 := hr_sq ⟨i, by omega⟩
      have hprod : d * (b * a * b) * d * (d * a * d) = d * (b * a * b * a) * d := by
        calc d * (b * a * b) * d * (d * a * d)
          _ = d * b * a * b * (d * d) * a * d := by simp only [mul_assoc]
          _ = d * (b * a * b * a) * d := by rw [hd2, mul_one]; simp only [mul_assoc]
      have hcube : (d * (b * a * b * a) * d) ^ 3 = d * (b * a) ^ 6 * d := by
        calc (d * (b * a * b * a) * d) ^ 3
          _ = (d * (b * a * b * a) * d) * (d * (b * a * b * a) * d) *
                (d * (b * a * b * a) * d) := by
              simp only [pow_succ, pow_zero, one_mul]
          _ = d * b * a * b * a * (d * d) * b * a * b * a * (d * d) * b * a * b * a * d := by
              simp only [mul_assoc]
          _ = d * (b * a) ^ 6 * d := by
              rw [hd2, mul_one, mul_one]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      have hba6 : (b * a) ^ 6 = 1 := by
        have hba_inv : b * a = (a * b)⁻¹ := by
          rw [mul_inv_rev, hr_inv ⟨0, by omega⟩, hr_inv ⟨1, by omega⟩]
        have h6 : (b * a) ^ 6 = ((b * a) ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        rw [h6, hba_inv, inv_pow, hr23, inv_one, one_pow]
      rw [hprod, hcube, hba6, mul_one, hd2]
  · simp only [Set.mem_Icc] at hi hj
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    have hcomm1 : ∀ m : ℕ, (hm : 3 ≤ m ∧ m ≤ n - 1) →
        (s ⟨0, by omega⟩ * s ⟨m - 1, by omega⟩) ^ 2 = 1 := by
      intro m hm
      rw [hs0]
      dsimp only [s]
      have hpow : (r ⟨0, by omega⟩ *
          (r ⟨m - 1, by omega⟩ * r ⟨0, by omega⟩ * r ⟨m - 1, by omega⟩)) ^ 2 =
          (r ⟨0, by omega⟩ * r ⟨m - 1, by omega⟩) ^ 4 := by
        simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      rw [hpow]
      have h4 := hr2k_pow4 (m + 1) ⟨by omega, by omega⟩
      have hm_idx : (⟨m + 1 - 2, by omega⟩ : Fin (n - 1)) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rwa [hm_idx] at h4
    rcases (by omega : i = 1 ∨ 2 ≤ i) with rfl | hi2
    · exact hcomm1 j ⟨by omega, hj.2⟩
    · have hsi := hr4_conj (j + 1) ⟨by omega, by omega⟩ (i + 1) ⟨by omega, by omega⟩
      have hj_idx1 : (⟨i + 1 - 2, by omega⟩ : Fin (n - 1)) = ⟨i - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hj_idx2 : (⟨j + 1 - 2, by omega⟩ : Fin (n - 1)) = ⟨j - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hj_idx3 : (⟨j + 1 - (i + 1), by omega⟩ : Fin (n - 1)) = ⟨j - i, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hj_idx1, hj_idx2, hj_idx3] at hsi
      rw [hsi]
      have hsj : s ⟨j - 1, by omega⟩ =
          r ⟨j - 1, by omega⟩ * s ⟨0, by omega⟩ * r ⟨j - 1, by omega⟩ := by
        rw [hs0]
      rw [hsj]
      set d := r ⟨j - 1, by omega⟩
      set u0 := s ⟨0, by omega⟩
      set um := s ⟨j - i, by omega⟩
      have hd2 : d * d = 1 := hr_sq ⟨j - 1, by omega⟩
      have hprod : d * um * d * (d * u0 * d) = d * (um * u0) * d := by
        calc d * um * d * (d * u0 * d)
          _ = d * um * (d * d) * u0 * d := by simp only [mul_assoc]
          _ = d * (um * u0) * d := by rw [hd2, mul_one]; simp only [mul_assoc]
      have hsq_conj : (d * (um * u0) * d) ^ 2 = d * (um * u0) ^ 2 * d := by
        calc (d * (um * u0) * d) ^ 2
          _ = (d * (um * u0) * d) * (d * (um * u0) * d) := sq _
          _ = d * um * u0 * (d * d) * um * u0 * d := by simp only [mul_assoc]
          _ = d * (um * u0) ^ 2 * d := by rw [hd2, mul_one, sq]; simp only [mul_assoc]
      have hum_u0 : (um * u0) ^ 2 = 1 := by
        have h0m := hcomm1 (j - i + 1) ⟨by omega, by omega⟩
        simp only [Nat.add_sub_cancel] at h0m
        have hu0_inv : u0⁻¹ = u0 := inv_eq_of_mul_eq_one_right (hs_sq ⟨0, by omega⟩)
        have hum_inv : um⁻¹ = um := inv_eq_of_mul_eq_one_right (hs_sq ⟨j - i, by omega⟩)
        have hinv_eq : um * u0 = (u0 * um)⁻¹ := by rw [mul_inv_rev, hu0_inv, hum_inv]
        rw [hinv_eq, inv_pow, h0m, inv_one]
      rw [hprod, hsq_conj, hum_u0, mul_one, hd2]

/-- Finite presentation of the symmetric group `Equiv.Perm (Fin n)` on the unsigned prefix-reversal
generators `prefixReversalA` ($r_2, \dots, r_n$) with relators `prefixReversalRelatorsA n`
(`(R1)`–`(R6)`) for $3 < n$, constructed via `Group.Presentation.ofGeneratorWords` from
`coxeterPresentationA n`. -/
noncomputable def prefixReversalPresentationA {n : ℕ} (hn : 3 < n) :
    Group.Presentation (Equiv.Perm (Fin n)) (Fin (n - 1)) :=
  have hP_lift : (coxeterPresentationA n).lift = FreeGroup.lift adjTransposition :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      rw [Group.Presentation.lift_of, coxeterPresentationA_val, FreeGroup.lift_apply_of]
  have hext_v : (FreeGroup.lift adjTransposition).comp (FreeGroup.lift prefixToCoxeterWordA) =
      FreeGroup.lift prefixReversalA :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, prefixToCoxeterWordA,
        map_prefixRevProd]
      have hcomp : FreeGroup.lift (adjTransposition (n := n)) ∘ FreeGroup.of = adjTransposition :=
        funext fun _ ↦ FreeGroup.lift_apply_of
      rw [hcomp, prefixRevProd_adjTransposition]
  let P₀ := (coxeterPresentationA n).ofGeneratorWords
    coxeterToPrefixWordA prefixToCoxeterWordA
    (fun r hr ↦ by
      rw [coxeterPresentationA_rel] at hr
      exact PresentedGroup.mk_eq_one_iff.mpr
        (coxeterRelatorsA_mem_normalClosure_prefixReversalRelatorsA hn r hr))
    (fun s hs ↦ by
      rw [hP_lift]
      exact (DFunLike.congr_fun hext_v s).trans (lift_prefixReversalA_eq_one n hs))
    (fun a ↦ by
      rw [hP_lift, coxeterPresentationA_val]
      refine (DFunLike.congr_fun hext_v (coxeterToPrefixWordA a)).trans ?_
      simp only [coxeterToPrefixWordA, map_mul, FreeGroup.lift_apply_of]
      exact prefixReversalA_conj_zero a)
    (fun b ↦ by
      let r : Fin (n - 1) → PresentedGroup (prefixReversalRelatorsA n) := PresentedGroup.of
      let s : Fin (n - 1) → PresentedGroup (prefixReversalRelatorsA n) :=
        fun i ↦ r i * r ⟨0, by omega⟩ * r i
      have hlift_eq_mk : FreeGroup.lift r = PresentedGroup.mk (prefixReversalRelatorsA n) :=
        FreeGroup.ext_hom _ _ fun _ ↦ rfl
      have hr_rel : ∀ w ∈ prefixReversalRelatorsA n, FreeGroup.lift r w = 1 :=
        fun w hw ↦ by
          rw [hlift_eq_mk]
          exact PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hw)
      have hmk_lift : (PresentedGroup.mk (prefixReversalRelatorsA n)).comp
          (FreeGroup.lift coxeterToPrefixWordA) = FreeGroup.lift s :=
        FreeGroup.ext_hom _ _ fun i ↦ by simp [coxeterToPrefixWordA, s, r, PresentedGroup.of]
      change ((PresentedGroup.mk (prefixReversalRelatorsA n)).comp
        (FreeGroup.lift coxeterToPrefixWordA)) (prefixToCoxeterWordA b) = r b
      rw [hmk_lift]
      simp only [prefixToCoxeterWordA, map_prefixRevProd]
      have hcomp : FreeGroup.lift s ∘ FreeGroup.of = s :=
        funext fun _ ↦ FreeGroup.lift_apply_of
      rw [hcomp]
      have htr := transition_prefixReversal_eq hn r s hr_rel (fun _ ↦ rfl) (b.val + 2)
        (Set.mem_Icc.mpr ⟨by omega, by have := b.isLt; omega⟩)
      simpa using htr.symm)
  have hval : P₀.val = prefixReversalA := by
    funext i
    dsimp only [P₀]
    rw [Group.Presentation.ofGeneratorWords_val, hP_lift, prefixToCoxeterWordA, map_prefixRevProd]
    have hcomp : FreeGroup.lift (adjTransposition (n := n)) ∘ FreeGroup.of = adjTransposition :=
      funext fun _ ↦ FreeGroup.lift_apply_of
    rw [hcomp, prefixRevProd_adjTransposition]
  let gen : Group.Generators (Equiv.Perm (Fin n)) (Fin (n - 1)) :=
    { val := prefixReversalA
      closure_eq_top := hval ▸ P₀.closure_eq_top }
  { toGenerators := gen
    rel := prefixReversalRelatorsA n
    lift_ker_eq_normalClosure := by
      have hlift : gen.lift = P₀.lift :=
        FreeGroup.ext_hom _ _ fun i ↦ by
          rw [Group.Generators.lift, Group.Generators.lift, FreeGroup.lift_apply_of,
            FreeGroup.lift_apply_of]
          exact (congrFun hval i).symm
      rw [hlift, P₀.ker_lift, Group.Presentation.ofGeneratorWords_rel] }

@[simp, grind =]
theorem prefixReversalPresentationA_val {n : ℕ} (hn : 3 < n) :
    (prefixReversalPresentationA hn).val = prefixReversalA := (rfl)

@[simp, grind =]
theorem prefixReversalPresentationA_rel {n : ℕ} (hn : 3 < n) :
    (prefixReversalPresentationA hn).rel = prefixReversalRelatorsA n := (rfl)

/-- Canonical group isomorphism `PresentedGroup (prefixReversalRelatorsA n) ≃* Equiv.Perm (Fin n)`
for $3 < n$, sending `PresentedGroup.of i` to `prefixReversalA i`. -/
noncomputable def prefixReversalPresentedEquivPerm {n : ℕ} (hn : 3 < n) :
    PresentedGroup (prefixReversalRelatorsA n) ≃* Equiv.Perm (Fin n) :=
  (prefixReversalPresentationA hn).presentedGroupEquiv

@[simp, grind =]
theorem prefixReversalPresentedEquivPerm_of {n : ℕ} (hn : 3 < n) (i : Fin (n - 1)) :
    prefixReversalPresentedEquivPerm hn (PresentedGroup.of i) = prefixReversalA i :=
  (prefixReversalPresentationA hn).presentedGroupEquiv_of i

/-- Explicit finite Tietze equivalence between `coxeterRelatorsA n` (`(Ca1)`–`(Ca3)`) and
`prefixReversalRelatorsA n` (`(R1)`–`(R6)`) for $3 < n$. -/
theorem isFiniteTietzeEquivA {n : ℕ} (hn : 3 < n) :
    PresentedGroup.IsFiniteTietzeEquiv
      (coxeterRelatorsA n) (prefixReversalRelatorsA n) :=
  PresentedGroup.isFiniteTietzeEquiv_of_mulEquiv
    (coxeterRelatorsA_finite n)
    (prefixReversalRelatorsA_finite n)
    ((coxeterPresentedEquivPerm n).trans (prefixReversalPresentedEquivPerm hn).symm)

/-- `Equiv.Perm (Fin n)` is certified as finitely presented via `prefixReversalPresentationA` for
$3 < n$. -/
theorem isFinitelyPresented_perm_of_prefixReversal {n : ℕ} (hn : 3 < n) :
    Group.IsFinitelyPresented (Equiv.Perm (Fin n)) :=
  (prefixReversalPresentationA hn).isFinitelyPresented (prefixReversalRelatorsA_finite n)

/-! ### Section 6: Intended-Domain Non-Vacuity Witnesses ($n = 4$ and $n = 5$) -/

/-- Non-vacuity witness at $n = 4$: `PresentedGroup (prefixReversalRelatorsA 4)` has cardinality
$4! = 24$, and the prefix reversals $r_2, r_3 \in S_4$ do not commute. -/
theorem prefixReversalPresentationA_witness_four :
    Nat.card (PresentedGroup (prefixReversalRelatorsA 4)) = 24 ∧
      prefixReversalA (n := 4) 0 * prefixReversalA (n := 4) 1 ≠
        prefixReversalA (n := 4) 1 * prefixReversalA (n := 4) 0 := by
  refine ⟨?_, ?_⟩
  · rw [Nat.card_congr (prefixReversalPresentedEquivPerm (by omega : 3 < 4)).toEquiv,
      Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  · intro hcomm
    have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ (σ 0).val) hcomm
    simp [val_prefixReversalA_apply] at h0

/-- Non-vacuity witness at $n = 5$: `PresentedGroup (prefixReversalRelatorsA 5)` has cardinality
$5! = 120$, and `prefixReversalA` generates all of `Equiv.Perm (Fin 5)`. -/
theorem prefixReversalPresentationA_witness_five :
    Nat.card (PresentedGroup (prefixReversalRelatorsA 5)) = 120 ∧
      Subgroup.closure (Set.range (prefixReversalA (n := 5))) = ⊤ := by
  refine ⟨?_, (prefixReversalPresentationA (by omega : 3 < 5)).closure_eq_top⟩
  rw [Nat.card_congr (prefixReversalPresentedEquivPerm (by omega : 3 < 5)).toEquiv,
    Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

end Papers.arxiv_2010_13274
