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
# Prefix-Reversal Presentation of the Signed Symmetric Group $B_n$

This module formalizes Section 4 of Blanco and Buehrle's paper under standard Lean axioms,
establishing the finite group presentation of the hyperoctahedral (signed symmetric) group $B_n$
(`SignedPerm n`) on the signed prefix-reversal generators $r_1, \dots, r_n$ (`prefixReversalB`)
with relator set `(Rb1)`–`(Rb8)` (`prefixReversalRelatorsB n`) for $n > 3$.

## Main declarations

* `Papers.arxiv_2010_13274.ascProdB`, `Papers.arxiv_2010_13274.descProdB`,
  `Papers.arxiv_2010_13274.prefixRevProdB`: ascending Coxeter blocks $s_0 s_1 \cdots s_{m-1}$,
  descending Coxeter blocks $s_{m-1} \cdots s_0$, and signed prefix-reversal rewrite products
  $s_0 (s_1 s_0) \cdots (s_{m-1} \cdots s_0)$.
* `Papers.arxiv_2010_13274.prefixReversalB_zero_eq_coxeterGenB_zero`,
  `Papers.arxiv_2010_13274.prefixReversalB_conj_zero_one_zero`,
  `Papers.arxiv_2010_13274.prefixRevProdB_coxeterGenB`,
  `Papers.arxiv_2010_13274.lift_prefixReversalB_eq_one`: concrete evaluations in `SignedPerm n`
  identifying $r_1 = s_0$, $r_{i+1} r_1 r_2 r_1 r_{i+1} = s_i$ for $i \ge 1$, the Coxeter rewrite
  product with `prefixReversalB`, and vanishing of all relators `(Rb1)`–`(Rb8)` in `SignedPerm n`.
* `Papers.arxiv_2010_13274.prefixReversalB_two_three_one_pow_three`: algebraic derivation of
  $(r_2 r_3 r_1)^3 = 1$ from `(Rb1)`–`(Rb8)` for $n > 3$.
* `Papers.arxiv_2010_13274.transitionB_prefixReversal_eq`,
  `Papers.arxiv_2010_13274.transitionB_mul_succ_eq_descProdB`: strong-induction transition
  identities $r_k = s_0 (s_1 s_0) \cdots (s_{k-1} \cdots s_0)$ and
  $r_{k-1} r_k = s_{k-1} \cdots s_0$ from `(Rb1)`–`(Rb8)`.
* `Papers.arxiv_2010_13274.coxeterB_comm_prefixReversal`,
  `Papers.arxiv_2010_13274.coxeterB_comm_prefixReversal_of_add_two_le`,
  `Papers.arxiv_2010_13274.coxeterB_mul_prefixReversal_eq`: commutation $s_j r_i = r_i s_j$ and
  index-reversal $s_k r_\ell = r_\ell s_{\ell - k}$ between type-$B$ Coxeter generators and signed
  prefix reversals.
* `Papers.arxiv_2010_13274.coxeterToPrefixWordB`,
  `Papers.arxiv_2010_13274.prefixToCoxeterWordB`,
  `Papers.arxiv_2010_13274.coxeterRelatorsB_mem_normalClosure_prefixReversalRelatorsB`,
  `Papers.arxiv_2010_13274.prefixReversalRelatorsB_mem_normalClosure_coxeterRelatorsB`:
  mutually inverse word dictionaries `(Rb9)` and `(Rb10)` and relator derivability in both
  directions.
* `Papers.arxiv_2010_13274.prefixReversalPresentationB`,
  `Papers.arxiv_2010_13274.prefixReversalPresentedEquivSignedPerm`,
  `Papers.arxiv_2010_13274.isFiniteTietzeEquivB`,
  `Papers.arxiv_2010_13274.isFinitelyPresented_signedPerm_of_prefixReversal`: finite
  presentation of `SignedPerm n` on `prefixReversalB` with relators `prefixReversalRelatorsB n`,
  induced isomorphism `PresentedGroup (prefixReversalRelatorsB n) ≃* SignedPerm n`, and finite
  Tietze equivalence with `coxeterRelatorsB n` for $n > 3$.
* `Papers.arxiv_2010_13274.prefixReversalPresentationB_witness_four`,
  `Papers.arxiv_2010_13274.prefixReversalPresentationB_witness_five`: concrete intended-domain
  non-vacuity witnesses at $n = 4$ ($|B_4| = 384$) and $n = 5$ ($|B_5| = 3840$).

## Source correspondence

*  — Section 4 presentation of $B_n$:
  *  — `prefixReversalB_two_three_one_pow_three`.
  *  — `transitionB_prefixReversal_eq`, `transitionB_mul_succ_eq_descProdB`.
  *  — `coxeterB_comm_prefixReversal`
    (for $i \in [1, n - 2]$ and valid Coxeter indices $j \in [i + 1, n - 1]$),
    `coxeterB_comm_prefixReversal_of_add_two_le` (for $j \in [i + 2, n - 1]$), and
    `coxeterB_mul_prefixReversal_eq` (for $k \in [1, n - 1]$ and $\ell \in [k + 1, n]$).
  *  (–) — `coxeterToPrefixWordB`,
    `prefixToCoxeterWordB`, `coxeterRelatorsB_mem_normalClosure_prefixReversalRelatorsB`,
    `prefixReversalRelatorsB_mem_normalClosure_coxeterRelatorsB`, `prefixReversalPresentationB`,
    `prefixReversalPresentedEquivSignedPerm`, `isFiniteTietzeEquivB`,
    `isFinitelyPresented_signedPerm_of_prefixReversal`.

## Formalization Notes

None. (For the missing exponent in `(Cb1)` of Section 2, see `Papers.arxiv_2010_13274.Defs`.)
-/

public section

namespace Papers.arxiv_2010_13274

/-! ### Section 1: Type-$B$ Ascending, Descending, and Prefix-Reversal Rewrite Products -/

/-- Ascending product $s_0 s_1 \cdots s_{m-1}$ of indexed type-$B$ generators `s : Fin n → G` for
`m ≤ n` (equal to `1` when `m = 0`). -/
def ascProdB {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) :
    (m : ℕ) → m ≤ n → G
  | 0, _ => 1
  | m + 1, hm => ascProdB s m (by omega) * s ⟨m, by omega⟩

/-- At length `0`, `ascProdB` evaluates to `1`. -/
@[simp, grind =]
theorem ascProdB_zero {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) (hm : 0 ≤ n) :
    ascProdB s 0 hm = 1 := (rfl)

/-- Step recursion for `ascProdB` at `m + 1`. -/
@[simp, grind =]
theorem ascProdB_succ {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) (m : ℕ)
    (hm : m + 1 ≤ n) :
    ascProdB s (m + 1) hm = ascProdB s m (by omega) * s ⟨m, by omega⟩ := (rfl)

/-- Descending product $s_{m-1} s_{m-2} \cdots s_0$ of indexed type-$B$ generators `s : Fin n → G`
for `m ≤ n` (equal to `1` when `m = 0`). -/
def descProdB {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) :
    (m : ℕ) → m ≤ n → G
  | 0, _ => 1
  | m + 1, hm => s ⟨m, by omega⟩ * descProdB s m (by omega)

/-- At length `0`, `descProdB` evaluates to `1`. -/
@[simp, grind =]
theorem descProdB_zero {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) (hm : 0 ≤ n) :
    descProdB s 0 hm = 1 := (rfl)

/-- Step recursion for `descProdB` at `m + 1`. -/
@[simp, grind =]
theorem descProdB_succ {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) (m : ℕ)
    (hm : m + 1 ≤ n) :
    descProdB s (m + 1) hm = s ⟨m, by omega⟩ * descProdB s m (by omega) := (rfl)

/-- Type-$B$ prefix-reversal rewrite product $s_0 (s_1 s_0) \cdots (s_{m-1} \cdots s_0)$ of
indexed generators `s : Fin n → G` for `m ≤ n` (corresponding to $r_m$ for $m \ge 1$, and equal to
`1` when `m = 0`). -/
def prefixRevProdB {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) :
    (m : ℕ) → m ≤ n → G
  | 0, _ => 1
  | m + 1, hm => prefixRevProdB s m (by omega) * descProdB s (m + 1) hm

/-- At length `0`, `prefixRevProdB` evaluates to `1`. -/
@[simp, grind =]
theorem prefixRevProdB_zero {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) (hm : 0 ≤ n) :
    prefixRevProdB s 0 hm = 1 := (rfl)

/-- Step recursion for `prefixRevProdB` at `m + 1`. -/
@[simp, grind =]
theorem prefixRevProdB_succ {G : Type*} [Group G] {n : ℕ} (s : Fin n → G) (m : ℕ)
    (hm : m + 1 ≤ n) :
    prefixRevProdB s (m + 1) hm = prefixRevProdB s m (by omega) * descProdB s (m + 1) hm := (rfl)

/-- Group homomorphisms preserve `ascProdB`. -/
theorem map_ascProdB {G H : Type*} [Group G] [Group H] (φ : G →* H) {n : ℕ}
    (s : Fin n → G) (m : ℕ) (hm : m ≤ n) :
    φ (ascProdB s m hm) = ascProdB (φ ∘ s) m hm := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

/-- Group homomorphisms preserve `descProdB`. -/
theorem map_descProdB {G H : Type*} [Group G] [Group H] (φ : G →* H) {n : ℕ}
    (s : Fin n → G) (m : ℕ) (hm : m ≤ n) :
    φ (descProdB s m hm) = descProdB (φ ∘ s) m hm := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih]

/-- Group homomorphisms preserve `prefixRevProdB`. -/
theorem map_prefixRevProdB {G H : Type*} [Group G] [Group H] (φ : G →* H) {n : ℕ}
    (s : Fin n → G) (m : ℕ) (hm : m ≤ n) :
    φ (prefixRevProdB s m hm) = prefixRevProdB (φ ∘ s) m hm := by
  induction m with
  | zero => simp
  | succ m ih => simp [ih, map_descProdB]

private lemma comm_sq_eq_one {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hcomm : a * b = b * a) : (a * b) ^ 2 = 1 := by
  calc (a * b) ^ 2
    _ = a * (b * a) * b := by rw [sq]; simp only [mul_assoc]
    _ = (a * a) * (b * b) := by rw [← hcomm]; simp only [mul_assoc]
    _ = 1 := by rw [ha, hb, mul_one]

private lemma eq_of_involution_mul_eq_one {G : Type*} [Group G] {x w : G}
    (hx : x * x = 1) (hxw : x * w = 1) : x = w := by
  calc x = x * (x * w) := by rw [hxw, mul_one]
    _ = (x * x) * w := (mul_assoc x x w).symm
    _ = w := by rw [hx, one_mul]

private lemma conj_involution_pow {G : Type*} [Group G] {d z : G} (hd : d * d = 1) :
    ∀ m : ℕ, (d * z * d) ^ m = d * z ^ m * d
  | 0 => by rw [pow_zero, pow_zero, mul_one, hd]
  | m + 1 => by
    rw [pow_succ, conj_involution_pow hd m, pow_succ]
    calc d * z ^ m * d * (d * z * d)
      _ = d * z ^ m * (d * d) * z * d := by simp only [mul_assoc]
      _ = d * (z ^ m * z) * d := by rw [hd, mul_one]; simp only [mul_assoc]

private lemma five_eq_three_of_pow_four {G : Type*} [Group G] {a b : G}
    (ha : a * a = 1) (hb : b * b = 1) (hab : (a * b) ^ 4 = 1) :
    b * a * b * a * b = a * b * a := by
  have hab' : a * b * a * b * a * b * a * b = 1 := by
    simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hab
  calc b * a * b * a * b
    _ = (a * b * a) * (a * b * a * b * a * b * a * b) := by
        simp only [mul_assoc]
        rw [← mul_assoc a a, ha, one_mul, ← mul_assoc b b, hb, one_mul,
          ← mul_assoc a a, ha, one_mul]
    _ = a * b * a := by rw [hab', mul_one]

/-! ### Section 2: Concrete Evaluations in `SignedPerm n` -/

/-- Every signed prefix reversal in `SignedPerm n` is its own inverse. -/
@[simp, grind =]
theorem prefixReversalB_inv {n : ℕ} (i : Fin n) :
    (prefixReversalB i)⁻¹ = prefixReversalB i :=
  inv_eq_iff_mul_eq_one.mpr (prefixReversalB_mul_self i)

/-- Every type-$B$ Coxeter generator in `SignedPerm n` is its own inverse. -/
@[simp, grind =]
theorem coxeterGenB_inv {n : ℕ} (i : Fin n) :
    (coxeterGenB i)⁻¹ = coxeterGenB i :=
  inv_eq_iff_mul_eq_one.mpr (coxeterGenB_mul_self i)

private lemma val_prefixReversalB_perm {n : ℕ} (i x : Fin n) :
    ((prefixReversalB i).perm x).val = if x.val ≤ i.val then i.val - x.val else x.val := by
  rw [prefixReversalB_def, SignedPerm.signedRevRange_perm, SignedPerm.val_revRangePerm]
  simp only [Fin.le_def, Nat.zero_le, true_and, zero_add]

private lemma prefixReversalB_sign {n : ℕ} (i x : Fin n) :
    (prefixReversalB i).sign x = decide (x.val ≤ i.val) := by
  rw [prefixReversalB_def, SignedPerm.signedRevRange_sign]
  simp only [Fin.le_def, Nat.zero_le, true_and]

private lemma coxeterGenB_eq_flipGen_zero {n : ℕ} (hn : 1 ≤ n) :
    coxeterGenB ⟨0, hn⟩ = SignedPerm.flipGen ⟨0, hn⟩ := by
  rcases n with _ | m
  · omega
  · exact coxeterGenB_zero m

private lemma coxeterGenB_eq_swapGen {n : ℕ} (i : Fin n) (hi : 1 ≤ i.val) :
    coxeterGenB i = SignedPerm.swapGen ⟨i.val - 1, by have := i.isLt; omega⟩ := by
  rcases n with _ | m
  · exact i.elim0
  · let j : Fin m := ⟨i.val - 1, by have := i.isLt; omega⟩
    have heq : i = j.succ := Fin.ext (by dsimp only [j, Fin.val_succ]; omega)
    change coxeterGenB i = SignedPerm.swapGen (n := m + 1) j
    rw [heq, coxeterGenB_succ]

/-- The first signed prefix reversal $r_1$ (`prefixReversalB 0`) coincides with the sign-flip
Coxeter generator $s_0$ (`coxeterGenB 0`). -/
theorem prefixReversalB_zero_eq_coxeterGenB_zero {n : ℕ} (hn : 1 ≤ n) :
    prefixReversalB ⟨0, hn⟩ = coxeterGenB ⟨0, hn⟩ := by
  rw [coxeterGenB_eq_flipGen_zero hn]
  refine SignedPerm.ext ?_ (funext fun x ↦ ?_)
  · ext x
    simp only [val_prefixReversalB_perm, SignedPerm.flipGen_perm, Equiv.Perm.one_apply]
    split_ifs <;> omega
  · simp only [prefixReversalB_sign, SignedPerm.flipGen_sign, Fin.ext_iff]
    by_cases hx : x.val = 0 <;> simp [hx]

private lemma prefixReversalB_conj_zero {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    prefixReversalB i * prefixReversalB ⟨0, hn⟩ * prefixReversalB i =
      SignedPerm.flipGen i := by
  rw [prefixReversalB_zero_eq_coxeterGenB_zero hn, coxeterGenB_eq_flipGen_zero hn]
  refine SignedPerm.ext ?_ (funext fun x ↦ ?_)
  · ext x
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, SignedPerm.flipGen_perm,
      Equiv.Perm.one_apply, val_prefixReversalB_perm]
    split_ifs <;> omega
  · simp only [SignedPerm.mul_sign, SignedPerm.flipGen_perm, Equiv.Perm.one_apply,
      SignedPerm.flipGen_sign, prefixReversalB_sign, Fin.ext_iff]
    have hp := val_prefixReversalB_perm i x
    rw [hp]
    by_cases hle : x.val ≤ i.val
    · rw [ite_eq_left hle]
      have hle' : i.val - x.val ≤ i.val := by omega
      have h0 : (i.val - x.val = 0) ↔ (x.val = i.val) := by omega
      simp [hle, hle', h0]
    · rw [ite_eq_right hle]
      have hne0 : x.val ≠ 0 := by omega
      have hnei : x.val ≠ i.val := by omega
      simp [hle, hne0, hnei]

private lemma prefixReversalB_zero_one_zero {n : ℕ} (hn : 2 ≤ n) :
    prefixReversalB (n := n) ⟨0, by omega⟩ * prefixReversalB ⟨1, by omega⟩ *
      prefixReversalB ⟨0, by omega⟩ = coxeterGenB ⟨1, by omega⟩ := by
  rw [coxeterGenB_eq_swapGen ⟨1, by omega⟩ le_rfl]
  refine SignedPerm.ext ?_ (funext fun x ↦ ?_)
  · ext x
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, val_prefixReversalB_perm,
      SignedPerm.val_swapGen_perm]
    split_ifs <;> omega
  · simp only [SignedPerm.mul_sign, prefixReversalB_sign, SignedPerm.swapGen_sign]
    have hp0 := val_prefixReversalB_perm (n := n) ⟨0, by omega⟩ x
    have hp1 := val_prefixReversalB_perm (n := n) ⟨1, by omega⟩
      ((prefixReversalB ⟨0, by omega⟩).perm x)
    dsimp only at hp0 hp1
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ 2 ≤ x.val) with hx | hx | hx
    · simp [hp1, hp0, hx]
    · simp [hp1, hp0, hx]
    · have h0 : ¬ x.val ≤ 0 := by omega
      have h1 : ¬ x.val ≤ 1 := by omega
      simp [hp1, hp0, h0, h1]

/-- In `SignedPerm n` for $2 \le n$ and $1 \le i$, conjugating $r_1 r_2 r_1$ by $r_{i+1}$ yields
the adjacent-swap Coxeter generator $s_i$ (`coxeterGenB i`), establishing relation `(Rb9)` in
`SignedPerm n`. -/
theorem prefixReversalB_conj_zero_one_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (hi : 1 ≤ i.val) :
    prefixReversalB i * prefixReversalB ⟨0, by omega⟩ * prefixReversalB ⟨1, by omega⟩ *
      prefixReversalB ⟨0, by omega⟩ * prefixReversalB i = coxeterGenB i := by
  have hmid : prefixReversalB i * prefixReversalB ⟨0, by omega⟩ * prefixReversalB ⟨1, by omega⟩ *
      prefixReversalB ⟨0, by omega⟩ * prefixReversalB i =
      prefixReversalB i *
        (prefixReversalB ⟨0, by omega⟩ * prefixReversalB ⟨1, by omega⟩ *
          prefixReversalB ⟨0, by omega⟩) * prefixReversalB i := by
    simp only [mul_assoc]
  rw [hmid, prefixReversalB_zero_one_zero hn, coxeterGenB_eq_swapGen ⟨1, by omega⟩ le_rfl,
    coxeterGenB_eq_swapGen i hi]
  refine SignedPerm.ext ?_ (funext fun x ↦ ?_)
  · ext x
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, val_prefixReversalB_perm,
      SignedPerm.val_swapGen_perm]
    split_ifs <;> omega
  · rw [SignedPerm.mul_sign, SignedPerm.mul_sign, prefixReversalB_sign, prefixReversalB_sign,
      SignedPerm.swapGen_sign, SignedPerm.swapGen_sign, Bool.xor_false]
    have hp1 := val_prefixReversalB_perm i x
    have hp2 := SignedPerm.val_swapGen_perm (n := n) ⟨0, by omega⟩ ((prefixReversalB i).perm x)
    dsimp only at hp2
    have hiff : (((SignedPerm.swapGen (n := n) ⟨0, by omega⟩).perm
        ((prefixReversalB i).perm x)).val ≤ i.val) ↔ x.val ≤ i.val := by
      rw [hp2, hp1]
      split_ifs <;> omega
    simp only [hiff, Bool.xor_self]

private lemma val_descProdB_coxeterGenB_perm {n : ℕ} (m : ℕ) (hm : m + 1 ≤ n) (x : Fin n) :
    ((descProdB (coxeterGenB (n := n)) (m + 1) hm).perm x).val =
      if x.val = 0 then m else if x.val ≤ m then x.val - 1 else x.val := by
  induction m generalizing x with
  | zero =>
    rw [descProdB_succ, descProdB_zero, mul_one, coxeterGenB_eq_flipGen_zero hm,
      SignedPerm.flipGen_perm, Equiv.Perm.one_apply]
    split_ifs <;> omega
  | succ m ih =>
    rw [descProdB_succ, coxeterGenB_eq_swapGen ⟨m + 1, hm⟩ (by dsimp only; omega),
      SignedPerm.mul_perm, Equiv.Perm.mul_apply, SignedPerm.val_swapGen_perm]
    have hy := ih (by omega) x
    dsimp only at hy ⊢
    rw [hy]
    split_ifs <;> omega

private lemma descProdB_coxeterGenB_sign {n : ℕ} (m : ℕ) (hm : m + 1 ≤ n) (x : Fin n) :
    (descProdB (coxeterGenB (n := n)) (m + 1) hm).sign x = decide (x.val = 0) := by
  induction m with
  | zero =>
    rw [descProdB_succ, descProdB_zero, mul_one, coxeterGenB_eq_flipGen_zero hm,
      SignedPerm.flipGen_sign]
    simp [Fin.ext_iff]
  | succ m ih =>
    rw [descProdB_succ, coxeterGenB_eq_swapGen ⟨m + 1, hm⟩ (by dsimp only; omega),
      SignedPerm.mul_sign, SignedPerm.swapGen_sign, Bool.false_xor, ih (by omega)]

private lemma prefixRevProdB_coxeterGenB_aux {n : ℕ} (m : ℕ) (hm : m + 1 ≤ n) :
    prefixRevProdB (coxeterGenB (n := n)) (m + 1) hm = prefixReversalB ⟨m, hm⟩ := by
  induction m with
  | zero =>
    rw [prefixRevProdB_succ, prefixRevProdB_zero, one_mul, descProdB_succ, descProdB_zero,
      mul_one, prefixReversalB_zero_eq_coxeterGenB_zero hm]
  | succ m ih =>
    rw [prefixRevProdB_succ, ih (by omega)]
    refine SignedPerm.ext ?_ (funext fun x ↦ ?_)
    · ext x
      rw [SignedPerm.mul_perm, Equiv.Perm.mul_apply, val_prefixReversalB_perm,
        val_prefixReversalB_perm, val_descProdB_coxeterGenB_perm (m + 1) hm x]
      dsimp only
      split_ifs <;> omega
    · rw [SignedPerm.mul_sign, prefixReversalB_sign, prefixReversalB_sign,
        descProdB_coxeterGenB_sign (m + 1) hm x, val_descProdB_coxeterGenB_perm (m + 1) hm x]
      dsimp only
      rcases (by omega : x.val = 0 ∨ (1 ≤ x.val ∧ x.val ≤ m + 1) ∨ m + 2 ≤ x.val) with
        hx | ⟨hx1, hx2⟩ | hx
      · simp [hx]
      · have hne0 : x.val ≠ 0 := by omega
        have hsub : x.val - 1 ≤ m := by omega
        simp [hne0, hx2, hsub]
      · have hne0 : x.val ≠ 0 := by omega
        have hnot1 : ¬ x.val ≤ m + 1 := by omega
        have hnot2 : ¬ x.val ≤ m := by omega
        simp [hne0, hnot1, hnot2]

/-- In `SignedPerm n`, the type-$B$ Coxeter rewrite product
`prefixRevProdB coxeterGenB (i.val + 1)` evaluates to the signed prefix reversal
`prefixReversalB i`. -/
theorem prefixRevProdB_coxeterGenB {n : ℕ} (i : Fin n) :
    prefixRevProdB (coxeterGenB (n := n)) (i.val + 1) (by have := i.isLt; omega) =
      prefixReversalB i :=
  prefixRevProdB_coxeterGenB_aux i.val (by have := i.isLt; omega)

private lemma coxeterGenB_comm_prefixReversalB {n : ℕ} (i j : Fin n) (hij : i.val + 2 ≤ j.val) :
    coxeterGenB j * prefixReversalB i = prefixReversalB i * coxeterGenB j := by
  rw [coxeterGenB_eq_swapGen j (by omega)]
  refine SignedPerm.ext ?_ (funext fun x ↦ ?_)
  · ext x
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, val_prefixReversalB_perm,
      SignedPerm.val_swapGen_perm]
    split_ifs <;> omega
  · rw [SignedPerm.mul_sign, SignedPerm.mul_sign, prefixReversalB_sign, prefixReversalB_sign,
      SignedPerm.swapGen_sign, SignedPerm.swapGen_sign, Bool.false_xor, Bool.xor_false]
    have hp := SignedPerm.val_swapGen_perm (n := n) ⟨j.val - 1, by have := j.isLt; omega⟩ x
    dsimp only at hp
    have hiff : (((SignedPerm.swapGen (n := n) ⟨j.val - 1, by have := j.isLt; omega⟩).perm x).val ≤
        i.val) ↔ x.val ≤ i.val := by
      rw [hp]; split_ifs <;> omega
    simp only [hiff]

private lemma coxeterGenB_mul_prefixReversalB_eq {n : ℕ} (k : ℕ) (hk : 1 ≤ k) (ℓ : ℕ)
    (hkℓ : k + 1 ≤ ℓ) (hℓ : ℓ ≤ n) :
    coxeterGenB (n := n) ⟨k, by omega⟩ * prefixReversalB ⟨ℓ - 1, by omega⟩ =
      prefixReversalB ⟨ℓ - 1, by omega⟩ * coxeterGenB ⟨ℓ - k, by omega⟩ := by
  rw [coxeterGenB_eq_swapGen ⟨k, by omega⟩ hk,
    coxeterGenB_eq_swapGen ⟨ℓ - k, by omega⟩ (by dsimp only; omega)]
  refine SignedPerm.ext ?_ (funext fun x ↦ ?_)
  · ext x
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, val_prefixReversalB_perm,
      SignedPerm.val_swapGen_perm]
    split_ifs <;> omega
  · rw [SignedPerm.mul_sign, SignedPerm.mul_sign, prefixReversalB_sign, prefixReversalB_sign,
      SignedPerm.swapGen_sign, SignedPerm.swapGen_sign, Bool.false_xor, Bool.xor_false]
    have hp := SignedPerm.val_swapGen_perm (n := n) ⟨ℓ - k - 1, by omega⟩ x
    dsimp only at hp ⊢
    have hiff : (((SignedPerm.swapGen (n := n) ⟨ℓ - k - 1, by omega⟩).perm x).val ≤ ℓ - 1) ↔
        x.val ≤ ℓ - 1 := by
      rw [hp]; split_ifs <;> omega
    simp only [hiff]

private lemma prefixReversalB_two_three_pow_three {n : ℕ} (hn : 3 ≤ n) :
    (prefixReversalB (n := n) ⟨1, by omega⟩ * prefixReversalB ⟨2, by omega⟩) ^ 3 =
      ⟨1, fun x ↦ decide (x.val ≤ 2)⟩ := by
  let u : SignedPerm n := prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨2, by omega⟩
  have hu_perm : ∀ x : Fin n, (u.perm x).val =
      if x.val = 0 then 2 else if x.val = 1 then 0 else if x.val = 2 then 1 else x.val := by
    intro x
    simp only [u, SignedPerm.mul_perm, Equiv.Perm.mul_apply, val_prefixReversalB_perm]
    split_ifs <;> omega
  have hu_sign : ∀ x : Fin n, u.sign x = decide (x.val = 0) := by
    intro x
    simp only [u, SignedPerm.mul_sign, prefixReversalB_sign]
    have hp := val_prefixReversalB_perm (n := n) ⟨2, by omega⟩ x
    dsimp only at hp
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ 3 ≤ x.val) with hx | hx | hx | hx
    · simp [hp, hx]
    · simp [hp, hx]
    · simp [hp, hx]
    · have hnot2 : ¬ x.val ≤ 2 := by omega
      have hnot1 : ¬ x.val ≤ 1 := by omega
      have hne0 : x.val ≠ 0 := by omega
      simp [hp, hnot2, hnot1, hne0]
  change u ^ 3 = _
  have hpow3 : u ^ 3 = u * u * u := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  rw [hpow3]
  refine SignedPerm.ext ?_ (funext fun x ↦ ?_)
  · ext x
    simp only [SignedPerm.mul_perm, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    have h1 := hu_perm x
    have h2 := hu_perm (u.perm x)
    have h3 := hu_perm (u.perm (u.perm x))
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ 3 ≤ x.val) with hx | hx | hx | hx
    · simp [h3, h2, h1, hx]
    · simp [h3, h2, h1, hx]
    · simp [h3, h2, h1, hx]
    · have hne0 : x.val ≠ 0 := by omega
      have hne1 : x.val ≠ 1 := by omega
      have hne2 : x.val ≠ 2 := by omega
      simp [h3, h2, h1, hne0, hne1, hne2]
  · simp only [SignedPerm.mul_sign, hu_sign]
    have h1 := hu_perm x
    have h2 := hu_perm (u.perm x)
    rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ 3 ≤ x.val) with hx | hx | hx | hx
    · simp [h2, h1, hx]
    · simp [h2, h1, hx]
    · simp [h2, h1, hx]
    · have hne0 : x.val ≠ 0 := by omega
      have hne1 : x.val ≠ 1 := by omega
      have hne2 : x.val ≠ 2 := by omega
      have hnot2 : ¬ x.val ≤ 2 := by omega
      simp [h2, h1, hne0, hne1, hne2, hnot2]

private lemma prefixReversalB_mul_succ_eq_descProdB {n : ℕ} (m : ℕ) (hm : m + 2 ≤ n) :
    prefixReversalB (n := n) ⟨m, by omega⟩ * prefixReversalB ⟨m + 1, hm⟩ =
      descProdB coxeterGenB (m + 2) hm := by
  rw [← prefixRevProdB_coxeterGenB_aux (m + 1) hm, prefixRevProdB_succ,
    prefixRevProdB_coxeterGenB_aux m (by omega), ← mul_assoc, prefixReversalB_mul_self, one_mul]

private lemma prefixReversalB_two_three_two_one {n : ℕ} (hn : 3 ≤ n) :
    prefixReversalB (n := n) ⟨1, by omega⟩ * prefixReversalB ⟨2, by omega⟩ *
      prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ =
        coxeterGenB ⟨2, by omega⟩ := by
  have hr23 := prefixReversalB_mul_succ_eq_descProdB (n := n) 1 (by omega)
  have hr12 := prefixReversalB_mul_succ_eq_descProdB (n := n) 0 (by omega)
  have hr21 : prefixReversalB (n := n) ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ =
      coxeterGenB ⟨0, by omega⟩ * coxeterGenB ⟨1, by omega⟩ := by
    calc prefixReversalB (n := n) ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩
      _ = (prefixReversalB ⟨0, by omega⟩ * prefixReversalB ⟨1, by omega⟩)⁻¹ := by
          rw [mul_inv_rev, prefixReversalB_inv, prefixReversalB_inv]
      _ = coxeterGenB ⟨0, by omega⟩ * coxeterGenB ⟨1, by omega⟩ := by
          rw [hr12]; simp [descProdB_succ, descProdB_zero]
  calc prefixReversalB (n := n) ⟨1, by omega⟩ * prefixReversalB ⟨2, by omega⟩ *
        prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩
    _ = (prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨2, by omega⟩) *
          (prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩) := by
        simp only [mul_assoc]
    _ = coxeterGenB ⟨2, by omega⟩ * coxeterGenB ⟨1, by omega⟩ *
          (coxeterGenB ⟨0, by omega⟩ * coxeterGenB ⟨0, by omega⟩) * coxeterGenB ⟨1, by omega⟩ := by
        rw [hr23, hr21]; simp only [descProdB_succ, descProdB_zero, mul_one, mul_assoc]
    _ = coxeterGenB ⟨2, by omega⟩ := by simp [mul_assoc]

/-- Every relator in `prefixReversalRelatorsB n` (`(Rb1)`–`(Rb8)`) evaluates to `1` in
`SignedPerm n` under `prefixReversalB`. -/
theorem lift_prefixReversalB_eq_one (n : ℕ) {w : FreeGroup (Fin n)}
    (hw : w ∈ prefixReversalRelatorsB n) :
    FreeGroup.lift (prefixReversalB (n := n)) w = 1 := by
  rw [prefixReversalRelatorsB_def] at hw
  rcases hw with (((((((⟨k, hk, rfl⟩ | ⟨h3, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) |
      ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, rfl⟩) | ⟨k, hk, ℓ, hℓ, rfl⟩)
  · simp [rWordB_def, sq]
  · simp only [rWordB_def, map_pow, map_mul, FreeGroup.lift_apply_of]
    have h6 : (prefixReversalB (n := n) ⟨2 - 1, by omega⟩ *
        prefixReversalB ⟨3 - 1, by omega⟩) ^ 6 =
        ((prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨2, by omega⟩) ^ 3) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h6, prefixReversalB_two_three_pow_three h3, sq]
    refine SignedPerm.ext rfl (funext fun x ↦ ?_)
    change xor (decide (x.val ≤ 2)) (decide (x.val ≤ 2)) = false
    exact Bool.xor_self _
  · simp only [Set.mem_Icc] at hk
    simp only [rWordB_def, map_pow, map_mul, FreeGroup.lift_apply_of]
    have h4 : (prefixReversalB (n := n) ⟨1 - 1, by omega⟩ *
        prefixReversalB ⟨k - 1, by omega⟩) ^ 4 =
        (prefixReversalB ⟨0, by omega⟩ *
          (prefixReversalB ⟨k - 1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
            prefixReversalB ⟨k - 1, by omega⟩)) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h4, prefixReversalB_conj_zero (by omega), prefixReversalB_zero_eq_coxeterGenB_zero,
      coxeterGenB_eq_flipGen_zero]
    exact comm_sq_eq_one (SignedPerm.flipGen_mul_self _) (SignedPerm.flipGen_mul_self _)
      (SignedPerm.flipGen_comm _ _)
  · simp only [Set.mem_Icc] at hk
    simp only [rWordB_def, map_pow, map_mul, FreeGroup.lift_apply_of]
    have h4 : (prefixReversalB (n := n) ⟨1 - 1, by omega⟩ * prefixReversalB ⟨2 - 1, by omega⟩ *
        prefixReversalB ⟨1 - 1, by omega⟩ * prefixReversalB ⟨k - 1, by omega⟩) ^ 4 =
        ((prefixReversalB ⟨0, by omega⟩ * prefixReversalB ⟨1, by omega⟩ *
            prefixReversalB ⟨0, by omega⟩) *
          (prefixReversalB ⟨k - 1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
            prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
            prefixReversalB ⟨k - 1, by omega⟩)) ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]
    rw [h4, prefixReversalB_zero_one_zero (by omega),
      prefixReversalB_conj_zero_one_zero (by omega) ⟨k - 1, by omega⟩ (by dsimp only; omega),
      coxeterGenB_eq_swapGen ⟨1, by omega⟩ le_rfl,
      coxeterGenB_eq_swapGen ⟨k - 1, by omega⟩ (by dsimp only; omega)]
    exact comm_sq_eq_one (SignedPerm.swapGen_mul_self _) (SignedPerm.swapGen_mul_self _)
      (SignedPerm.swapGen_comm (Or.inl (by dsimp only; omega)))
  · simp only [Set.mem_Icc] at hk
    simp only [rWordB_def, map_pow, map_mul, FreeGroup.lift_apply_of]
    rw [prefixReversalB_conj_zero (by omega)]
    refine comm_sq_eq_one (SignedPerm.flipGen_mul_self _) (prefixReversalB_mul_self _) ?_
    refine SignedPerm.ext (by simp) (funext fun x ↦ ?_)
    simp only [SignedPerm.mul_sign, SignedPerm.flipGen_perm, Equiv.Perm.one_apply,
      SignedPerm.flipGen_sign, prefixReversalB_sign, Fin.ext_iff]
    have hp := val_prefixReversalB_perm (n := n) ⟨1, by omega⟩ x
    dsimp only at hp ⊢
    have hiff : (((prefixReversalB (n := n) ⟨1, by omega⟩).perm x).val = k - 1) ↔
        x.val = k - 1 := by rw [hp]; split_ifs <;> omega
    simp only [hiff, Bool.xor_comm]
  · simp only [Set.mem_Icc] at hk
    simp only [rWordB_def, map_mul, FreeGroup.lift_apply_of]
    have hconj := prefixReversalB_conj_zero_one_zero (n := n) (by omega)
      ⟨k - 1, by omega⟩ (by dsimp only; omega)
    have h2321 := prefixReversalB_two_three_two_one (n := n) (by omega)
    have hsr := coxeterGenB_mul_prefixReversalB_eq (n := n) (k - 1) (by omega) (k + 1)
      (by omega) (by omega)
    have hidx1 : (⟨k + 1 - 1, by omega⟩ : Fin n) = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨k + 1 - (k - 1), by omega⟩ : Fin n) = ⟨2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx1, hidx2] at hsr
    calc prefixReversalB (n := n) ⟨k - 1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
          prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
          prefixReversalB ⟨k - 1, by omega⟩ * prefixReversalB ⟨k + 1 - 1, by omega⟩ *
          prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨2, by omega⟩ *
          prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
          prefixReversalB ⟨k + 1 - 1, by omega⟩
      _ = (prefixReversalB ⟨k - 1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
            prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
            prefixReversalB ⟨k - 1, by omega⟩) * prefixReversalB ⟨k, by omega⟩ *
          (prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨2, by omega⟩ *
            prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩) *
          prefixReversalB ⟨k, by omega⟩ := by rw [hidx1]; simp only [mul_assoc]
      _ = (coxeterGenB ⟨k - 1, by omega⟩ * prefixReversalB ⟨k, by omega⟩) *
            coxeterGenB ⟨2, by omega⟩ * prefixReversalB ⟨k, by omega⟩ := by rw [hconj, h2321]
      _ = prefixReversalB ⟨k, by omega⟩ *
            (coxeterGenB ⟨2, by omega⟩ * coxeterGenB ⟨2, by omega⟩) *
            prefixReversalB ⟨k, by omega⟩ := by rw [hsr]; simp only [mul_assoc]
      _ = 1 := by simp
  · simp only [Set.mem_Icc] at hk
    simp only [rWordB_def, map_mul, FreeGroup.lift_apply_of]
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    have hidx1 : (⟨t + 2 + 1 - 1, by omega⟩ : Fin n) = ⟨t + 2, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨t + 2 - 1, by omega⟩ : Fin n) = ⟨t + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hidx3 : (⟨t + 2 - 1 - 1, by omega⟩ : Fin n) = ⟨t, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx1, hidx2, hidx3,
      prefixReversalB_conj_zero_one_zero (by omega) ⟨t + 2, by omega⟩ (by dsimp only; omega)]
    have hstep1 := prefixReversalB_mul_succ_eq_descProdB (n := n) t (by omega)
    have hstep2 := prefixReversalB_mul_succ_eq_descProdB (n := n) (t + 1) (by omega)
    have hstep : coxeterGenB (n := n) ⟨t + 2, by omega⟩ *
        (prefixReversalB ⟨t, by omega⟩ * prefixReversalB ⟨t + 1, by omega⟩) =
        prefixReversalB ⟨t + 1, by omega⟩ * prefixReversalB ⟨t + 2, by omega⟩ := by
      rw [hstep2, descProdB_succ, ← hstep1]
    calc coxeterGenB (n := n) ⟨t + 2, by omega⟩ * prefixReversalB ⟨t, by omega⟩ *
          prefixReversalB ⟨t + 1, by omega⟩ * prefixReversalB ⟨t + 2, by omega⟩ *
          prefixReversalB ⟨t + 1, by omega⟩
      _ = (coxeterGenB ⟨t + 2, by omega⟩ *
            (prefixReversalB ⟨t, by omega⟩ * prefixReversalB ⟨t + 1, by omega⟩)) *
            prefixReversalB ⟨t + 2, by omega⟩ * prefixReversalB ⟨t + 1, by omega⟩ := by
          simp only [mul_assoc]
      _ = 1 := by rw [hstep]; simp [mul_assoc]
  · simp only [Set.mem_Icc] at hk hℓ
    simp only [rWordB_def, map_mul, FreeGroup.lift_apply_of]
    have hconj1 := prefixReversalB_conj_zero_one_zero (n := n) (by omega)
      ⟨k - 1, by omega⟩ (by dsimp only; omega)
    have hconj2 := prefixReversalB_conj_zero_one_zero (n := n) (by omega)
      ⟨ℓ - k + 2 - 1, by omega⟩ (by dsimp only; omega)
    have hsr := coxeterGenB_mul_prefixReversalB_eq (n := n) (k - 1) (by omega) ℓ
      (by omega) hℓ.2
    have hidx : (⟨ℓ - k + 2 - 1, by omega⟩ : Fin n) = ⟨ℓ - (k - 1), by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    calc prefixReversalB (n := n) ⟨k - 1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
          prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
          prefixReversalB ⟨k - 1, by omega⟩ * prefixReversalB ⟨ℓ - 1, by omega⟩ *
          prefixReversalB ⟨ℓ - k + 2 - 1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
          prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
          prefixReversalB ⟨ℓ - k + 2 - 1, by omega⟩ * prefixReversalB ⟨ℓ - 1, by omega⟩
      _ = (prefixReversalB ⟨k - 1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
            prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
            prefixReversalB ⟨k - 1, by omega⟩) * prefixReversalB ⟨ℓ - 1, by omega⟩ *
          (prefixReversalB ⟨ℓ - k + 2 - 1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
            prefixReversalB ⟨1, by omega⟩ * prefixReversalB ⟨0, by omega⟩ *
            prefixReversalB ⟨ℓ - k + 2 - 1, by omega⟩) *
          prefixReversalB ⟨ℓ - 1, by omega⟩ := by simp only [mul_assoc]
      _ = prefixReversalB ⟨ℓ - 1, by omega⟩ *
            (coxeterGenB ⟨ℓ - (k - 1), by omega⟩ * coxeterGenB ⟨ℓ - (k - 1), by omega⟩) *
            prefixReversalB ⟨ℓ - 1, by omega⟩ := by
          rw [hconj1, hconj2, hidx, hsr]; simp only [mul_assoc]
      _ = 1 := by simp

/-! ### Section 3: Algebraic Consequences of `(Rb1)`–`(Rb8)` and Transition Identities -/

private lemma rWordB_sq_mem {n : ℕ} (k : ℕ) (hk : 1 ≤ k ∧ k ≤ n) :
    (rWordB (n := n) k hk) ^ 2 ∈ prefixReversalRelatorsB n := by
  rw [prefixReversalRelatorsB_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl
    ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordB_two_three_mem {n : ℕ} (h3 : 3 ≤ n) :
    (rWordB (n := n) 2 (by omega) * rWordB 3 (by omega)) ^ 6 ∈ prefixReversalRelatorsB n := by
  rw [prefixReversalRelatorsB_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨h3, rfl⟩

private lemma rWordB_one_k_mem {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n) :
    (rWordB (n := n) 1 (by omega) * rWordB k (by omega)) ^ 4 ∈ prefixReversalRelatorsB n := by
  rw [prefixReversalRelatorsB_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordB_four_mem {n : ℕ} (k : ℕ) (hk : 4 ≤ k ∧ k ≤ n) :
    (rWordB (n := n) 1 (by omega) * rWordB 2 (by omega) * rWordB 1 (by omega) *
      rWordB k (by omega)) ^ 4 ∈ prefixReversalRelatorsB n := by
  rw [prefixReversalRelatorsB_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordB_five_mem {n : ℕ} (k : ℕ) (hk : 3 ≤ k ∧ k ≤ n) :
    (rWordB (n := n) k (by omega) * rWordB 1 (by omega) * rWordB k (by omega) *
      rWordB 2 (by omega)) ^ 2 ∈ prefixReversalRelatorsB n := by
  rw [prefixReversalRelatorsB_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordB_six_mem {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n - 1) :
    rWordB (n := n) k (by omega) * rWordB 1 (by omega) * rWordB 2 (by omega) *
      rWordB 1 (by omega) * rWordB k (by omega) * rWordB (k + 1) (by omega) *
      rWordB 2 (by omega) * rWordB 3 (by omega) * rWordB 2 (by omega) *
      rWordB 1 (by omega) * rWordB (k + 1) (by omega) ∈ prefixReversalRelatorsB n := by
  rw [prefixReversalRelatorsB_def]
  exact Or.inl <| Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordB_seven_mem {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n - 1) :
    rWordB (n := n) (k + 1) (by omega) * rWordB 1 (by omega) * rWordB 2 (by omega) *
      rWordB 1 (by omega) * rWordB (k + 1) (by omega) * rWordB (k - 1) (by omega) *
      rWordB k (by omega) * rWordB (k + 1) (by omega) *
      rWordB k (by omega) ∈ prefixReversalRelatorsB n := by
  rw [prefixReversalRelatorsB_def]
  exact Or.inl <| Or.inr ⟨k, Set.mem_Icc.mpr hk, rfl⟩

private lemma rWordB_eight_mem {n : ℕ} (k : ℕ) (hk : 2 ≤ k ∧ k ≤ n - 2) (ℓ : ℕ)
    (hℓ : k + 2 ≤ ℓ ∧ ℓ ≤ n) :
    rWordB (n := n) k (by omega) * rWordB 1 (by omega) * rWordB 2 (by omega) *
      rWordB 1 (by omega) * rWordB k (by omega) * rWordB ℓ (by omega) *
      rWordB (ℓ - k + 2) (by omega) * rWordB 1 (by omega) * rWordB 2 (by omega) *
      rWordB 1 (by omega) * rWordB (ℓ - k + 2) (by omega) *
      rWordB ℓ (by omega) ∈ prefixReversalRelatorsB n := by
  rw [prefixReversalRelatorsB_def]
  exact Or.inr ⟨k, Set.mem_Icc.mpr hk, ℓ, Set.mem_Icc.mpr hℓ, rfl⟩

/-- For $3 < n$, any family `r : Fin n → G` satisfying the prefix-reversal relators `(Rb1)`–`(Rb8)`
(`prefixReversalRelatorsB n`) satisfies $(r_2 r_3 r_1)^3 = 1$. -/
theorem prefixReversalB_two_three_one_pow_three {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r : Fin n → G)
    (hr_rel : ∀ w ∈ prefixReversalRelatorsB n, FreeGroup.lift r w = 1) :
    (r ⟨1, by omega⟩ * r ⟨2, by omega⟩ * r ⟨0, by omega⟩) ^ 3 = 1 := by
  set a := r ⟨0, by omega⟩
  set b := r ⟨1, by omega⟩
  set c := r ⟨2, by omega⟩
  have ha2 : a * a = 1 := by
    simpa [rWordB_def, sq, a] using hr_rel _ (rWordB_sq_mem 1 ⟨le_rfl, by omega⟩)
  have hb2 : b * b = 1 := by
    simpa [rWordB_def, sq, b] using hr_rel _ (rWordB_sq_mem 2 ⟨by omega, by omega⟩)
  have hc2 : c * c = 1 := by
    simpa [rWordB_def, sq, c] using hr_rel _ (rWordB_sq_mem 3 ⟨by omega, by omega⟩)
  have hab4_pow : (a * b) ^ 4 = 1 := by
    simpa [rWordB_def, a, b] using hr_rel _ (rWordB_one_k_mem 2 ⟨le_rfl, by omega⟩)
  have hab4 : a * b * a * b * a * b * a * b = 1 := by
    simpa [pow_succ, pow_zero, one_mul, mul_assoc] using hab4_pow
  have hbaba : b * a * b * a * b = a * b * a := five_eq_three_of_pow_four ha2 hb2 hab4_pow
  have hc_alt : c * b * c * b * c * b * c * b * c * b * c = b := by
    have hbc6 : b * (c * b * c * b * c * b * c * b * c * b * c) = 1 := by
      simpa [rWordB_def, pow_succ, pow_zero, one_mul, mul_assoc, b, c] using
        hr_rel _ (rWordB_two_three_mem (by omega))
    exact (eq_of_involution_mul_eq_one hb2 hbc6).symm
  have hbca : b * c * a = a * b * a * b * c * b * c * b := by
    have h6 : b * (a * b * a * b * c * b * c * b) * (a * c) = 1 := by
      simpa [rWordB_def, mul_assoc, a, b, c] using hr_rel _ (rWordB_six_mem 2 ⟨le_rfl, by omega⟩)
    calc b * c * a
      _ = b * (b * (a * b * a * b * c * b * c * b) * (a * c)) * (c * a) := by
          rw [h6, mul_one, mul_assoc]
      _ = (b * b) * (a * b * a * b * c * b * c * b) * (a * (c * c) * a) := by simp only [mul_assoc]
      _ = a * b * a * b * c * b * c * b := by rw [hb2, one_mul, hc2, mul_one, ha2, mul_one]
  have hcba : c * b * c * a = a * c * b * c := by
    have h5 : (c * a * c) * (b * c * a * c * b) = 1 := by
      simpa [rWordB_def, sq, mul_assoc, a, b, c] using
        hr_rel _ (rWordB_five_mem 3 ⟨le_rfl, by omega⟩)
    have hcac_sq : (c * a * c) * (c * a * c) = 1 := by
      rw [← sq, conj_involution_pow hc2 2, sq, ha2, mul_one, hc2]
    have hconj := eq_of_involution_mul_eq_one hcac_sq h5
    calc c * b * c * a
      _ = c * (b * c * a * c * b) * (b * c) := by
          simp only [mul_assoc]; rw [← mul_assoc b b, hb2, one_mul, hc2, mul_one]
      _ = (c * c) * a * c * (b * c) := by rw [← hconj]; simp only [mul_assoc]
      _ = a * c * b * c := by rw [hc2, one_mul]; simp only [mul_assoc]
  have hmid : (c * b * c * a) * b * (a * c * b * c) * a * b * (a * c * b * c) =
      (a * c * b * c) * b * (c * b * c * a) * a * b * (c * b * c * a) := by
    have h1 := congrArg (· * b) hcba
    have h2 := congrArg₂ (· * ·) h1 hcba.symm
    have h3 := congrArg (fun x ↦ x * a * b) h2
    exact congrArg₂ (· * ·) h3 hcba.symm
  calc (b * c * a) ^ 3
    _ = (b * c * a) * (b * c * a) * (b * c * a) := by simp only [pow_succ, pow_zero, one_mul]
    _ = (a * b * a * b * c * b * c * b) * (a * b * a * b * c * b * c * b) *
          (a * b * a * b * c * b * c * b) := by rw [hbca]
    _ = a * b * a * b * c * b * c * (b * a * b * a * b) * c * b * c *
          (b * a * b * a * b) * c * b * c * b := by simp only [mul_assoc]
    _ = a * b * a * b *
          ((c * b * c * a) * b * (a * c * b * c) * a * b * (a * c * b * c)) * b := by
        rw [hbaba]; simp only [mul_assoc]
    _ = a * b * a * b * a * c * b * c * b * c * b * c * (a * a) * b *
          c * b * c * a * b := by rw [hmid]; simp only [mul_assoc]
    _ = a * b * a * b * a * (c * b * c * b * c * b * c * b * c * b * c) * a * b := by
        rw [ha2, mul_one]; simp only [mul_assoc]
    _ = a * b * a * b * a * b * a * b := by rw [hc_alt]
    _ = 1 := hab4

/-- Type-$B$ transition identity: for $3 < n$ and $k \in [1, n]$, if `r` satisfies
`prefixReversalRelatorsB n` (`(Rb1)`–`(Rb8)`), $s_0 = r_1$, and
$s_i = r_{i+1} r_1 r_2 r_1 r_{i+1}$ for $i \in [1, n - 1]$, then
$r_k = s_0 (s_1 s_0) \cdots (s_{k-1} \cdots s_0)$. -/
theorem transitionB_prefixReversal_eq {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r s : Fin n → G)
    (hr_rel : ∀ w ∈ prefixReversalRelatorsB n, FreeGroup.lift r w = 1)
    (hs0 : s ⟨0, by omega⟩ = r ⟨0, by omega⟩)
    (hs : ∀ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 1)),
      s ⟨i, by simp [Set.mem_Icc] at hi; omega⟩ =
        r ⟨i, by simp [Set.mem_Icc] at hi; omega⟩ * r ⟨0, by omega⟩ * r ⟨1, by omega⟩ *
          r ⟨0, by omega⟩ * r ⟨i, by simp [Set.mem_Icc] at hi; omega⟩)
    (k : ℕ) (hk : k ∈ Set.Icc 1 n) :
    r ⟨k - 1, by simp [Set.mem_Icc] at hk; omega⟩ =
      prefixRevProdB s k (by simp [Set.mem_Icc] at hk; omega) := by
  have hmul_self : ∀ idx : Fin n, r idx * r idx = 1 := fun idx ↦ by
    simpa [rWordB_def, sq] using
      hr_rel _ (rWordB_sq_mem (idx.val + 1) ⟨by omega, by have := idx.isLt; omega⟩)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hk' := Set.mem_Icc.mp hk
    rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with rfl | rfl | hk3
    · simp only [Nat.sub_self, prefixRevProdB_succ, prefixRevProdB_zero, descProdB_succ,
        descProdB_zero, one_mul, mul_one, hs0]
    · simp only [prefixRevProdB_succ, prefixRevProdB_zero, descProdB_succ, descProdB_zero,
        one_mul, mul_one]
      rw [hs0, hs 1 (Set.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
      set a := r ⟨0, by omega⟩
      set b := r ⟨1, by omega⟩
      have ha2 : a * a = 1 := hmul_self ⟨0, by omega⟩
      have hb2 : b * b = 1 := hmul_self ⟨1, by omega⟩
      have hab4 : (a * b) ^ 4 = 1 := by
        simpa [rWordB_def, a, b] using hr_rel _ (rWordB_one_k_mem 2 ⟨le_rfl, by omega⟩)
      have hbaba : b * a * b * a * b = a * b * a := five_eq_three_of_pow_four ha2 hb2 hab4
      calc b
        _ = (a * a) * b * (a * a) := by rw [ha2, one_mul, mul_one]
        _ = a * ((a * b * a) * a) := by simp only [mul_assoc]
        _ = a * ((b * a * b * a * b) * a) := by rw [← hbaba]
    · obtain ⟨t, rfl⟩ : ∃ t, k = t + 3 := ⟨k - 3, by omega⟩
      have ih1 := ih (t + 2) (by omega) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      have ih2 := ih (t + 1) (by omega) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
      have ht21 : (⟨t + 2 - 1, by omega⟩ : Fin n) = ⟨t + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have ht31 : (⟨t + 3 - 1, by omega⟩ : Fin n) = ⟨t + 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [Nat.add_sub_cancel] at ih2
      rw [ht21] at ih1
      rw [ht31]
      have hdesc : descProdB s (t + 2) (by omega) =
          r ⟨t, by omega⟩ * r ⟨t + 1, by omega⟩ := by
        calc descProdB s (t + 2) (by omega)
          _ = r ⟨t, by omega⟩ * (r ⟨t, by omega⟩ * descProdB s (t + 2) (by omega)) := by
              rw [← mul_assoc, hmul_self, one_mul]
          _ = r ⟨t, by omega⟩ * (prefixRevProdB s (t + 1) (by omega) *
                descProdB s (t + 2) (by omega)) := by rw [ih2]
          _ = r ⟨t, by omega⟩ * r ⟨t + 1, by omega⟩ := by rw [← prefixRevProdB_succ, ← ih1]
      rw [prefixRevProdB_succ, ← ih1, descProdB_succ, ← mul_assoc, hdesc,
        hs (t + 2) (Set.mem_Icc.mpr ⟨by omega, by omega⟩)]
      have h7 := hr_rel _ (rWordB_seven_mem (t + 2) ⟨by omega, by omega⟩)
      simp only [rWordB_def, map_mul, FreeGroup.lift_apply_of] at h7
      have hidx_a : (⟨t + 2 + 1 - 1, by omega⟩ : Fin n) = ⟨t + 2, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hidx_b : (⟨t + 2 - 1 - 1, by omega⟩ : Fin n) = ⟨t, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx_a, hidx_b, ht21] at h7
      set X := r ⟨t + 2, by omega⟩ * r ⟨0, by omega⟩ * r ⟨1, by omega⟩ *
        r ⟨0, by omega⟩ * r ⟨t + 2, by omega⟩ * r ⟨t, by omega⟩ * r ⟨t + 1, by omega⟩
      have h7' : X * r ⟨t + 2, by omega⟩ * r ⟨t + 1, by omega⟩ = 1 := by
        simpa only [X, mul_assoc] using h7
      have hX : X = r ⟨t + 1, by omega⟩ * r ⟨t + 2, by omega⟩ := by
        calc X
          _ = (X * r ⟨t + 2, by omega⟩ * r ⟨t + 1, by omega⟩) *
                (r ⟨t + 1, by omega⟩ * r ⟨t + 2, by omega⟩) := by
              simp only [mul_assoc]
              rw [← mul_assoc (r ⟨t + 1, by omega⟩) (r ⟨t + 1, by omega⟩), hmul_self, one_mul,
                hmul_self, mul_one]
          _ = r ⟨t + 1, by omega⟩ * r ⟨t + 2, by omega⟩ := by rw [h7', one_mul]
      calc r ⟨t + 2, by omega⟩
        _ = r ⟨t + 1, by omega⟩ * (r ⟨t + 1, by omega⟩ * r ⟨t + 2, by omega⟩) := by
            rw [← mul_assoc, hmul_self, one_mul]
        _ = r ⟨t + 1, by omega⟩ * X := by rw [← hX]
        _ = _ := by simp only [X, mul_assoc]

/-- Adjacent-product transition corollary: under the hypotheses of `transitionB_prefixReversal_eq`,
for every $k \in [2, n]$ the product $r_{k-1} r_k$ equals the descending Coxeter block
$s_{k-1} s_{k-2} \cdots s_0$. -/
theorem transitionB_mul_succ_eq_descProdB {G : Type*} [Group G] {n : ℕ} (hn : 3 < n)
    (r s : Fin n → G)
    (hr_rel : ∀ w ∈ prefixReversalRelatorsB n, FreeGroup.lift r w = 1)
    (hs0 : s ⟨0, by omega⟩ = r ⟨0, by omega⟩)
    (hs : ∀ (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 1)),
      s ⟨i, by simp [Set.mem_Icc] at hi; omega⟩ =
        r ⟨i, by simp [Set.mem_Icc] at hi; omega⟩ * r ⟨0, by omega⟩ * r ⟨1, by omega⟩ *
          r ⟨0, by omega⟩ * r ⟨i, by simp [Set.mem_Icc] at hi; omega⟩)
    (k : ℕ) (hk : k ∈ Set.Icc 2 n) :
    r ⟨k - 2, by simp [Set.mem_Icc] at hk; omega⟩ *
      r ⟨k - 1, by simp [Set.mem_Icc] at hk; omega⟩ =
        descProdB s k (by simp [Set.mem_Icc] at hk; omega) := by
  have hk' := Set.mem_Icc.mp hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hprev := transitionB_prefixReversal_eq hn r s hr_rel hs0 hs (m + 1)
    (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hcurr := transitionB_prefixReversal_eq hn r s hr_rel hs0 hs (m + 2)
    (Set.mem_Icc.mpr ⟨by omega, hk'.2⟩)
  have hr_sq : r ⟨m, by omega⟩ * r ⟨m, by omega⟩ = 1 := by
    simpa [rWordB_def, sq] using hr_rel _ (rWordB_sq_mem (m + 1) ⟨by omega, by omega⟩)
  simp only [Nat.add_sub_cancel] at hprev
  have hidx1 : (⟨m + 2 - 2, by omega⟩ : Fin n) = ⟨m, by omega⟩ := Fin.ext (by dsimp only; omega)
  have hidx2 : (⟨m + 2 - 1, by omega⟩ : Fin n) = ⟨m + 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hidx2] at hcurr
  rw [hidx1, hidx2, hcurr, prefixRevProdB_succ, ← hprev, ← mul_assoc, hr_sq, one_mul]

/-! ### Section 4: Commutation and Index-Reversal Between $s_j$ and $r_\ell$ -/

private noncomputable def liftFromSignedPerm {G : Type*} [Group G] {n : ℕ} {s : Fin n → G}
    (hs_rel : ∀ w ∈ coxeterRelatorsB n, FreeGroup.lift s w = 1) :
    SignedPerm n →* G :=
  (PresentedGroup.toGroup hs_rel).comp (coxeterPresentedEquivSignedPerm n).symm.toMonoidHom

private lemma liftFromSignedPerm_coxeterGenB {G : Type*} [Group G] {n : ℕ} {s : Fin n → G}
    (hs_rel : ∀ w ∈ coxeterRelatorsB n, FreeGroup.lift s w = 1) (i : Fin n) :
    liftFromSignedPerm hs_rel (coxeterGenB i) = s i := by
  have heq : (coxeterPresentedEquivSignedPerm n).symm (coxeterGenB i) = PresentedGroup.of i := by
    apply (coxeterPresentedEquivSignedPerm n).injective
    simp
  simp [liftFromSignedPerm, heq]

private lemma liftFromSignedPerm_prefixReversalB {G : Type*} [Group G] {n : ℕ} {s : Fin n → G}
    (hs_rel : ∀ w ∈ coxeterRelatorsB n, FreeGroup.lift s w = 1) (i : Fin n) :
    liftFromSignedPerm hs_rel (prefixReversalB i) =
      prefixRevProdB s (i.val + 1) (by have := i.isLt; omega) := by
  rw [← prefixRevProdB_coxeterGenB i, map_prefixRevProdB]
  have hcomp : liftFromSignedPerm hs_rel ∘ coxeterGenB = s :=
    funext fun j ↦ liftFromSignedPerm_coxeterGenB hs_rel j
  rw [hcomp]

/-- Commutation between type-$B$ Coxeter generators and shorter signed prefix reversals: if `s`
satisfies `coxeterRelatorsB n` and $r_m = s_0 (s_1 s_0) \cdots (s_{m-1} \cdots s_0)$, then for
$i \in [1, n - 2]$ and $j \in [i + 1, n - 1]$ we have $s_j r_i = r_i s_j$. -/
theorem coxeterB_comm_prefixReversal {G : Type*} [Group G] {n : ℕ}
    (r s : Fin n → G)
    (hs_rel : ∀ w ∈ coxeterRelatorsB n, FreeGroup.lift s w = 1)
    (hr : ∀ idx : Fin n,
      r idx = prefixRevProdB s (idx.val + 1) (by have := idx.isLt; omega))
    (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 2)) (j : ℕ) (hj : j ∈ Set.Icc (i + 1) (n - 1)) :
    s ⟨j, by simp [Set.mem_Icc] at hj; omega⟩ *
      r ⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ =
        r ⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ *
          s ⟨j, by simp [Set.mem_Icc] at hj; omega⟩ := by
  have hi' := Set.mem_Icc.mp hi
  have hj' := Set.mem_Icc.mp hj
  rw [hr ⟨i - 1, by omega⟩]
  have hsp := coxeterGenB_comm_prefixReversalB (n := n) ⟨i - 1, by omega⟩ ⟨j, by omega⟩
    (by dsimp only; omega)
  have hmap := congrArg (liftFromSignedPerm hs_rel) hsp
  simp only [map_mul, liftFromSignedPerm_coxeterGenB, liftFromSignedPerm_prefixReversalB] at hmap
  exact hmap

/-- Specialization of `coxeterB_comm_prefixReversal` to indices $i \in [1, n - 3]$ and
$j \in [i + 2, n - 1]$ at distance at least two: $s_j r_i = r_i s_j$. -/
theorem coxeterB_comm_prefixReversal_of_add_two_le {G : Type*} [Group G] {n : ℕ}
    (r s : Fin n → G)
    (hs_rel : ∀ w ∈ coxeterRelatorsB n, FreeGroup.lift s w = 1)
    (hr : ∀ idx : Fin n,
      r idx = prefixRevProdB s (idx.val + 1) (by have := idx.isLt; omega))
    (i : ℕ) (hi : i ∈ Set.Icc 1 (n - 3)) (j : ℕ) (hj : j ∈ Set.Icc (i + 2) (n - 1)) :
    s ⟨j, by simp [Set.mem_Icc] at hj; omega⟩ *
      r ⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ =
        r ⟨i - 1, by simp [Set.mem_Icc] at hi; omega⟩ *
          s ⟨j, by simp [Set.mem_Icc] at hj; omega⟩ := by
  have hi' := Set.mem_Icc.mp hi
  have hj' := Set.mem_Icc.mp hj
  exact coxeterB_comm_prefixReversal r s hs_rel hr i (Set.mem_Icc.mpr ⟨hi'.1, by omega⟩) j
    (Set.mem_Icc.mpr ⟨by omega, hj'.2⟩)

/-- Index-reversal conjugation between type-$B$ Coxeter generators and longer signed prefix
reversals: if `s` satisfies `coxeterRelatorsB n` and
$r_m = s_0 (s_1 s_0) \cdots (s_{m-1} \cdots s_0)$, then for $k \in [1, n - 1]$ and
$\ell \in [k + 1, n]$ we have $s_k r_\ell = r_\ell s_{\ell - k}$. -/
theorem coxeterB_mul_prefixReversal_eq {G : Type*} [Group G] {n : ℕ}
    (r s : Fin n → G)
    (hs_rel : ∀ w ∈ coxeterRelatorsB n, FreeGroup.lift s w = 1)
    (hr : ∀ idx : Fin n,
      r idx = prefixRevProdB s (idx.val + 1) (by have := idx.isLt; omega))
    (k : ℕ) (hk : k ∈ Set.Icc 1 (n - 1)) (ℓ : ℕ) (hℓ : ℓ ∈ Set.Icc (k + 1) n) :
    s ⟨k, by simp [Set.mem_Icc] at hk hℓ; omega⟩ *
      r ⟨ℓ - 1, by simp [Set.mem_Icc] at hℓ; omega⟩ =
        r ⟨ℓ - 1, by simp [Set.mem_Icc] at hℓ; omega⟩ *
          s ⟨ℓ - k, by simp [Set.mem_Icc] at hk hℓ; omega⟩ := by
  have hk' := Set.mem_Icc.mp hk
  have hℓ' := Set.mem_Icc.mp hℓ
  rw [hr ⟨ℓ - 1, by omega⟩]
  have hsp := coxeterGenB_mul_prefixReversalB_eq (n := n) k hk'.1 ℓ hℓ'.1 hℓ'.2
  have hmap := congrArg (liftFromSignedPerm hs_rel) hsp
  simp only [map_mul, liftFromSignedPerm_coxeterGenB, liftFromSignedPerm_prefixReversalB] at hmap
  exact hmap

/-! ### Section 5: Tietze Equivalence and Prefix-Reversal Presentation of $B_n$ -/

/-- Free-group word dictionary `(Rb9)` expressing the type-$B$ Coxeter generators in terms of the
signed prefix reversals on `Fin n` for $2 \le n$: $s_0 = r_1$ (`0 ↦ FreeGroup.of 0`) and
$s_i = r_{i+1} r_1 r_2 r_1 r_{i+1}$ for $1 \le i$. -/
def coxeterToPrefixWordB {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : FreeGroup (Fin n) :=
  if i.val = 0 then
    FreeGroup.of ⟨0, by omega⟩
  else
    FreeGroup.of i * FreeGroup.of ⟨0, by omega⟩ * FreeGroup.of ⟨1, by omega⟩ *
      FreeGroup.of ⟨0, by omega⟩ * FreeGroup.of i

/-- Unfolding lemma for `coxeterToPrefixWordB`. -/
theorem coxeterToPrefixWordB_def {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    coxeterToPrefixWordB hn i =
      if i.val = 0 then
        FreeGroup.of ⟨0, by omega⟩
      else
        FreeGroup.of i * FreeGroup.of ⟨0, by omega⟩ * FreeGroup.of ⟨1, by omega⟩ *
          FreeGroup.of ⟨0, by omega⟩ * FreeGroup.of i := (rfl)

/-- Free-group word dictionary `(Rb10)` expressing each signed prefix reversal
$r_{i+1} = s_0 (s_1 s_0) \cdots (s_i \cdots s_0)$ in terms of the type-$B$ Coxeter generators on
`Fin n`. -/
def prefixToCoxeterWordB {n : ℕ} (i : Fin n) : FreeGroup (Fin n) :=
  prefixRevProdB FreeGroup.of (i.val + 1) (by have := i.isLt; omega)

/-- Unfolding lemma for `prefixToCoxeterWordB`. -/
theorem prefixToCoxeterWordB_def {n : ℕ} (i : Fin n) :
    prefixToCoxeterWordB i =
      prefixRevProdB FreeGroup.of (i.val + 1) (by have := i.isLt; omega) := (rfl)

private lemma lift_coxeterGenB_comp_lift_prefixToCoxeterWordB (n : ℕ) :
    (FreeGroup.lift (coxeterGenB (n := n))).comp (FreeGroup.lift prefixToCoxeterWordB) =
      FreeGroup.lift prefixReversalB :=
  FreeGroup.ext_hom _ _ fun i ↦ by
    simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, prefixToCoxeterWordB_def,
      map_prefixRevProdB]
    have hcomp : FreeGroup.lift (coxeterGenB (n := n)) ∘ FreeGroup.of = coxeterGenB :=
      funext fun _ ↦ FreeGroup.lift_apply_of
    rw [hcomp, prefixRevProdB_coxeterGenB]

/-- For $3 < n$, substituting `coxeterToPrefixWordB` (`(Rb9)`) into every Coxeter relator in
`coxeterRelatorsB n` (`(Cb1)`–`(Cb4)`) produces a consequence in the normal closure of
`prefixReversalRelatorsB n` (`(Rb1)`–`(Rb8)`). -/
theorem coxeterRelatorsB_mem_normalClosure_prefixReversalRelatorsB {n : ℕ} (hn : 3 < n) :
    ∀ w ∈ coxeterRelatorsB n,
      FreeGroup.lift (coxeterToPrefixWordB (by omega)) w ∈
        Subgroup.normalClosure (prefixReversalRelatorsB n) := by
  let Q := PresentedGroup (prefixReversalRelatorsB n)
  let r : Fin n → Q := PresentedGroup.of
  let s : Fin n → Q := fun i ↦
    if i.val = 0 then r ⟨0, by omega⟩
    else r i * r ⟨0, by omega⟩ * r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r i
  have hlift_eq_mk : FreeGroup.lift r = PresentedGroup.mk (prefixReversalRelatorsB n) :=
    FreeGroup.ext_hom _ _ fun _ ↦ rfl
  have hr_rel : ∀ w ∈ prefixReversalRelatorsB n, FreeGroup.lift r w = 1 := fun w hw ↦ by
    rw [hlift_eq_mk]; exact PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hw)
  have hr_sq : ∀ i : Fin n, r i * r i = 1 := fun i ↦ by
    simpa [rWordB_def, sq] using
      hr_rel _ (rWordB_sq_mem (i.val + 1) ⟨by omega, by have := i.isLt; omega⟩)
  have hr_inv : ∀ i : Fin n, (r i)⁻¹ = r i := fun i ↦ inv_eq_of_mul_eq_one_right (hr_sq i)
  let u010 : Q := r ⟨0, by omega⟩ * r ⟨1, by omega⟩ * r ⟨0, by omega⟩
  have hu010_sq : u010 * u010 = 1 := by
    rw [← sq, conj_involution_pow (hr_sq _) 2, sq, hr_sq, mul_one, hr_sq]
  have hs_sq : ∀ i : Fin n, s i * s i = 1 := fun i ↦ by
    dsimp only [s]
    split_ifs with hi0
    · exact hr_sq ⟨0, by omega⟩
    · have heq : r i * r ⟨0, by omega⟩ * r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r i =
          r i * u010 * r i := by simp only [u010, mul_assoc]
      rw [heq, ← sq, conj_involution_pow (hr_sq i) 2, sq, hu010_sq, mul_one, hr_sq]
  have hs0 : s ⟨0, by omega⟩ = r ⟨0, by omega⟩ := by simp [s]
  have hs_pos : ∀ i : Fin n, 1 ≤ i.val →
      s i = r i * r ⟨0, by omega⟩ * r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r i := fun i hi ↦ by
    dsimp only [s]; rw [ite_eq_right (by omega)]
  have hmk_lift : (PresentedGroup.mk (prefixReversalRelatorsB n)).comp
      (FreeGroup.lift (coxeterToPrefixWordB (by omega))) = FreeGroup.lift s :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, coxeterToPrefixWordB_def, s]
      split_ifs <;> simp [r, PresentedGroup.of]
  intro w hw
  rw [← PresentedGroup.mk_eq_one_iff]
  change ((PresentedGroup.mk (prefixReversalRelatorsB n)).comp
    (FreeGroup.lift (coxeterToPrefixWordB (by omega)))) w = 1
  rw [hmk_lift]
  rw [coxeterRelatorsB_def] at hw
  rcases hw with (((⟨i, hi, rfl⟩ | ⟨_, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, j, hj, rfl⟩)
  · simp [sq, hs_sq]
  · simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    rw [hs0, hs_pos ⟨1, by omega⟩ le_rfl]
    set a := r ⟨0, by omega⟩
    set b := r ⟨1, by omega⟩
    have hab4 : (a * b) ^ 4 = 1 := by
      simpa [rWordB_def, a, b] using hr_rel _ (rWordB_one_k_mem 2 ⟨le_rfl, by omega⟩)
    have hprod : a * (b * a * b * a * b) = (a * b)⁻¹ := by
      rw [five_eq_three_of_pow_four (hr_sq _) (hr_sq _) hab4, ← mul_assoc, ← mul_assoc,
        hr_sq, one_mul, mul_inv_rev, hr_inv, hr_inv]
    rw [hprod, inv_pow, hab4, inv_one]
  · simp only [Set.mem_Icc] at hi
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    have h6 := hr_rel _ (rWordB_six_mem (i + 1) ⟨by omega, by omega⟩)
    simp only [rWordB_def, map_mul, FreeGroup.lift_apply_of] at h6
    have hidx1 : (⟨i + 1 - 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ := Fin.ext (by dsimp only; omega)
    have hidx2 : (⟨i + 1 + 1 - 1, by omega⟩ : Fin n) = ⟨i + 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hidx1, hidx2] at h6
    let W : Q := r ⟨i + 1, by omega⟩ * r ⟨1, by omega⟩ * r ⟨2, by omega⟩ *
      r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r ⟨i + 1, by omega⟩
    have hsi_eq : s ⟨i, by omega⟩ = W := eq_of_involution_mul_eq_one (hs_sq _) <| by
      rw [hs_pos ⟨i, by omega⟩ hi.1]; simpa only [W, mul_assoc] using h6
    rw [hsi_eq, hs_pos ⟨i + 1, by omega⟩ (by dsimp only; omega)]
    have hprod : W * (r ⟨i + 1, by omega⟩ * r ⟨0, by omega⟩ * r ⟨1, by omega⟩ *
        r ⟨0, by omega⟩ * r ⟨i + 1, by omega⟩) =
        r ⟨i + 1, by omega⟩ * (r ⟨1, by omega⟩ * r ⟨2, by omega⟩ * r ⟨0, by omega⟩) *
          r ⟨i + 1, by omega⟩ := by
      dsimp only [W]
      calc r ⟨i + 1, by omega⟩ * r ⟨1, by omega⟩ * r ⟨2, by omega⟩ *
            r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r ⟨i + 1, by omega⟩ *
            (r ⟨i + 1, by omega⟩ * r ⟨0, by omega⟩ * r ⟨1, by omega⟩ *
              r ⟨0, by omega⟩ * r ⟨i + 1, by omega⟩)
        _ = r ⟨i + 1, by omega⟩ * r ⟨1, by omega⟩ * r ⟨2, by omega⟩ * r ⟨1, by omega⟩ *
              r ⟨0, by omega⟩ * (r ⟨i + 1, by omega⟩ * r ⟨i + 1, by omega⟩) * r ⟨0, by omega⟩ *
              r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r ⟨i + 1, by omega⟩ := by simp only [mul_assoc]
        _ = r ⟨i + 1, by omega⟩ * r ⟨1, by omega⟩ * r ⟨2, by omega⟩ * r ⟨1, by omega⟩ *
              (r ⟨0, by omega⟩ * r ⟨0, by omega⟩) * r ⟨1, by omega⟩ * r ⟨0, by omega⟩ *
              r ⟨i + 1, by omega⟩ := by rw [hr_sq, mul_one]; simp only [mul_assoc]
        _ = r ⟨i + 1, by omega⟩ * r ⟨1, by omega⟩ * r ⟨2, by omega⟩ *
              (r ⟨1, by omega⟩ * r ⟨1, by omega⟩) * r ⟨0, by omega⟩ * r ⟨i + 1, by omega⟩ := by
            rw [hr_sq, mul_one]; simp only [mul_assoc]
        _ = _ := by rw [hr_sq, mul_one]; simp only [mul_assoc]
    rw [hprod, conj_involution_pow (hr_sq _) 3,
      prefixReversalB_two_three_one_pow_three hn r hr_rel, mul_one, hr_sq]
  · simp only [Set.mem_Icc] at hi hj
    simp only [map_pow, map_mul, FreeGroup.lift_apply_of]
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · rw [hs0, hs_pos ⟨j, by omega⟩ (by dsimp only; omega)]
      set a := r ⟨0, by omega⟩
      set b := r ⟨1, by omega⟩
      set d := r ⟨j, by omega⟩
      have had4 : (a * d) ^ 4 = 1 := by
        have h := hr_rel _ (rWordB_one_k_mem (j + 1) ⟨by omega, by omega⟩)
        have hidx : (⟨j + 1 - 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [rWordB_def, rWordB_def, hidx] at h
        simpa [a, d] using h
      have hada : a * d * a = d * a * d * a * d :=
        (five_eq_three_of_pow_four (hr_sq ⟨0, by omega⟩ : a * a = 1)
          (hr_sq ⟨j, by omega⟩ : d * d = 1) had4).symm
      have h5 : (d * a * d * b) ^ 2 = 1 := by
        have h := hr_rel _ (rWordB_five_mem (j + 1) ⟨by omega, by omega⟩)
        have hidx : (⟨j + 1 - 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [rWordB_def, rWordB_def, rWordB_def, hidx] at h
        simpa [a, b, d] using h
      have hprod : a * (d * a * b * a * d) = d * (a * (d * a * d * b) * a) * d := by
        calc a * (d * a * b * a * d)
          _ = (a * d * a) * b * a * d := by simp only [mul_assoc]
          _ = d * (a * (d * a * d * b) * a) * d := by rw [hada]; simp only [mul_assoc]
      rw [hprod, conj_involution_pow (hr_sq _) 2, conj_involution_pow (hr_sq _) 2, h5, mul_one,
        hr_sq, mul_one, hr_sq]
    · have h8 := hr_rel _ (rWordB_eight_mem (i + 1) ⟨by omega, by omega⟩ (j + 1)
        ⟨by omega, by omega⟩)
      simp only [rWordB_def, map_mul, FreeGroup.lift_apply_of] at h8
      have hidx_i : (⟨i + 1 - 1, by omega⟩ : Fin n) = ⟨i, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hidx_j : (⟨j + 1 - 1, by omega⟩ : Fin n) = ⟨j, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hidx_m : (⟨j + 1 - (i + 1) + 2 - 1, by omega⟩ : Fin n) = ⟨j - i + 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [hidx_i, hidx_j, hidx_m] at h8
      set d := r ⟨j, by omega⟩
      set c := r ⟨j - i + 1, by omega⟩
      have hsi_eq : s ⟨i, by omega⟩ = d * c * u010 * c * d :=
        eq_of_involution_mul_eq_one (hs_sq _) <| by
          rw [hs_pos ⟨i, by omega⟩ hi_pos]; simpa only [u010, d, c, mul_assoc] using h8
      have hsj_eq : s ⟨j, by omega⟩ = d * u010 * d := by
        rw [hs_pos ⟨j, by omega⟩ (by dsimp only; omega)]; simp only [u010, d, mul_assoc]
      have hprod : (d * c * u010 * c * d) * (d * u010 * d) = d * (c * u010) ^ 2 * d := by
        calc (d * c * u010 * c * d) * (d * u010 * d)
          _ = d * c * u010 * c * (d * d) * u010 * d := by simp only [mul_assoc]
          _ = d * (c * u010) ^ 2 * d := by rw [hr_sq, mul_one, sq]; simp only [mul_assoc]
      have hcu4 : ((c * u010) ^ 2) ^ 2 = 1 := by
        have huc4 : (u010 * c) ^ 4 = 1 := by
          have h := hr_rel _ (rWordB_four_mem (j - i + 2) ⟨by omega, by omega⟩)
          have hidx_c : (⟨j - i + 2 - 1, by omega⟩ : Fin n) = ⟨j - i + 1, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          simp only [rWordB_def, map_pow, map_mul, FreeGroup.lift_apply_of] at h
          rw [hidx_c] at h
          simpa only [u010, c, mul_assoc] using h
        have hu_inv : u010⁻¹ = u010 := inv_eq_of_mul_eq_one_right hu010_sq
        have hinv_eq : c * u010 = (u010 * c)⁻¹ := by rw [mul_inv_rev, hr_inv, hu_inv]
        have hpow : ((c * u010) ^ 2) ^ 2 = (c * u010) ^ 4 := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
        rw [hpow, hinv_eq, inv_pow, huc4, inv_one]
      rw [hsi_eq, hsj_eq, hprod, conj_involution_pow (hr_sq _) 2, hcu4, mul_one, hr_sq]

/-- Substituting `prefixToCoxeterWordB` (`(Rb10)`) into every relator in
`prefixReversalRelatorsB n` (`(Rb1)`–`(Rb8)`) produces a consequence in the normal closure of
`coxeterRelatorsB n` (`(Cb1)`–`(Cb4)`). -/
theorem prefixReversalRelatorsB_mem_normalClosure_coxeterRelatorsB {n : ℕ} :
    ∀ w ∈ prefixReversalRelatorsB n,
      FreeGroup.lift prefixToCoxeterWordB w ∈
        Subgroup.normalClosure (coxeterRelatorsB n) := by
  intro w hw
  rw [← PresentedGroup.mk_eq_one_iff]
  apply (coxeterPresentedEquivSignedPerm n).injective
  rw [map_one, coxeterPresentedEquivSignedPerm_mk]
  exact (DFunLike.congr_fun (lift_coxeterGenB_comp_lift_prefixToCoxeterWordB n) w).trans
    (lift_prefixReversalB_eq_one n hw)

/-- Finite presentation of the signed symmetric group `SignedPerm n` ($B_n$) on the signed
prefix-reversal generators `prefixReversalB` ($r_1, \dots, r_n$) with relators
`prefixReversalRelatorsB n` (`(Rb1)`–`(Rb8)`) for $3 < n$, constructed via
`Group.Presentation.ofGeneratorWords` from `coxeterPresentationB n`. -/
noncomputable def prefixReversalPresentationB {n : ℕ} (hn : 3 < n) :
    Group.Presentation (SignedPerm n) (Fin n) :=
  have hP_lift : (coxeterPresentationB n).lift = FreeGroup.lift coxeterGenB :=
    FreeGroup.ext_hom _ _ fun i ↦ by
      rw [Group.Presentation.lift_of, coxeterPresentationB_val, FreeGroup.lift_apply_of]
  have hext_v := lift_coxeterGenB_comp_lift_prefixToCoxeterWordB n
  let P₀ := (coxeterPresentationB n).ofGeneratorWords
    (coxeterToPrefixWordB (by omega)) prefixToCoxeterWordB
    (fun r hr ↦ by
      rw [coxeterPresentationB_rel] at hr
      exact PresentedGroup.mk_eq_one_iff.mpr
        (coxeterRelatorsB_mem_normalClosure_prefixReversalRelatorsB hn r hr))
    (fun s hs ↦ by
      rw [hP_lift]
      exact (DFunLike.congr_fun hext_v s).trans (lift_prefixReversalB_eq_one n hs))
    (fun a ↦ by
      rw [hP_lift, coxeterPresentationB_val]
      refine (DFunLike.congr_fun hext_v (coxeterToPrefixWordB (by omega) a)).trans ?_
      rw [coxeterToPrefixWordB_def]
      rcases Nat.eq_zero_or_pos a.val with ha0 | hapos
      · rw [ite_eq_left ha0, FreeGroup.lift_apply_of]
        have ha_eq : (⟨0, by omega⟩ : Fin n) = a := Fin.ext ha0.symm
        rw [← ha_eq]
        exact prefixReversalB_zero_eq_coxeterGenB_zero (by omega)
      · rw [ite_eq_right (by omega)]
        simp only [map_mul, FreeGroup.lift_apply_of]
        exact prefixReversalB_conj_zero_one_zero (by omega) a hapos)
    (fun b ↦ by
      let r : Fin n → PresentedGroup (prefixReversalRelatorsB n) := PresentedGroup.of
      let s : Fin n → PresentedGroup (prefixReversalRelatorsB n) := fun i ↦
        if i.val = 0 then r ⟨0, by omega⟩
        else r i * r ⟨0, by omega⟩ * r ⟨1, by omega⟩ * r ⟨0, by omega⟩ * r i
      have hlift_eq_mk : FreeGroup.lift r = PresentedGroup.mk (prefixReversalRelatorsB n) :=
        FreeGroup.ext_hom _ _ fun _ ↦ rfl
      have hr_rel : ∀ w ∈ prefixReversalRelatorsB n, FreeGroup.lift r w = 1 := fun w hw ↦ by
        rw [hlift_eq_mk]; exact PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure hw)
      have hmk_lift : (PresentedGroup.mk (prefixReversalRelatorsB n)).comp
          (FreeGroup.lift (coxeterToPrefixWordB (by omega))) = FreeGroup.lift s :=
        FreeGroup.ext_hom _ _ fun i ↦ by
          simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, coxeterToPrefixWordB_def, s]
          split_ifs <;> simp [r, PresentedGroup.of]
      change ((PresentedGroup.mk (prefixReversalRelatorsB n)).comp
        (FreeGroup.lift (coxeterToPrefixWordB (by omega)))) (prefixToCoxeterWordB b) = r b
      rw [hmk_lift, prefixToCoxeterWordB_def, map_prefixRevProdB]
      have hcomp : FreeGroup.lift s ∘ FreeGroup.of = s :=
        funext fun _ ↦ FreeGroup.lift_apply_of
      rw [hcomp]
      have htr := transitionB_prefixReversal_eq hn r s hr_rel (by simp [s])
        (fun i hi ↦ by
          have hi' := Set.mem_Icc.mp hi
          dsimp only [s]; rw [ite_eq_right (by omega)])
        (b.val + 1) (Set.mem_Icc.mpr ⟨by omega, by have := b.isLt; omega⟩)
      simpa using htr.symm)
  have hval : P₀.val = prefixReversalB := funext fun i ↦ by
    dsimp only [P₀]
    rw [Group.Presentation.ofGeneratorWords_val, hP_lift]
    have hi := DFunLike.congr_fun hext_v (FreeGroup.of i)
    simpa only [MonoidHom.comp_apply, FreeGroup.lift_apply_of] using hi
  let gen : Group.Generators (SignedPerm n) (Fin n) :=
    { val := prefixReversalB
      closure_eq_top := hval ▸ P₀.closure_eq_top }
  { toGenerators := gen
    rel := prefixReversalRelatorsB n
    lift_ker_eq_normalClosure := by
      have hlift : gen.lift = P₀.lift :=
        FreeGroup.ext_hom _ _ fun i ↦ by
          rw [Group.Generators.lift, Group.Generators.lift, FreeGroup.lift_apply_of,
            FreeGroup.lift_apply_of]
          exact (congrFun hval i).symm
      rw [hlift, P₀.ker_lift, Group.Presentation.ofGeneratorWords_rel] }

/-- Generator map of `prefixReversalPresentationB`. -/
@[simp, grind =]
theorem prefixReversalPresentationB_val {n : ℕ} (hn : 3 < n) :
    (prefixReversalPresentationB hn).val = prefixReversalB := (rfl)

/-- Relator set of `prefixReversalPresentationB`. -/
@[simp, grind =]
theorem prefixReversalPresentationB_rel {n : ℕ} (hn : 3 < n) :
    (prefixReversalPresentationB hn).rel = prefixReversalRelatorsB n := (rfl)

/-- Canonical group isomorphism `PresentedGroup (prefixReversalRelatorsB n) ≃* SignedPerm n` for
$3 < n$, sending `PresentedGroup.of i` to `prefixReversalB i`. -/
noncomputable def prefixReversalPresentedEquivSignedPerm {n : ℕ} (hn : 3 < n) :
    PresentedGroup (prefixReversalRelatorsB n) ≃* SignedPerm n :=
  (prefixReversalPresentationB hn).presentedGroupEquiv

/-- Action of `prefixReversalPresentedEquivSignedPerm` on each generator `PresentedGroup.of i`. -/
@[simp, grind =]
theorem prefixReversalPresentedEquivSignedPerm_of {n : ℕ} (hn : 3 < n) (i : Fin n) :
    prefixReversalPresentedEquivSignedPerm hn (PresentedGroup.of i) = prefixReversalB i :=
  (prefixReversalPresentationB hn).presentedGroupEquiv_of i

/-- Action of `prefixReversalPresentedEquivSignedPerm` on an arbitrary quotient word
`PresentedGroup.mk (prefixReversalRelatorsB n) w`. -/
@[simp, grind =]
theorem prefixReversalPresentedEquivSignedPerm_mk {n : ℕ} (hn : 3 < n) (w : FreeGroup (Fin n)) :
    prefixReversalPresentedEquivSignedPerm hn
      (PresentedGroup.mk (prefixReversalRelatorsB n) w) = FreeGroup.lift prefixReversalB w := by
  change (prefixReversalPresentationB hn).presentedGroupEquiv
    (PresentedGroup.mk (prefixReversalPresentationB hn).rel w) = _
  rw [Group.Presentation.presentedGroupEquiv_mk]
  have h := FreeGroup.ext_hom (prefixReversalPresentationB hn).lift
    (FreeGroup.lift prefixReversalB)
    fun i ↦ by
      rw [Group.Presentation.lift_of, prefixReversalPresentationB_val, FreeGroup.lift_apply_of]
  exact DFunLike.congr_fun h w

/-- Explicit finite Tietze equivalence between `coxeterRelatorsB n` (`(Cb1)`–`(Cb4)`) and
`prefixReversalRelatorsB n` (`(Rb1)`–`(Rb8)`) for $3 < n$. -/
theorem isFiniteTietzeEquivB {n : ℕ} (hn : 3 < n) :
    PresentedGroup.IsFiniteTietzeEquiv
      (coxeterRelatorsB n) (prefixReversalRelatorsB n) :=
  PresentedGroup.isFiniteTietzeEquiv_of_mulEquiv
    (coxeterRelatorsB_finite n)
    (prefixReversalRelatorsB_finite n)
    ((coxeterPresentedEquivSignedPerm n).trans (prefixReversalPresentedEquivSignedPerm hn).symm)

/-- `SignedPerm n` ($B_n$) is certified as finitely presented via `prefixReversalPresentationB` for
$3 < n$. -/
theorem isFinitelyPresented_signedPerm_of_prefixReversal {n : ℕ} (hn : 3 < n) :
    Group.IsFinitelyPresented (SignedPerm n) :=
  (prefixReversalPresentationB hn).isFinitelyPresented (prefixReversalRelatorsB_finite n)

/-! ### Section 6: Intended-Domain Non-Vacuity Witnesses ($n = 4$ and $n = 5$) -/

/-- Non-vacuity witness at $n = 4$: `PresentedGroup (prefixReversalRelatorsB 4)` has cardinality
$2^4 \cdot 4! = 384$, the signed prefix reversals $r_1, r_2 \in B_4$ do not commute, and
`prefixReversalB` generates all of `SignedPerm 4`. -/
theorem prefixReversalPresentationB_witness_four :
    Nat.card (PresentedGroup (prefixReversalRelatorsB 4)) = 384 ∧
      prefixReversalB (n := 4) 0 * prefixReversalB (n := 4) 1 ≠
        prefixReversalB (n := 4) 1 * prefixReversalB (n := 4) 0 ∧
      Subgroup.closure (Set.range (prefixReversalB (n := 4))) = ⊤ := by
  refine ⟨?_, ?_, (prefixReversalPresentationB (by omega : 3 < 4)).closure_eq_top⟩
  · rw [Nat.card_congr (prefixReversalPresentedEquivSignedPerm (by omega : 3 < 4)).toEquiv,
      Nat.card_eq_fintype_card, SignedPerm.card_eq]
    decide
  · intro hcomm
    have hs := congrArg (fun w : SignedPerm 4 ↦ w.sign 0) hcomm
    simp [SignedPerm.mul_sign, prefixReversalB_sign, val_prefixReversalB_perm] at hs

/-- Non-vacuity witness at $n = 5$: `PresentedGroup (prefixReversalRelatorsB 5)` has cardinality
$2^5 \cdot 5! = 3840$, and `prefixReversalB` generates all of `SignedPerm 5`. -/
theorem prefixReversalPresentationB_witness_five :
    Nat.card (PresentedGroup (prefixReversalRelatorsB 5)) = 3840 ∧
      Subgroup.closure (Set.range (prefixReversalB (n := 5))) = ⊤ := by
  refine ⟨?_, (prefixReversalPresentationB (by omega : 3 < 5)).closure_eq_top⟩
  rw [Nat.card_congr (prefixReversalPresentedEquivSignedPerm (by omega : 3 < 5)).toEquiv,
    Nat.card_eq_fintype_card, SignedPerm.card_eq]
  decide

end Papers.arxiv_2010_13274
