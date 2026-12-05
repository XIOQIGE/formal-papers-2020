module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rui Xiong, "A bijection proof of the Capelli's identity", arXiv:2006.10047 (v1),
https://arxiv.org/abs/2006.10047. Original paper copyright (c) 2020 Rui Xiong, licensed under
CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.GroupTheory.Perm.Sign

/-! # Capelli Configurations and Xiong's Bijection Algorithm

This module formalizes Section 2 (`\section{The algorithm}`) and the combinatorial core of
Section 4 (`\section{The Capelli--Cauchy--Binet identity}`) of Rui Xiong, *A bijection proof of
the Capelli's identity* (`arXiv:2006.10047v1`).

## Main declarations

- `CapelliConfig`: Capelli configuration $(\sigma, \varphi)$ of order $n$.
- `CapelliConfig.equivFixedAssign`: canonical equivalence with pairs consisting of $\sigma \in S_n$
  and a choice $\varphi(i) \le i$ for each fixed point $\sigma(i) = i$.
- `CapelliConfig.inStage`: filtration predicate $\mathcal{C}^m$ (`inStage r` corresponds to the
  1-indexed stage $\mathcal{C}^{r+1}$ in the paper).
- `CapelliConfig.inFinal`: terminal stage $\mathcal{C} = \mathcal{C}^{n+1}$ (`inStage n`).
- `lambdaStep`: single algorithmic step $\Lambda^m : \mathcal{C}^m \to \mathcal{C}^{m+1}$.
- `partnerConfig`: unique non-fixed preimage under `lambdaStep m` when $\sigma^{-1}(m) < m$.
- `fiber_lambdaStep_of_ge`, `fiber_lambdaStep_of_lt`: exact fiber decomposition of `lambdaStep m`.
- `lambdaRange`, `lambdaFull`: partial and full compositions of the algorithm $\Lambda$.
- `lambdaRange_fixes_prefix_iff`: Section 4 characterization of $\mathcal{C}^{m+1}_*$.
- `exampleConfig8`, `exampleConfig8_trace`: verification of the $n = 8$ worked diagram example.
-/

@[expose] public section

namespace Papers.arxiv_2006_10047

/-- A Capelli configuration $(\sigma, \varphi)$ of size $n$ (Section 2, lines 80--84):
a permutation $\sigma \in \mathcal{S}_n$ together with an assignment $\varphi(i) \le i$ on fixed
points $\sigma(i) = i$, canonically normalized by $\varphi(i) = i$ whenever $\sigma(i) \ne i$. -/
structure CapelliConfig (n : ℕ) where
  /-- Underlying permutation $\sigma \in \mathcal{S}_n$. -/
  σ : Equiv.Perm (Fin n)
  /-- Fixed-point pointer $\varphi : \{0, \dots, n - 1\} \to \{0, \dots, n - 1\}$. -/
  φ : Fin n → Fin n
  /-- Bound $\varphi(i) \le i$ for every index $i$. -/
  φ_le : ∀ i : Fin n, φ i ≤ i
  /-- Canonical normalization $\varphi(i) = i$ outside $\mathrm{Fix}(\sigma)$. -/
  φ_nonfix : ∀ i : Fin n, σ i ≠ i → φ i = i

namespace CapelliConfig

@[ext]
theorem ext {n : ℕ} {c₁ c₂ : CapelliConfig n}
    (hσ : c₁.σ = c₂.σ) (hφ : c₁.φ = c₂.φ) : c₁ = c₂ := by
  cases c₁
  cases c₂
  cases hσ
  cases hφ
  rfl

/-- Two Capelli configurations with the same permutation agree iff their pointers agree on all
fixed points of $\sigma$. -/
theorem ext_on_fix {n : ℕ} {c₁ c₂ : CapelliConfig n} (hσ : c₁.σ = c₂.σ)
    (hfix : ∀ i : Fin n, c₁.σ i = i → c₁.φ i = c₂.φ i) : c₁ = c₂ := by
  apply ext hσ
  funext i
  by_cases hi : c₁.σ i = i
  · exact hfix i hi
  · have hi₂ : c₂.σ i ≠ i := by rwa [← hσ]
    rw [c₁.φ_nonfix i hi, c₂.φ_nonfix i hi₂]

/-- Embedding into the subtype of pairs $(\sigma, \varphi)$ satisfying the configuration laws. -/
def equivSubtype (n : ℕ) :
    CapelliConfig n ≃
      {p : Equiv.Perm (Fin n) × (Fin n → Fin n) //
        (∀ i : Fin n, p.2 i ≤ i) ∧ (∀ i : Fin n, p.1 i ≠ i → p.2 i = i)} where
  toFun c := ⟨(c.σ, c.φ), ⟨c.φ_le, c.φ_nonfix⟩⟩
  invFun p := ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩
  left_inv c := by
    cases c
    rfl
  right_inv p := by
    cases p
    rfl

instance instDecidableEq (n : ℕ) : DecidableEq (CapelliConfig n) :=
  Equiv.decidableEq (equivSubtype n)

instance instFintype (n : ℕ) : Fintype (CapelliConfig n) :=
  Fintype.ofEquiv _ (equivSubtype n).symm

/-- Canonical bijection between `CapelliConfig n` and the literal dependent pair specification of
Section 2 (lines 80--84): a permutation $\sigma \in \mathcal{S}_n$ together with a map assigning
each fixed point $i \in \mathrm{Fix}(\sigma)$ an element $\varphi(i) \le i$. -/
def equivFixedAssign (n : ℕ) :
    CapelliConfig n ≃
      Σ σ : Equiv.Perm (Fin n), ((j : {j : Fin n // σ j = j}) → {k : Fin n // k ≤ j.1}) where
  toFun c := ⟨c.σ, fun j => ⟨c.φ j.1, c.φ_le j.1⟩⟩
  invFun p :=
    { σ := p.1
      φ := fun i => if h : p.1 i = i then (p.2 ⟨i, h⟩).1 else i
      φ_le := fun i => by
        split_ifs with h
        · exact (p.2 ⟨i, h⟩).2
        · exact le_refl i
      φ_nonfix := fun i h => by
        split_ifs with h'
        · exact False.elim (h h')
        · rfl }
  left_inv c := by
    refine ext_on_fix rfl ?_
    intro i hi
    dsimp only
    split_ifs with h'
    · rfl
    · exact False.elim (h' hi)
  right_inv p := by
    rcases p with ⟨σ, f⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext ⟨j, hj⟩
    apply Subtype.ext
    dsimp only
    split_ifs with h'
    · rfl
    · exact False.elim (h' hj)

/-- For a fixed permutation $\sigma \in \mathcal{S}_n$ and index $i$, the number of valid values
for $\varphi(i)$ is $i + 1$ (0-indexed, i.e., $i$ in 1-indexed notation) if $\sigma(i) = i$, and
$1$ otherwise. -/
theorem card_filter_perm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.filter (fun c : CapelliConfig n => c.σ = σ)).card =
      ∏ i : Fin n, (if σ i = i then i.val + 1 else 1) := by
  let S := {f : Fin n → Fin n // (∀ i, f i ≤ i) ∧ (∀ i, σ i ≠ i → f i = i)}
  let e₁ : {c : CapelliConfig n // c.σ = σ} ≃ S :=
    { toFun := fun c => ⟨c.1.φ, ⟨c.1.φ_le, fun i hi => c.1.φ_nonfix i (by rwa [c.2])⟩⟩
      invFun := fun f => ⟨⟨σ, f.1, f.2.1, f.2.2⟩, rfl⟩
      left_inv := fun ⟨c, hc⟩ => Subtype.ext (ext hc.symm rfl)
      right_inv := fun _ => rfl }
  let T : Fin n → Type := fun i => {k : Fin n // k ≤ i ∧ (σ i ≠ i → k = i)}
  let e₂ : S ≃ ((i : Fin n) → T i) :=
    { toFun := fun f i => ⟨f.1 i, ⟨f.2.1 i, f.2.2 i⟩⟩
      invFun := fun g => ⟨fun i => (g i).1, ⟨fun i => (g i).2.1, fun i hi => (g i).2.2 hi⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard : (Finset.univ.filter (fun c : CapelliConfig n => c.σ = σ)).card =
      Fintype.card ((i : Fin n) → T i) := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (e₁.trans e₂)
  rw [hcard, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro i _
  split_ifs with hi
  · have e₃ : T i ≃ Fin (i.val + 1) :=
      { toFun := fun k => ⟨k.1.val, Nat.lt_succ_of_le k.2.1⟩
        invFun := fun m =>
          ⟨⟨m.val, lt_of_lt_of_le m.isLt i.isLt⟩,
            ⟨Nat.le_of_lt_succ m.isLt, fun hne => False.elim (hne hi)⟩⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Fin.ext rfl }
    rw [Fintype.card_congr e₃, Fintype.card_fin]
  · let _ : Unique (T i) :=
      { default := ⟨i, ⟨le_refl i, fun _ => rfl⟩⟩
        uniq := fun k => Subtype.ext (k.2.2 hi) }
    exact Fintype.card_unique

/-- Stage filtration $\mathcal{C}^r$ (0-indexed $0 \le r \le n$, corresponding to 1-indexed
$\mathcal{C}^{r+1}$ in Section 2, lines 107--111): whenever $\sigma(k) = k$ and $\varphi(k) < k$,
we have $k \ge r$. -/
def inStage {n : ℕ} (r : ℕ) (c : CapelliConfig n) : Prop :=
  ∀ k : Fin n, c.σ k = k → c.φ k < k → r ≤ k.val

instance instDecidableInStage {n : ℕ} (r : ℕ) (c : CapelliConfig n) : Decidable (c.inStage r) :=
  inferInstanceAs (Decidable (∀ k : Fin n, c.σ k = k → c.φ k < k → r ≤ k.val))

/-- Equivalent characterization of `inStage r`: $\varphi(k) = k$ for all $k < r$. -/
theorem inStage_iff_eq_lt {n : ℕ} (r : ℕ) (c : CapelliConfig n) :
    c.inStage r ↔ ∀ k : Fin n, k.val < r → c.φ k = k := by
  constructor
  · intro h k hkr
    by_cases hfix : c.σ k = k
    · have hle : c.φ k ≤ k := c.φ_le k
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact False.elim (Nat.not_le_of_lt hkr (h k hfix hlt))
      · exact heq
    · exact c.φ_nonfix k hfix
  · intro h k _ hlt
    by_contra hnot
    have hkr : k.val < r := Nat.lt_of_not_ge hnot
    have heq := h k hkr
    exact ne_of_lt hlt heq

@[simp]
theorem inStage_zero {n : ℕ} (c : CapelliConfig n) : c.inStage 0 := by
  rw [inStage_iff_eq_lt]
  intro k hk
  exact False.elim (Nat.not_lt_zero k.val hk)

theorem inStage_antitone {n : ℕ} {r s : ℕ} (hrs : r ≤ s) {c : CapelliConfig n}
    (hc : c.inStage s) : c.inStage r := by
  intro k hfix hlt
  exact le_trans hrs (hc k hfix hlt)

/-- Terminal stage $\mathcal{C} = \mathcal{C}^{n+1}$ (`inStage n` in 0-indexed coordinates,
Section 2, lines 112--113). -/
def inFinal {n : ℕ} (c : CapelliConfig n) : Prop :=
  c.inStage n

instance instDecidableInFinal {n : ℕ} (c : CapelliConfig n) : Decidable c.inFinal :=
  inferInstanceAs (Decidable (c.inStage n))

/-- Line 113 characterization: $(\sigma, \varphi) \in \mathcal{C} \iff \varphi = \mathrm{id}$. -/
theorem inFinal_iff_eq_id {n : ℕ} (c : CapelliConfig n) :
    c.inFinal ↔ ∀ k : Fin n, c.φ k = k := by
  rw [inFinal, inStage_iff_eq_lt]
  constructor
  · intro h k
    exact h k k.isLt
  · intro h k _
    exact h k

/-- Line 113 fixed-point characterization:
$(\sigma, \varphi) \in \mathcal{C} \iff \varphi|_{\mathrm{Fix}\,\sigma} =
\sigma|_{\mathrm{Fix}\,\sigma}$. -/
theorem inFinal_iff_eq_on_fix {n : ℕ} (c : CapelliConfig n) :
    c.inFinal ↔ ∀ k : Fin n, c.σ k = k → c.φ k = c.σ k := by
  rw [inFinal_iff_eq_id]
  constructor
  · intro h k hk
    rw [h k, hk]
  · intro h k
    by_cases hk : c.σ k = k
    · rw [h k hk, hk]
    · exact c.φ_nonfix k hk

/-- Canonical terminal configuration $(\sigma, \mathrm{id}) \in \mathcal{C}$ associated to a
permutation $\sigma \in \mathcal{S}_n$. -/
def ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : CapelliConfig n where
  σ := σ
  φ := id
  φ_le _ := le_refl _
  φ_nonfix _ _ := rfl

@[simp]
theorem ofPerm_σ {n : ℕ} (σ : Equiv.Perm (Fin n)) : (ofPerm σ).σ = σ := rfl

@[simp]
theorem ofPerm_φ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : (ofPerm σ).φ i = i := rfl

@[simp]
theorem inFinal_ofPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : (ofPerm σ).inFinal := by
  rw [inFinal_iff_eq_id]
  intro _
  rfl

/-- Equivalence between the terminal configuration set $\mathcal{C}$ and $\mathcal{S}_n$. -/
def finalEquivPerm (n : ℕ) : {c : CapelliConfig n // c.inFinal} ≃ Equiv.Perm (Fin n) where
  toFun c := c.1.σ
  invFun σ := ⟨ofPerm σ, inFinal_ofPerm σ⟩
  left_inv := fun ⟨c, hc⟩ => by
    apply Subtype.ext
    dsimp only
    refine ext rfl ?_
    funext k
    exact ((inFinal_iff_eq_id c).mp hc k).symm
  right_inv _ := rfl

/-- Whether index $m$ is an active non-trivial fixed choice ($\sigma(m) = m$ and $\varphi(m) < m$).
In our normalized representation, $\sigma(m) \ne m \implies \varphi(m) = m$, so this is equivalent
to $\varphi(m) < m$. -/
theorem active_iff_phi_lt {n : ℕ} (c : CapelliConfig n) (m : Fin n) :
    (c.σ m = m ∧ c.φ m < m) ↔ c.φ m < m := by
  constructor
  · exact fun h => h.2
  · intro hlt
    refine ⟨?_, hlt⟩
    by_contra hne
    exact ne_of_lt hlt (c.φ_nonfix m hne)

end CapelliConfig

/-- Single step $\Lambda^m : \mathcal{C}^m \to \mathcal{C}^{m+1}$ of Xiong's bijection algorithm
(Section 2, lines 121--127). When $\sigma(m) = m$ and $\varphi(m) < m$, it swaps the inputs
$\varphi(m)$ and $m$ in $\sigma$ (so $\sigma'(\varphi(m)) = m$ and
$\sigma'(m) = \sigma(\varphi(m))$) and resets $\varphi'$ on the newly moved indices. -/
def lambdaStep {n : ℕ} (m : Fin n) (c : CapelliConfig n) : CapelliConfig n :=
  if _ : c.σ m = m ∧ c.φ m < m then
    { σ := c.σ * Equiv.swap (c.φ m) m
      φ := Function.update (Function.update c.φ m m) (c.φ m) (c.φ m)
      φ_le := fun i => by
        by_cases hi₁ : i = c.φ m
        · subst hi₁
          rw [Function.update_self]
        · rw [Function.update_of_ne hi₁]
          by_cases hi₂ : i = m
          · subst hi₂
            rw [Function.update_self]
          · rw [Function.update_of_ne hi₂]
            exact c.φ_le i
      φ_nonfix := fun i hne => by
        by_cases hi₁ : i = c.φ m
        · subst hi₁
          exact Function.update_self _ _ _
        · rw [Function.update_of_ne hi₁]
          by_cases hi₂ : i = m
          · subst hi₂
            exact Function.update_self _ _ _
          · rw [Function.update_of_ne hi₂]
            apply c.φ_nonfix i
            intro hfix
            apply hne
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi₁ hi₂, hfix] }
  else
    c

/-- When $c \in \mathcal{C}^m$, the double update in `lambdaStep m c` simplifies to
`Function.update c.φ m m` because $\varphi(\varphi(m)) = \varphi(m)$ already holds for
$\varphi(m) < m$. -/
theorem lambdaStep_φ_of_inStage {n : ℕ} (m : Fin n) {c : CapelliConfig n}
    (hc : c.inStage m.val) (h : c.σ m = m ∧ c.φ m < m) :
    (lambdaStep m c).φ = Function.update c.φ m m := by
  unfold lambdaStep
  split_ifs
  dsimp only
  funext i
  by_cases hi : i = c.φ m
  · subst hi
    rw [Function.update_self]
    have hne : c.φ m ≠ m := ne_of_lt h.2
    rw [Function.update_of_ne hne]
    exact ((CapelliConfig.inStage_iff_eq_lt m.val c).mp hc (c.φ m) h.2).symm
  · exact Function.update_of_ne hi (c.φ m) (Function.update c.φ m m)

theorem lambdaStep_σ_of_active {n : ℕ} (m : Fin n) {c : CapelliConfig n}
    (h : c.σ m = m ∧ c.φ m < m) :
    (lambdaStep m c).σ = c.σ * Equiv.swap (c.φ m) m := by
  unfold lambdaStep
  split_ifs
  rfl

theorem lambdaStep_of_not_active {n : ℕ} (m : Fin n) {c : CapelliConfig n}
    (h : ¬ (c.σ m = m ∧ c.φ m < m)) :
    lambdaStep m c = c := by
  unfold lambdaStep
  split_ifs
  rfl

/-- `lambdaStep m` advances the filtration from `inStage m` to `inStage (m + 1)`. -/
theorem inStage_lambdaStep {n : ℕ} (m : Fin n) {c : CapelliConfig n}
    (hc : c.inStage m.val) : (lambdaStep m c).inStage (m.val + 1) := by
  have hc_lt := (CapelliConfig.inStage_iff_eq_lt m.val c).mp hc
  rw [CapelliConfig.inStage_iff_eq_lt]
  intro k hk
  by_cases hact : c.σ m = m ∧ c.φ m < m
  · rw [lambdaStep_φ_of_inStage m hc hact]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · have hne : k ≠ m := Fin.ne_of_val_ne (ne_of_lt hlt)
      rw [Function.update_of_ne hne]
      exact hc_lt k hlt
    · have hkm : k = m := Fin.ext heq
      subst hkm
      exact Function.update_self k k c.φ
  · rw [lambdaStep_of_not_active m hact]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact hc_lt k hlt
    · have hkm : k = m := Fin.ext heq
      subst hkm
      rw [CapelliConfig.active_iff_phi_lt] at hact
      exact le_antisymm (c.φ_le k) (le_of_not_gt hact)

/-- Configurations already in `inStage (m + 1)` are fixed by `lambdaStep m`
(Section 3, line 166). -/
@[simp]
theorem lambdaStep_eq_self_of_inStage_succ {n : ℕ} (m : Fin n) {c : CapelliConfig n}
    (hc : c.inStage (m.val + 1)) : lambdaStep m c = c := by
  have hm : c.φ m = m :=
    (CapelliConfig.inStage_iff_eq_lt (m.val + 1) c).mp hc m (Nat.lt_succ_self m.val)
  have hnot : ¬ (c.σ m = m ∧ c.φ m < m) := fun h => ne_of_lt h.2 hm
  exact lambdaStep_of_not_active m hnot

/-- `lambdaStep m` leaves $\sigma(k)$ unchanged at every index $k > m$. -/
theorem lambdaStep_σ_of_gt {n : ℕ} (m k : Fin n) (hmk : m < k) (c : CapelliConfig n) :
    (lambdaStep m c).σ k = c.σ k := by
  by_cases hact : c.σ m = m ∧ c.φ m < m
  · rw [lambdaStep_σ_of_active m hact, Equiv.Perm.mul_apply]
    have hk₁ : k ≠ c.φ m := ne_of_gt (lt_trans hact.2 hmk)
    have hk₂ : k ≠ m := ne_of_gt hmk
    rw [Equiv.swap_apply_of_ne_of_ne hk₁ hk₂]
  · rw [lambdaStep_of_not_active m hact]

/-- `lambdaStep m` leaves $\varphi(k)$ unchanged at every index $k > m$. -/
theorem lambdaStep_φ_of_gt {n : ℕ} (m k : Fin n) (hmk : m < k) (c : CapelliConfig n) :
    (lambdaStep m c).φ k = c.φ k := by
  unfold lambdaStep
  split_ifs with hact
  · have hk₁ : k ≠ c.φ m := ne_of_gt (lt_trans hact.2 hmk)
    have hk₂ : k ≠ m := ne_of_gt hmk
    dsimp only
    rw [Function.update_of_ne hk₁, Function.update_of_ne hk₂]
  · rfl

/-- Unique non-trivial preimage $(\sigma', \varphi') \in \mathcal{C}^m \setminus \mathcal{C}^{m+1}$
of $c \in \mathcal{C}^{m+1}$ under `lambdaStep m` when $\sigma^{-1}(m) < m$
(Section 3, lines 168--170 and 189--190). -/
def partnerConfig {n : ℕ} (m : Fin n) (c : CapelliConfig n)
    (hc : c.inStage (m.val + 1)) (hlt : c.σ.symm m < m) : CapelliConfig n where
  σ := c.σ * Equiv.swap (c.σ.symm m) m
  φ := Function.update c.φ m (c.σ.symm m)
  φ_le := fun i => by
    by_cases him : i = m
    · subst him
      rw [Function.update_self]
      exact le_of_lt hlt
    · rw [Function.update_of_ne him]
      exact c.φ_le i
  φ_nonfix := fun i hne => by
    by_cases him : i = m
    · subst him
      exfalso
      apply hne
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.apply_symm_apply]
    · rw [Function.update_of_ne him]
      rcases lt_or_gt_of_ne him with hi_lt | hi_gt
      · exact (CapelliConfig.inStage_iff_eq_lt (m.val + 1) c).mp hc i
          (Nat.lt_succ_of_lt hi_lt)
      · apply c.φ_nonfix i
        intro hfix
        apply hne
        have hi₁ : i ≠ c.σ.symm m := ne_of_gt (lt_trans hlt hi_gt)
        rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hi₁ him, hfix]

@[simp]
theorem partnerConfig_σ {n : ℕ} (m : Fin n) (c : CapelliConfig n)
    (hc : c.inStage (m.val + 1)) (hlt : c.σ.symm m < m) :
    (partnerConfig m c hc hlt).σ = c.σ * Equiv.swap (c.σ.symm m) m := rfl

@[simp]
theorem partnerConfig_φ {n : ℕ} (m : Fin n) (c : CapelliConfig n)
    (hc : c.inStage (m.val + 1)) (hlt : c.σ.symm m < m) :
    (partnerConfig m c hc hlt).φ = Function.update c.φ m (c.σ.symm m) := rfl

theorem inStage_partnerConfig {n : ℕ} (m : Fin n) (c : CapelliConfig n)
    (hc : c.inStage (m.val + 1)) (hlt : c.σ.symm m < m) :
    (partnerConfig m c hc hlt).inStage m.val := by
  rw [CapelliConfig.inStage_iff_eq_lt]
  intro k hk
  simp only [partnerConfig]
  have hkm : k ≠ m := Fin.ne_of_val_ne (ne_of_lt hk)
  rw [Function.update_of_ne hkm]
  exact (CapelliConfig.inStage_iff_eq_lt (m.val + 1) c).mp hc k (Nat.lt_succ_of_lt hk)

@[simp]
theorem lambdaStep_partnerConfig {n : ℕ} (m : Fin n) (c : CapelliConfig n)
    (hc : c.inStage (m.val + 1)) (hlt : c.σ.symm m < m) :
    lambdaStep m (partnerConfig m c hc hlt) = c := by
  have hp_stage : (partnerConfig m c hc hlt).inStage m.val := inStage_partnerConfig m c hc hlt
  have hact : (partnerConfig m c hc hlt).σ m = m ∧ (partnerConfig m c hc hlt).φ m < m := by
    refine ⟨?_, ?_⟩
    · simp only [partnerConfig, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
        Equiv.apply_symm_apply]
    · simp only [partnerConfig, Function.update_self]
      exact hlt
  apply CapelliConfig.ext
  · rw [lambdaStep_σ_of_active m hact]
    simp only [partnerConfig, Function.update_self, mul_assoc, Equiv.swap_mul_self, mul_one]
  · rw [lambdaStep_φ_of_inStage m hp_stage hact]
    simp only [partnerConfig, Function.update_idem]
    funext k
    by_cases hkm : k = m
    · subst hkm
      rw [Function.update_self]
      exact ((CapelliConfig.inStage_iff_eq_lt (k.val + 1) c).mp hc k (Nat.lt_succ_self k.val)).symm
    · exact Function.update_of_ne hkm m c.φ

theorem partnerConfig_ne_self {n : ℕ} (m : Fin n) (c : CapelliConfig n)
    (hc : c.inStage (m.val + 1)) (hlt : c.σ.symm m < m) :
    partnerConfig m c hc hlt ≠ c := by
  intro heq
  have hφ : (partnerConfig m c hc hlt).φ m = c.φ m := congrArg (fun x => x.φ m) heq
  simp only [partnerConfig, Function.update_self] at hφ
  have hm : c.φ m = m :=
    (CapelliConfig.inStage_iff_eq_lt (m.val + 1) c).mp hc m (Nat.lt_succ_self m.val)
  rw [hm] at hφ
  exact ne_of_lt hlt hφ

theorem partnerConfig_sign {n : ℕ} (m : Fin n) (c : CapelliConfig n)
    (hc : c.inStage (m.val + 1)) (hlt : c.σ.symm m < m) :
    (partnerConfig m c hc hlt).σ.sign = -c.σ.sign := by
  simp only [partnerConfig, map_mul, Equiv.Perm.sign_swap (ne_of_lt hlt), mul_neg, mul_one]

/-- Any $c' \in \mathcal{C}^m$ satisfying $\Lambda^m(c') = c$ for $c \in \mathcal{C}^{m+1}$ is
either $c$ itself or (when $\sigma^{-1}(m) < m$) `partnerConfig m c hc hlt`. -/
theorem eq_or_eq_partnerConfig_of_lambdaStep_eq {n : ℕ} (m : Fin n)
    {c c' : CapelliConfig n} (hc : c.inStage (m.val + 1))
    (hc' : c'.inStage m.val) (hl : lambdaStep m c' = c) :
    c' = c ∨ ∃ hlt : c.σ.symm m < m, c' = partnerConfig m c hc hlt := by
  by_cases hact : c'.σ m = m ∧ c'.φ m < m
  · right
    have hσ_eq : c'.σ * Equiv.swap (c'.φ m) m = c.σ := by
      rw [← lambdaStep_σ_of_active m hact, hl]
    have hφ_eq : Function.update c'.φ m m = c.φ := by
      rw [← lambdaStep_φ_of_inStage m hc' hact, hl]
    have hcb : c.σ (c'.φ m) = m := by
      rw [← hσ_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left, hact.1]
    have hsymm : c.σ.symm m = c'.φ m := by
      calc c.σ.symm m = c.σ.symm (c.σ (c'.φ m)) := congrArg c.σ.symm hcb.symm
        _ = c'.φ m := Equiv.symm_apply_apply c.σ (c'.φ m)
    have hlt : c.σ.symm m < m := by
      rw [hsymm]
      exact hact.2
    refine ⟨hlt, ?_⟩
    apply CapelliConfig.ext
    · dsimp only [partnerConfig]
      rw [hsymm, ← hσ_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
    · dsimp only [partnerConfig]
      funext k
      by_cases hkm : k = m
      · subst hkm
        rw [Function.update_self]
        exact hsymm.symm
      · rw [Function.update_of_ne hkm, ← hφ_eq, Function.update_of_ne hkm]
  · left
    rwa [lambdaStep_of_not_active m hact] at hl

/-- Exact fiber of `lambdaStep m` when $\sigma^{-1}(m) \ge m$: only $c$ itself (Section 3,
lines 168--173). -/
theorem fiber_lambdaStep_of_ge {n : ℕ} (m : Fin n) {c : CapelliConfig n}
    (hc : c.inStage (m.val + 1)) (hge : m ≤ c.σ.symm m) :
    Finset.univ.filter (fun c' : CapelliConfig n => c'.inStage m.val ∧ lambdaStep m c' = c) =
      {c} := by
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hc', hl⟩
    rcases eq_or_eq_partnerConfig_of_lambdaStep_eq m hc hc' hl with rfl | ⟨hlt, _⟩
    · rfl
    · exact False.elim (not_lt_of_ge hge hlt)
  · rintro rfl
    exact ⟨CapelliConfig.inStage_antitone (Nat.le_succ m.val) hc,
      lambdaStep_eq_self_of_inStage_succ m hc⟩

/-- Exact fiber of `lambdaStep m` when $\sigma^{-1}(m) < m$: the two-element pair
$\{c, \text{partnerConfig}\}$ (Section 3, lines 165--170). -/
theorem fiber_lambdaStep_of_lt {n : ℕ} (m : Fin n) {c : CapelliConfig n}
    (hc : c.inStage (m.val + 1)) (hlt : c.σ.symm m < m) :
    Finset.univ.filter (fun c' : CapelliConfig n => c'.inStage m.val ∧ lambdaStep m c' = c) =
      {c, partnerConfig m c hc hlt} := by
  ext c'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hc', hl⟩
    rcases eq_or_eq_partnerConfig_of_lambdaStep_eq m hc hc' hl with rfl | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨CapelliConfig.inStage_antitone (Nat.le_succ m.val) hc,
        lambdaStep_eq_self_of_inStage_succ m hc⟩
    · exact ⟨inStage_partnerConfig m c hc hlt, lambdaStep_partnerConfig m c hc hlt⟩

/-- Partial composition $\Lambda^{s-1} \circ \cdots \circ \Lambda^r$ of algorithm steps over the
half-open 0-indexed interval $[r, s)$. -/
def lambdaRange {n : ℕ} : ℕ → ℕ → CapelliConfig n → CapelliConfig n
  | _, 0, c => c
  | r, s + 1, c =>
      if h : r ≤ s ∧ s < n then
        lambdaStep ⟨s, h.2⟩ (lambdaRange r s c)
      else
        lambdaRange r s c

@[simp]
theorem lambdaRange_self {n : ℕ} (r : ℕ) (c : CapelliConfig n) :
    lambdaRange r r c = c := by
  have aux : ∀ t : ℕ, t ≤ r → lambdaRange r t c = c := by
    intro t htr
    induction t with
    | zero => rfl
    | succ u ihu =>
      have hnot : ¬ (r ≤ u ∧ u < n) := fun h =>
        Nat.not_lt_of_ge h.1 htr
      conv_lhs => unfold lambdaRange
      split_ifs
      exact ihu (Nat.le_of_succ_le htr)
  exact aux r (le_refl r)

theorem lambdaRange_succ {n : ℕ} {r s : ℕ} (hrs : r ≤ s) (hsn : s < n) (c : CapelliConfig n) :
    lambdaRange r (s + 1) c = lambdaStep ⟨s, hsn⟩ (lambdaRange r s c) := by
  have h : r ≤ s ∧ s < n := ⟨hrs, hsn⟩
  conv_lhs => unfold lambdaRange
  split_ifs
  rfl

/-- `lambdaRange r s` maps `inStage r` into `inStage s` whenever $r \le s \le n$. -/
theorem inStage_lambdaRange {n : ℕ} {r s : ℕ} (hrs : r ≤ s) (hsn : s ≤ n)
    {c : CapelliConfig n} (hc : c.inStage r) : (lambdaRange r s c).inStage s := by
  induction s with
  | zero =>
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hrs
    subst hr0
    exact hc
  | succ t ih =>
    rcases eq_or_lt_of_le hrs with rfl | hlt
    · rw [lambdaRange_self]
      exact hc
    · have hrt : r ≤ t := Nat.le_of_lt_succ hlt
      have htn : t < n := hsn
      rw [lambdaRange_succ hrt htn]
      exact inStage_lambdaStep ⟨t, htn⟩ (ih hrt (le_of_lt htn))

/-- Full bijection algorithm $\Lambda = \Lambda^n \circ \cdots \circ \Lambda^1 : \mathcal{C}^1 \to
\mathcal{C}$ (Section 2, lines 115--118). -/
def lambdaFull {n : ℕ} (c : CapelliConfig n) : CapelliConfig n :=
  lambdaRange 0 n c

theorem lambdaFull_def {n : ℕ} (c : CapelliConfig n) :
    lambdaFull c = lambdaRange 0 n c := rfl

theorem inFinal_lambdaFull {n : ℕ} (c : CapelliConfig n) : (lambdaFull c).inFinal :=
  inStage_lambdaRange (Nat.zero_le n) (le_refl n) (CapelliConfig.inStage_zero c)

/-- `lambdaRange r s` leaves $\sigma(k)$ and $\varphi(k)$ untouched for every $k \ge s$. -/
theorem lambdaRange_apply_of_ge {n : ℕ} (r s : ℕ) (k : Fin n) (hsk : s ≤ k.val)
    (c : CapelliConfig n) :
    (lambdaRange r s c).σ k = c.σ k ∧ (lambdaRange r s c).φ k = c.φ k := by
  induction s with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    by_cases h : r ≤ t ∧ t < n
    · rw [lambdaRange_succ h.1 h.2]
      have htk : (⟨t, h.2⟩ : Fin n) < k := hsk
      have prev := ih (le_of_lt htk)
      exact ⟨(lambdaStep_σ_of_gt ⟨t, h.2⟩ k htk _).trans prev.1,
        (lambdaStep_φ_of_gt ⟨t, h.2⟩ k htk _).trans prev.2⟩
    · have heq : lambdaRange r (t + 1) c = lambdaRange r t c := by
        conv_lhs => unfold lambdaRange
        split_ifs
        rfl
      rw [heq]
      exact ih (Nat.le_of_succ_le hsk)

/-- Restricted configuration predicate $\mathcal{C}^{r+1}_*$ of Section 4 (lines 237--242):
$c \in \mathcal{C}^{r+1}$ whose permutation fixes every $j < r$ and whose fixed-point pointers on
$\{r, \dots, n - 1\}$ never land in $\{0, \dots, r - 1\}$. -/
def CapelliConfig.inStageStar {n : ℕ} (r : ℕ) (c : CapelliConfig n) : Prop :=
  c.inStage r ∧
    (∀ j : Fin n, j.val < r → c.σ j = j) ∧
    (∀ k : Fin n, r ≤ k.val → c.σ k = k → r ≤ (c.φ k).val)

instance CapelliConfig.instDecidableInStageStar {n : ℕ} (r : ℕ) (c : CapelliConfig n) :
    Decidable (c.inStageStar r) := by
  unfold CapelliConfig.inStageStar
  infer_instance

/-- Helper: once an index $j < r$ is moved off itself at stage $s \ge r$, no subsequent step in
$[s, n)$ can restore $\sigma(j) = j$. -/
private theorem ne_persist_of_lt {n : ℕ} {r : ℕ} {j : Fin n} (hj : j.val < r)
    {s u : ℕ} (hrs : r ≤ s) (hsu : s ≤ u) (hun : u ≤ n) (c : CapelliConfig n)
    (hne : (lambdaRange r s c).σ j ≠ j) :
    (lambdaRange r u c).σ j ≠ j := by
  induction u with
  | zero =>
    have hs0 : s = 0 := Nat.eq_zero_of_le_zero hsu
    subst hs0
    exact hne
  | succ v ihv =>
    rcases eq_or_lt_of_le hsu with rfl | hlt
    · exact hne
    · have hsv : s ≤ v := Nat.le_of_lt_succ hlt
      have hrv : r ≤ v := le_trans hrs hsv
      have hvn : v < n := hun
      have prev_ne : (lambdaRange r v c).σ j ≠ j := ihv hsv (le_of_lt hvn)
      rw [lambdaRange_succ hrv hvn]
      set cv := lambdaRange r v c
      by_cases hact : cv.σ ⟨v, hvn⟩ = ⟨v, hvn⟩ ∧ cv.φ ⟨v, hvn⟩ < ⟨v, hvn⟩
      · rw [lambdaStep_σ_of_active ⟨v, hvn⟩ hact, Equiv.Perm.mul_apply]
        by_cases hjφ : j = cv.φ ⟨v, hvn⟩
        · have hjv_lt : (cv.φ ⟨v, hvn⟩).val < v := by
            rw [← hjφ]
            exact lt_of_lt_of_le hj hrv
          rw [hjφ, Equiv.swap_apply_left, hact.1]
          exact Fin.ne_of_val_ne (ne_of_gt hjv_lt)
        · have hjv : j ≠ ⟨v, hvn⟩ := Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le hj hrv))
          rw [Equiv.swap_apply_of_ne_of_ne hjφ hjv]
          exact prev_ne
      · rw [lambdaStep_of_not_active ⟨v, hvn⟩ hact]
        exact prev_ne

/-- Section 4 equivalence (lines 237--241): for $c \in \mathcal{C}^{r+1}$, the tail algorithm
$\Lambda^n \cdots \Lambda^{r+1}(c)$ fixes every $j < r$ iff $c \in \mathcal{C}^{r+1}_*$. -/
theorem lambdaRange_fixes_prefix_iff {n : ℕ} (r : ℕ) (hrn : r ≤ n)
    {c : CapelliConfig n} (hc : c.inStage r) :
    (∀ j : Fin n, j.val < r → (lambdaRange r n c).σ j = j) ↔ c.inStageStar r := by
  constructor
  · intro hfix
    refine ⟨hc, ?_, ?_⟩
    · intro j hj
      by_contra hj_ne
      have hstart : (lambdaRange r r c).σ j ≠ j := by rwa [lambdaRange_self]
      exact ne_persist_of_lt hj (le_refl r) hrn (le_refl n) c hstart (hfix j hj)
    · intro k hrk hkfix
      by_contra hlt_r
      have hφ_lt_r : (c.φ k).val < r := Nat.lt_of_not_ge hlt_r
      have hk_untouched := lambdaRange_apply_of_ge r k.val k (le_refl k.val) c
      have hact_k : (lambdaRange r k.val c).σ k = k ∧ (lambdaRange r k.val c).φ k < k := by
        rw [hk_untouched.1, hk_untouched.2]
        exact ⟨hkfix, Fin.lt_def.mpr (lt_of_lt_of_le hφ_lt_r hrk)⟩
      let j : Fin n := c.φ k
      have hj_after_k : (lambdaRange r (k.val + 1) c).σ j = k := by
        rw [lambdaRange_succ hrk k.isLt, lambdaStep_σ_of_active k hact_k]
        rw [Equiv.Perm.mul_apply]
        have hφ_same : (lambdaRange r k.val c).φ k = j := hk_untouched.2
        rw [hφ_same, Equiv.swap_apply_left, hk_untouched.1, hkfix]
      have hj_ne_after_k : (lambdaRange r (k.val + 1) c).σ j ≠ j := by
        rw [hj_after_k]
        exact Fin.ne_of_val_ne (ne_of_gt (lt_of_lt_of_le hφ_lt_r hrk))
      have hrk1 : r ≤ k.val + 1 := le_trans hrk (Nat.le_succ k.val)
      exact ne_persist_of_lt hφ_lt_r hrk1 (Nat.succ_le_of_lt k.isLt) (le_refl n) c
        hj_ne_after_k (hfix j hφ_lt_r)
  · rintro ⟨_, hfix₀, hbound⟩
    have step_pres : ∀ s : ℕ, r ≤ s → s ≤ n →
        ∀ j : Fin n, j.val < r → (lambdaRange r s c).σ j = j := by
      intro s hrs hsn
      induction s with
      | zero =>
        have hr0 : r = 0 := Nat.eq_zero_of_le_zero hrs
        subst hr0
        intro j hj
        exact False.elim (Nat.not_lt_zero j.val hj)
      | succ t ih =>
        rcases eq_or_lt_of_le hrs with rfl | hlt
        · rw [lambdaRange_self]
          exact hfix₀
        · have hrt : r ≤ t := Nat.le_of_lt_succ hlt
          have htn : t < n := hsn
          intro j hj
          rw [lambdaRange_succ hrt htn]
          set ct := lambdaRange r t c
          have ht_untouched := lambdaRange_apply_of_ge r t ⟨t, htn⟩ (le_refl t) c
          by_cases hact : ct.σ ⟨t, htn⟩ = ⟨t, htn⟩ ∧ ct.φ ⟨t, htn⟩ < ⟨t, htn⟩
          · rw [lambdaStep_σ_of_active ⟨t, htn⟩ hact, Equiv.Perm.mul_apply]
            have hc_fix : c.σ ⟨t, htn⟩ = ⟨t, htn⟩ := ht_untouched.1.symm.trans hact.1
            have hφ_ge : r ≤ (ct.φ ⟨t, htn⟩).val := by
              rw [ht_untouched.2]
              exact hbound ⟨t, htn⟩ hrt hc_fix
            have hj₁ : j ≠ ct.φ ⟨t, htn⟩ :=
              Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le hj hφ_ge))
            have hj₂ : j ≠ ⟨t, htn⟩ := Fin.ne_of_val_ne (ne_of_lt (lt_of_lt_of_le hj hrt))
            rw [Equiv.swap_apply_of_ne_of_ne hj₁ hj₂]
            exact ih hrt (le_of_lt htn) j hj
          · rw [lambdaStep_of_not_active ⟨t, htn⟩ hact]
            exact ih hrt (le_of_lt htn) j hj
    exact step_pres n hrn (le_refl n)

/-! ### Worked $n = 8$ Diagram Example (Section 2, lines 94--139)

In 1-indexed notation, $\sigma = (1, 2, 5, 8, 3)$ with fixed points $4, 6, 7$ and pointers
$\varphi(4) = 3$, $\varphi(6) = 6$, $\varphi(7) = 4$. In 0-indexed `Fin 8`, this corresponds to
$\sigma = (0, 1, 4, 7, 2)$ with fixed points $3, 5, 6$ and $\varphi(3) = 2$, $\varphi(5) = 5$,
$\varphi(6) = 3$. -/

/-- Underlying permutation of the Section 2 worked example on `Fin 8` (lines 94--99). -/
def examplePerm8 : Equiv.Perm (Fin 8) :=
  Equiv.swap 0 1 * Equiv.swap 1 4 * Equiv.swap 4 7 * Equiv.swap 7 2

/-- Pointer map $\varphi$ for the Section 2 worked example on `Fin 8` (lines 96--98). -/
def examplePhi8 (i : Fin 8) : Fin 8 :=
  if i = 3 then 2 else if i = 6 then 3 else i

/-- Worked $n = 8$ Capelli configuration from Section 2 (lines 94--102). -/
def exampleConfig8 : CapelliConfig 8 where
  σ := examplePerm8
  φ := examplePhi8
  φ_le := by decide
  φ_nonfix := by decide

/-- Exact verification of the two-stage trace in Section 2 (lines 130--139):
after $\Lambda^4$ (`lambdaRange 0 4`), $3 \mapsto 4$ and $4 \mapsto 1$ (0-indexed: $2 \mapsto 3$
and $3 \mapsto 0$); after $\Lambda^7$ and full $\Lambda$ (`lambdaFull`), $4 \mapsto 7$ and
$7 \mapsto 1$ (0-indexed: $3 \mapsto 6$ and $6 \mapsto 0$), leaving $6$ (`5 : Fin 8`) as the sole
fixed point. -/
theorem exampleConfig8_trace :
    (List.finRange 8).map (lambdaRange 0 4 exampleConfig8).σ = [1, 4, 3, 0, 7, 5, 6, 2] ∧
    (List.finRange 8).map (lambdaFull exampleConfig8).σ = [1, 4, 3, 6, 7, 5, 0, 2] ∧
    (lambdaFull exampleConfig8).inFinal := by
  refine ⟨by decide, by decide, inFinal_lambdaFull exampleConfig8⟩

end Papers.arxiv_2006_10047
