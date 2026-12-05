module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatyana Ivanova, "Contact
   join-semilattices", arXiv:2012.00148, https://arxiv.org/abs/2012.00148, DOI:
   https://doi.org/10.1007/s11225-022-09994-1. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2012_00148.Defs

/-!
# Basic Theory of Contact Join-Semilattices and Distributive Contact Join-Semilattices

This module develops Section 3 of Ivanova (2022):

1. Derivations in `IsContactJoinSemilattice` from `(14) A^1_{m,i}` and `(15) A_{n,i}`:
   contact monotonicity (`(12)` and `(C2)` equivalence for `A^1_{1,1}`),
   binary and finite join distributivity (`(11)` from `A^1_{1,2}`), and nonzero reflexivity
   (`(13)` from `A_{1,1}`).
2. Elementary laws, generalized join decomposition `(d_n)`
   (`IsDistribContactJoinSemilattice.axiomD`), and common refinement
   (`IsDistribContactJoinSemilattice.commonRefinement`) in any DCJS.
3. Proofs of the axiom schemas `(14) A^1_{m,i}` and `(15) A_{n,i}` in every DCJS, yielding
   the canonical coercion `IsDistribContactJoinSemilattice.toIsContactJoinSemilattice`.
4. Substructure permanence on `BoundedSupSubalgebra` and transport along `OrderIso`.

## Main declarations

- `IsContactJoinSemilattice.contact_mono_of_axiomA1_zero_zero`,
  `IsContactJoinSemilattice.axiomA1_zero_zero_iff_contact_mono`,
  `IsContactJoinSemilattice.contact_sup_right_of_axiomA1_zero_one`,
  `IsContactJoinSemilattice.contact_self_of_axiomA_zero_zero`
- `IsContactJoinSemilattice.contact_comm`, `IsContactJoinSemilattice.contact_mono`,
  `IsContactJoinSemilattice.contact_mono_left`, `IsContactJoinSemilattice.contact_mono_right`,
  `IsContactJoinSemilattice.contact_sup_right`, `IsContactJoinSemilattice.contact_sup_right_iff`,
  `IsContactJoinSemilattice.contact_sup_left`, `IsContactJoinSemilattice.contact_sup_left_iff`,
  `IsContactJoinSemilattice.contact_finset_sup_right_iff`,
  `IsContactJoinSemilattice.contact_finset_sup_left_iff`,
  `IsContactJoinSemilattice.contact_self`
- `IsDistribContactJoinSemilattice.axiomD`,
  `IsDistribContactJoinSemilattice.commonRefinement`,
  `IsDistribContactJoinSemilattice.axiomA1`,
  `IsDistribContactJoinSemilattice.axiomA`,
  `IsDistribContactJoinSemilattice.toIsContactJoinSemilattice`
- `IsContactJoinSemilattice.of_boundedSupSubalgebra_ambient`,
  `BoundedSupSubalgebra.instIsContactJoinSemilattice`,
  `IsDistribContactJoinSemilattice.of_boundedSupSubalgebra_ambient`,
  `BoundedSupSubalgebra.isDistribContactJoinSemilattice`,
  `IsContactJoinSemilattice.of_orderIso`,
  `IsDistribContactJoinSemilattice.of_orderIso`,
  `regularCloseds_cjs_real_witness`

## Source correspondence

From Ivanova (2022), *Contact join-semilattices* (`arXiv:2012.00148`), Section 3:
- Remark 3.2 (after Definition 3.1): `contact_mono_of_axiomA1_zero_zero`,
  `axiomA1_zero_zero_iff_contact_mono`, `contact_sup_right_of_axiomA1_zero_one`,
  `contact_self_of_axiomA_zero_zero`, `contact_sup_right`, `contact_mono`, `contact_self`.
- Lemma 3.4: `IsDistribContactJoinSemilattice.axiomD`.
- Lemma 3.5: `IsDistribContactJoinSemilattice.commonRefinement`.
- Lemma 3.6: `IsDistribContactJoinSemilattice.axiomA1`.
- Lemma 3.7: `IsDistribContactJoinSemilattice.axiomA`.
- Proposition 3.8: `IsDistribContactJoinSemilattice.toIsContactJoinSemilattice`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2012_00148

/-! ### Elementary Laws and Remark Deductions in CJS -/

namespace IsContactJoinSemilattice

section RemarkDerivations

variable {B : Type*} [SemilatticeSup B] [OrderBot B] [ContactRel B]

private lemma finset_univ_sup_fin_one {α : Type*} [SemilatticeSup α] [OrderBot α] (f : Fin 1 → α) :
    Finset.univ.sup f = f 0 :=
  le_antisymm (Finset.sup_le fun i _ ↦ (Fin.eq_zero i) ▸ le_rfl) (Finset.le_sup (Finset.mem_univ 0))

/-- Axiom `A^1_{1,1}` implies contact algebra axiom `(C2)` (two-sided monotonicity). -/
theorem contact_mono_of_axiomA1_zero_zero (hA : AxiomA1 B 0 0) ⦃a b c d : B⦄
    (hab : ContactRel.contact a b) (hac : a ≤ c) (hbd : b ≤ d) :
    ContactRel.contact c d := by
  have hs : ∀ _ : Fin 1, c = Finset.univ.sup (fun _ : Fin 1 ↦ c) :=
    fun _ ↦ (finset_univ_sup_fin_one (fun _ : Fin 1 ↦ c)).symm
  have ht : ∀ _ : Fin 1, d = Finset.univ.sup (fun _ : Fin 1 ↦ d) :=
    fun _ ↦ (finset_univ_sup_fin_one (fun _ : Fin 1 ↦ d)).symm
  obtain ⟨_, _, _, _, hcd⟩ := hA (fun _ ↦ c) (fun _ ↦ d) (fun _ _ ↦ c) (fun _ _ ↦ d)
    hab (fun _ ↦ hac) (fun _ ↦ hbd) hs ht
  exact hcd 0 0

/-- Under `(9)` (`x C y → x ≠ ⊥`), `(10)` (symmetry), and `(13)` (`x ≠ ⊥ → x C x`), axiom
`A^1_{1,1}` is equivalent to axiom `(C2)` of contact algebras. -/
theorem axiomA1_zero_zero_iff_contact_mono
    (h9 : ∀ ⦃x y : B⦄, ContactRel.contact x y → x ≠ ⊥)
    (h10 : ∀ ⦃x y : B⦄, ContactRel.contact x y → ContactRel.contact y x)
    (h13 : ∀ ⦃x : B⦄, x ≠ ⊥ → ContactRel.contact x x) :
    AxiomA1 B 0 0 ↔
      ∀ ⦃a b c d : B⦄, ContactRel.contact a b → a ≤ c → b ≤ d → ContactRel.contact c d := by
  refine ⟨fun h ↦ contact_mono_of_axiomA1_zero_zero h, fun hmono ↦ ?_⟩
  intro x y s t s' t' hxy hs ht hs' ht'
  have hs0 : s' 0 0 = s 0 := (finset_univ_sup_fin_one (s' 0)).symm.trans (hs' 0).symm
  have ht0 : t' 0 0 = t 0 := (finset_univ_sup_fin_one (t' 0)).symm.trans (ht' 0).symm
  have hxs : x ≤ s' 0 0 := hs0 ▸ hs 0
  have hyt : y ≤ t' 0 0 := ht0 ▸ ht 0
  have hsne : s' 0 0 ≠ ⊥ := fun hbot ↦
    h9 hxy (le_bot_iff.mp (hxs.trans (le_of_eq hbot)))
  have htne : t' 0 0 ≠ ⊥ := fun hbot ↦
    h9 (h10 hxy) (le_bot_iff.mp (hyt.trans (le_of_eq hbot)))
  refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun j u _ ↦ ?_, fun j u _ ↦ ?_, fun j u ↦ ?_⟩
  · rw [Fin.eq_zero j, Fin.eq_zero u]
    exact h13 hsne
  · rw [Fin.eq_zero j, Fin.eq_zero u]
    exact h13 htne
  · rw [Fin.eq_zero j, Fin.eq_zero u]
    exact hmono hxy hxs hyt

private lemma finset_univ_sup_const_two {α : Type*} [SemilatticeSup α] [OrderBot α] (x : α) :
    Finset.univ.sup (fun _ : Fin 2 ↦ x) = x :=
  le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.le_sup (f := fun _ : Fin 2 ↦ x) (Finset.mem_univ (0 : Fin 2)))

private lemma finset_univ_sup_pair {α : Type*} [SemilatticeSup α] [OrderBot α] (y z : α) :
    Finset.univ.sup (fun k : Fin 2 ↦ if k = 0 then y else z) = y ⊔ z := by
  refine le_antisymm (Finset.sup_le fun k _ ↦ ?_) (sup_le ?_ ?_)
  · by_cases hk : k = 0
    · simp [hk]
    · simp [hk]
  · exact Finset.le_sup (f := fun k : Fin 2 ↦ if k = 0 then y else z) (Finset.mem_univ 0)
  · exact Finset.le_sup (f := fun k : Fin 2 ↦ if k = 0 then y else z) (Finset.mem_univ 1)

/-- Axiom `A^1_{1,2}` implies axiom `(11)`: `x C (y ⊔ z) → x C y ∨ x C z`. -/
theorem contact_sup_right_of_axiomA1_zero_one (hA : AxiomA1 B 0 1) ⦃x y z : B⦄
    (h : ContactRel.contact x (y ⊔ z)) :
    ContactRel.contact x y ∨ ContactRel.contact x z := by
  let s' : Fin 1 → Fin 2 → B := fun _ _ ↦ x
  let t' : Fin 1 → Fin 2 → B := fun _ k ↦ if k = 0 then y else z
  have hs' : ∀ j : Fin 1, (fun _ : Fin 1 ↦ x) j = Finset.univ.sup (s' j) :=
    fun _ ↦ (finset_univ_sup_const_two x).symm
  have ht' : ∀ j : Fin 1, (fun _ : Fin 1 ↦ y ⊔ z) j = Finset.univ.sup (t' j) :=
    fun _ ↦ (finset_univ_sup_pair y z).symm
  obtain ⟨_, k, _, _, hst⟩ :=
    hA (fun _ ↦ x) (fun _ ↦ y ⊔ z) s' t' h (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hs' ht'
  have hc := hst 0 0
  by_cases hk : k 0 = 0
  · exact Or.inl (by simpa [s', t', hk] using hc)
  · exact Or.inr (by simpa [s', t', hk] using hc)

/-- Axiom `A_{1,1}` (with `u = ⊥`) implies axiom `(13)`: `x ≠ ⊥ → x C x`. -/
theorem contact_self_of_axiomA_zero_zero (hA : AxiomA B 0 0) ⦃x : B⦄ (hx : x ≠ ⊥) :
    ContactRel.contact x x := by
  have hnotle : ¬ x ≤ ⊥ := fun hle ↦ hx (le_bot_iff.mp hle)
  have hx' : ∀ _ : Fin 1, x = Finset.univ.sup (fun _ : Fin 1 ↦ x) :=
    fun _ ↦ (finset_univ_sup_fin_one (fun _ : Fin 1 ↦ x)).symm
  obtain ⟨_, _, hcc⟩ :=
    hA (u := ⊥) (fun _ ↦ x) (fun _ _ ↦ x) hnotle (fun _ ↦ le_rfl) hx'
  exact hcc 0 0

end RemarkDerivations

section CJSLaws

variable {B : Type*} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
variable [IsContactJoinSemilattice B]

/-- Contact symmetry equivalence in a CJS. -/
@[grind =]
theorem contact_comm {a b : B} : ContactRel.contact a b ↔ ContactRel.contact b a :=
  ⟨fun h ↦ contact_symm h, fun h ↦ contact_symm h⟩

/-- Right argument of a contact pair is nonzero in a CJS. -/
theorem ne_bot_right_of_contact {a b : B} (h : ContactRel.contact a b) : b ≠ ⊥ :=
  ne_bot_of_contact (contact_symm h)

/-- Bottom is never in contact on the left in a CJS. -/
@[simp]
theorem not_contact_bot_left (b : B) : ¬ ContactRel.contact (⊥ : B) b :=
  fun h ↦ ne_bot_of_contact h rfl

/-- Bottom is never in contact on the right in a CJS. -/
@[simp]
theorem not_contact_bot_right (a : B) : ¬ ContactRel.contact a (⊥ : B) :=
  fun h ↦ ne_bot_right_of_contact h rfl

/-- Two-sided contact monotonicity `(C2)` holds in every CJS. -/
theorem contact_mono {a b c d : B} (hab : ContactRel.contact a b) (hac : a ≤ c) (hbd : b ≤ d) :
    ContactRel.contact c d :=
  contact_mono_of_axiomA1_zero_zero (axiomA1 0 0) hab hac hbd

/-- Left monotonicity of contact in a CJS. -/
theorem contact_mono_left {a b c : B} (hab : ContactRel.contact a b) (hac : a ≤ c) :
    ContactRel.contact c b :=
  contact_mono hab hac le_rfl

/-- Axiom `(12)`: right monotonicity of contact in a CJS. -/
theorem contact_mono_right {a b d : B} (hab : ContactRel.contact a b) (hbd : b ≤ d) :
    ContactRel.contact a d :=
  contact_mono hab le_rfl hbd

/-- Axiom `(11)`: right join distributivity of contact in a CJS. -/
theorem contact_sup_right {a b c : B} (h : ContactRel.contact a (b ⊔ c)) :
    ContactRel.contact a b ∨ ContactRel.contact a c :=
  contact_sup_right_of_axiomA1_zero_one (axiomA1 0 1) h

/-- Right join-distributivity equivalence for contact in a CJS. -/
@[simp, grind =]
theorem contact_sup_right_iff {a b c : B} :
    ContactRel.contact a (b ⊔ c) ↔ ContactRel.contact a b ∨ ContactRel.contact a c :=
  ⟨contact_sup_right, fun h ↦ h.elim (fun hab ↦ contact_mono_right hab le_sup_left)
    (fun hac ↦ contact_mono_right hac le_sup_right)⟩

/-- Left join-distributivity of contact in a CJS. -/
theorem contact_sup_left {a b c : B} (h : ContactRel.contact (a ⊔ b) c) :
    ContactRel.contact a c ∨ ContactRel.contact b c := by
  rw [contact_comm] at h
  exact (contact_sup_right h).elim (fun h1 ↦ Or.inl (contact_symm h1))
    (fun h2 ↦ Or.inr (contact_symm h2))

/-- Left join-distributivity equivalence for contact in a CJS. -/
@[simp, grind =]
theorem contact_sup_left_iff {a b c : B} :
    ContactRel.contact (a ⊔ b) c ↔ ContactRel.contact a c ∨ ContactRel.contact b c := by
  rw [contact_comm, contact_sup_right_iff, contact_comm (a := c), contact_comm (a := c)]

/-- Finite join-distributivity on the right for contact in a CJS. -/
@[simp, grind =]
theorem contact_finset_sup_right_iff {ι : Type*} (s : Finset ι) (f : ι → B) (a : B) :
    ContactRel.contact a (s.sup f) ↔ ∃ i ∈ s, ContactRel.contact a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t _ ih => simp [ih]

/-- Finite join-distributivity on the left for contact in a CJS. -/
@[simp, grind =]
theorem contact_finset_sup_left_iff {ι : Type*} (s : Finset ι) (f : ι → B) (b : B) :
    ContactRel.contact (s.sup f) b ↔ ∃ i ∈ s, ContactRel.contact (f i) b := by
  rw [contact_comm, contact_finset_sup_right_iff]
  simp only [contact_comm]

/-- Axiom `(13)`: every nonzero element is in contact with itself in a CJS. -/
theorem contact_self {a : B} (ha : a ≠ ⊥) : ContactRel.contact a a :=
  contact_self_of_axiomA_zero_zero (axiomA 0 0) ha

end CJSLaws

end IsContactJoinSemilattice

/-! ### DCJS Basic Laws, Schemas `(14)` and `(15)`, and Coercion to CJS -/

namespace IsDistribContactJoinSemilattice

section BasicLaws

variable {B : Type*} [SemilatticeSup B] [BoundedOrder B] [ContactRel B]
variable [IsDistribContactJoinSemilattice B]

private lemma dcjs_contact_comm {a b : B} :
    ContactRel.contact a b ↔ ContactRel.contact b a :=
  ⟨fun h ↦ contact_symm h, fun h ↦ contact_symm h⟩

private lemma dcjs_contact_mono {a b c d : B} (hab : ContactRel.contact a b)
    (hac : a ≤ c) (hbd : b ≤ d) : ContactRel.contact c d :=
  contact_symm (contact_mono_right (contact_symm (contact_mono_right hab hbd)) hac)

private lemma dcjs_contact_sup_right_iff {a b c : B} :
    ContactRel.contact a (b ⊔ c) ↔ ContactRel.contact a b ∨ ContactRel.contact a c :=
  ⟨fun h ↦ contact_sup_right h, fun h ↦ h.elim (fun hab ↦ contact_mono_right hab le_sup_left)
    (fun hac ↦ contact_mono_right hac le_sup_right)⟩

private lemma dcjs_contact_sup_left_iff {a b c : B} :
    ContactRel.contact (a ⊔ b) c ↔ ContactRel.contact a c ∨ ContactRel.contact b c := by
  rw [dcjs_contact_comm, dcjs_contact_sup_right_iff,
    dcjs_contact_comm (a := c), dcjs_contact_comm (a := c)]

private lemma dcjs_not_contact_bot_left (b : B) : ¬ ContactRel.contact (⊥ : B) b :=
  fun h ↦ ne_bot_of_contact h rfl

private lemma dcjs_not_contact_bot_right (a : B) : ¬ ContactRel.contact a (⊥ : B) :=
  fun h ↦ ne_bot_of_contact (contact_symm h) rfl

private lemma dcjs_contact_finset_sup_right_iff {ι : Type*} (s : Finset ι) (f : ι → B) (a : B) :
    ContactRel.contact a (s.sup f) ↔ ∃ i ∈ s, ContactRel.contact a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dcjs_not_contact_bot_right]
  | @insert x t _ ih => simp [dcjs_contact_sup_right_iff, ih]

private lemma dcjs_contact_finset_sup_left_iff {ι : Type*} (s : Finset ι) (f : ι → B) (b : B) :
    ContactRel.contact (s.sup f) b ↔ ∃ i ∈ s, ContactRel.contact (f i) b := by
  rw [dcjs_contact_comm, dcjs_contact_finset_sup_right_iff]
  simp only [dcjs_contact_comm]

/-- Generalized distributivity `(d_{n+2})` (`k ≥ 2`) in a distributive contact join-semilattice. -/
theorem axiomD {n : ℕ} {a : Fin (n + 2) → B} {x : B} (hx : x ≤ Finset.univ.sup a) :
    ∃ a' : Fin (n + 2) → B, (∀ i : Fin (n + 2), a' i ≤ a i) ∧ x = Finset.univ.sup a' :=
  IsDistribJoinSemilattice.exists_fin_sup_eq_of_le hx

/-- Common refinement lemma in a distributive contact join-semilattice: `m + 1` finite joins of
length `i + 1` equal to `x` admit a common refinement join `x = Finset.univ.sup t`. -/
theorem commonRefinement {m i : ℕ} {x : B} {f : Fin (m + 1) → Fin (i + 1) → B}
    (hx : ∀ j : Fin (m + 1), x = Finset.univ.sup (f j)) :
    ∃ (n : ℕ) (t : Fin (n + 1) → B),
      x = Finset.univ.sup t ∧
      ∀ z : Fin (n + 1), ∃ l : Fin (m + 1) → Fin (i + 1), ∀ j : Fin (m + 1), t z ≤ f j (l j) :=
  IsDistribJoinSemilattice.exists_common_refinement hx

/-- Every distributive contact join-semilattice satisfies all instances `(14) A^1_{m,i}`. -/
theorem axiomA1 (m i : ℕ) : AxiomA1 B m i := by
  intro x y s t s' t' hxy hs ht hs' ht'
  have hxfin : ∀ j : Fin (m + 1),
      ∃ s₂ : Fin (i + 1) → B, (∀ c, s₂ c ≤ s' j c) ∧ x = Finset.univ.sup s₂ := fun j ↦
    IsDistribJoinSemilattice.exists_fin_sup_eq_of_le (by rw [← hs' j]; exact hs j)
  have hyfin : ∀ j : Fin (m + 1),
      ∃ t₂ : Fin (i + 1) → B, (∀ c, t₂ c ≤ t' j c) ∧ y = Finset.univ.sup t₂ := fun j ↦
    IsDistribJoinSemilattice.exists_fin_sup_eq_of_le (by rw [← ht' j]; exact ht j)
  choose s₂ hs₂le hs₂eq using hxfin
  choose t₂ ht₂le ht₂eq using hyfin
  obtain ⟨k₁, u, hxu, hule⟩ := commonRefinement hs₂eq
  obtain ⟨k₂, v, hyv, hvle⟩ := commonRefinement ht₂eq
  have huv : ContactRel.contact (Finset.univ.sup u) (Finset.univ.sup v) := by
    rw [← hxu, ← hyv]
    exact hxy
  rw [dcjs_contact_finset_sup_left_iff] at huv
  obtain ⟨z₁, -, hz₁v⟩ := huv
  rw [dcjs_contact_finset_sup_right_iff] at hz₁v
  obtain ⟨z₂, -, hz₁₂⟩ := hz₁v
  obtain ⟨l, hl⟩ := hule z₁
  obtain ⟨k, hk⟩ := hvle z₂
  have hsl_ge : ∀ j : Fin (m + 1), u z₁ ≤ s' j (l j) := fun j ↦ (hl j).trans (hs₂le j (l j))
  have htk_ge : ∀ j : Fin (m + 1), v z₂ ≤ t' j (k j) := fun j ↦ (hk j).trans (ht₂le j (k j))
  have hu_self : ContactRel.contact (u z₁) (u z₁) := contact_self (ne_bot_of_contact hz₁₂)
  have hv_self : ContactRel.contact (v z₂) (v z₂) :=
    contact_self (ne_bot_of_contact (contact_symm hz₁₂))
  refine ⟨l, k, ?_, ?_, ?_⟩
  · intro j w _
    exact dcjs_contact_mono hu_self (hsl_ge j) (hsl_ge w)
  · intro j w _
    exact dcjs_contact_mono hv_self (htk_ge j) (htk_ge w)
  · intro j w
    exact dcjs_contact_mono hz₁₂ (hsl_ge j) (htk_ge w)

/-- Every distributive contact join-semilattice satisfies all instances `(15) A_{n,i}`. -/
theorem axiomA (n i : ℕ) : AxiomA B n i := by
  intro t u x x' htu hx hx'
  have htfin : ∀ j : Fin (n + 1),
      ∃ x₂ : Fin (i + 1) → B, (∀ c, x₂ c ≤ x' j c) ∧ t = Finset.univ.sup x₂ := fun j ↦
    IsDistribJoinSemilattice.exists_fin_sup_eq_of_le (by rw [← hx' j]; exact hx j)
  choose x₂ hx₂le hx₂eq using htfin
  obtain ⟨m, t', hteq, htle⟩ := commonRefinement hx₂eq
  have hnotall : ∃ z : Fin (m + 1), ¬ t' z ≤ u := by
    by_contra hall
    push Not at hall
    exact htu (hteq.symm ▸ Finset.sup_le fun z _ ↦ hall z)
  obtain ⟨z, hznot⟩ := hnotall
  obtain ⟨l, hl⟩ := htle z
  have htz_ne : t' z ≠ ⊥ := fun hbot ↦ hznot (hbot ▸ bot_le)
  have htz_self : ContactRel.contact (t' z) (t' z) := contact_self htz_ne
  have hxk_ge : ∀ r : Fin (n + 1), t' z ≤ x' r (l r) := fun r ↦ (hl r).trans (hx₂le r (l r))
  refine ⟨l, fun k hle ↦ hznot ((hxk_ge k).trans hle), fun k r ↦ ?_⟩
  exact dcjs_contact_mono htz_self (hxk_ge k) (hxk_ge r)

/-- Every distributive contact join-semilattice is a contact join-semilattice. -/
instance (priority := 100) toIsContactJoinSemilattice : IsContactJoinSemilattice B where
  ne_bot_of_contact := ne_bot_of_contact
  contact_symm := contact_symm
  axiomA1 := axiomA1
  axiomA := axiomA

end BasicLaws

end IsDistribContactJoinSemilattice

/-! ### Substructure Permanence and Order-Isomorphism Transfer -/

section SubalgebraAndTransfer

/-- Substructure permanence for `IsContactJoinSemilattice`: any `BoundedSupSubalgebra S`
equipped with a contact relation agreeing with an ambient CJS contact relation `cB` is a CJS. -/
theorem IsContactJoinSemilattice.of_boundedSupSubalgebra_ambient {B : Type*}
    [SemilatticeSup B] [BoundedOrder B] (S : BoundedSupSubalgebra B)
    (cB : ContactRel B) (hcB : @IsContactJoinSemilattice B _ _ cB)
    (cS : ContactRel S)
    (hcoe : ∀ a b : S, @ContactRel.contact S cS a b ↔ @ContactRel.contact B cB a b) :
    @IsContactJoinSemilattice S _ _ cS := by
  let h9 := @IsContactJoinSemilattice.ne_bot_of_contact B _ _ cB hcB
  let h10 := @IsContactJoinSemilattice.contact_symm B _ _ cB hcB
  let h14 := @IsContactJoinSemilattice.axiomA1 B _ _ cB hcB
  let h15 := @IsContactJoinSemilattice.axiomA B _ _ cB hcB
  refine @IsContactJoinSemilattice.mk S _ _ cS ?_ ?_ ?_ ?_
  · intro x y hxy hxbot
    exact h9 ((hcoe x y).mp hxy) (hxbot ▸ S.coe_bot)
  · intro x y hxy
    exact (hcoe y x).mpr (h10 ((hcoe x y).mp hxy))
  · intro m i x y s t s' t' hxy hs ht hs' ht'
    obtain ⟨l, k, hss, htt, hst⟩ := h14 m i (s := fun j ↦ (s j : B)) (t := fun j ↦ (t j : B))
      (fun j c ↦ (s' j c : B)) (fun j c ↦ (t' j c : B)) ((hcoe x y).mp hxy)
      (fun j ↦ hs j) (fun j ↦ ht j)
      (fun j ↦ by rw [hs' j, S.coe_finsetSup])
      (fun j ↦ by rw [ht' j, S.coe_finsetSup])
    exact ⟨l, k, fun j u hju ↦ (hcoe _ _).mpr (hss hju),
      fun j u hju ↦ (hcoe _ _).mpr (htt hju),
      fun j u ↦ (hcoe _ _).mpr (hst j u)⟩
  · intro n i t u x x' htu hx hx'
    obtain ⟨j, hjnot, hjc⟩ := h15 n i (t := (t : B)) (u := (u : B))
      (fun r ↦ (x r : B)) (fun r c ↦ (x' r c : B)) htu (fun r ↦ hx r)
      (fun r ↦ by rw [hx' r, S.coe_finsetSup])
    exact ⟨j, hjnot, fun k l ↦ (hcoe _ _).mpr (hjc k l)⟩

/-- Every `BoundedSupSubalgebra B` of a CJS `B` inherits a canonical CJS structure. -/
instance BoundedSupSubalgebra.instIsContactJoinSemilattice {B : Type*}
    [SemilatticeSup B] [BoundedOrder B] [ContactRel B] [IsContactJoinSemilattice B]
    (S : BoundedSupSubalgebra B) : IsContactJoinSemilattice S :=
  IsContactJoinSemilattice.of_boundedSupSubalgebra_ambient S ‹ContactRel B› inferInstance
    (BoundedSupSubalgebra.instContactRel S) fun _ _ ↦ Iff.rfl

/-- Substructure permanence for `IsDistribContactJoinSemilattice`: any `BoundedSupSubalgebra S`
equipped with a contact relation agreeing with an ambient DCJS contact relation `cB` and
satisfying Grätzer's condition `(ad)` (`IsDistribJoinSemilattice S`) is a DCJS. -/
theorem IsDistribContactJoinSemilattice.of_boundedSupSubalgebra_ambient {B : Type*}
    [SemilatticeSup B] [BoundedOrder B] (S : BoundedSupSubalgebra B)
    (cB : ContactRel B) (hcB : @IsDistribContactJoinSemilattice B _ _ cB)
    (cS : ContactRel S)
    (hcoe : ∀ a b : S, @ContactRel.contact S cS a b ↔ @ContactRel.contact B cB a b)
    (hdist : IsDistribJoinSemilattice S) :
    @IsDistribContactJoinSemilattice S _ _ cS := by
  let h9 := @IsDistribContactJoinSemilattice.ne_bot_of_contact B _ _ cB hcB
  let h10 := @IsDistribContactJoinSemilattice.contact_symm B _ _ cB hcB
  let h11 := @IsDistribContactJoinSemilattice.contact_sup_right B _ _ cB hcB
  let h12 := @IsDistribContactJoinSemilattice.contact_mono_right B _ _ cB hcB
  let h13 := @IsDistribContactJoinSemilattice.contact_self B _ _ cB hcB
  refine
    { toIsDistribJoinSemilattice := hdist
      ne_bot_of_contact := fun {_ _} hxy hxbot ↦ h9 ((hcoe _ _).mp hxy) (hxbot ▸ S.coe_bot)
      contact_symm := fun {_ _} hxy ↦ (hcoe _ _).mpr (h10 ((hcoe _ _).mp hxy))
      contact_sup_right := fun {x y z} h ↦ by
        have h' : @ContactRel.contact B cB (x : B) ((y : B) ⊔ (z : B)) := by
          rw [← S.coe_sup]
          exact (hcoe x (y ⊔ z)).mp h
        rcases h11 h' with h1 | h2
        · exact Or.inl ((hcoe x y).mpr h1)
        · exact Or.inr ((hcoe x z).mpr h2)
      contact_mono_right := fun {x y y'} hxy hyy' ↦
        (hcoe x y').mpr (h12 ((hcoe x y).mp hxy) hyy')
      contact_self := fun {x} hx ↦
        (hcoe x x).mpr (h13 fun hbot ↦ hx (Subtype.ext (hbot.trans (S.coe_bot).symm))) }

/-- Every `BoundedSupSubalgebra S` of a DCJS `B` that satisfies `(ad)` is a DCJS. -/
theorem BoundedSupSubalgebra.isDistribContactJoinSemilattice {B : Type*}
    [SemilatticeSup B] [BoundedOrder B] [ContactRel B] [IsDistribContactJoinSemilattice B]
    (S : BoundedSupSubalgebra B) (hdist : IsDistribJoinSemilattice S) :
    IsDistribContactJoinSemilattice S :=
  IsDistribContactJoinSemilattice.of_boundedSupSubalgebra_ambient S ‹ContactRel B› inferInstance
    (BoundedSupSubalgebra.instContactRel S) (fun _ _ ↦ Iff.rfl) hdist

private lemma orderIso_symm_finsetSup {A B : Type*} [SemilatticeSup A] [BoundedOrder A]
    [SemilatticeSup B] [BoundedOrder B] (e : A ≃o B) {ι : Type*} (s : Finset ι) (f : ι → B) :
    e.symm (s.sup f) = s.sup fun i ↦ e.symm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t _ ih => simp [map_sup, ih]

/-- Transport of `IsContactJoinSemilattice` along an order isomorphism `e : A ≃o B` preserving
and reflecting contact. -/
theorem IsContactJoinSemilattice.of_orderIso {A B : Type*}
    [SemilatticeSup A] [BoundedOrder A] [SemilatticeSup B] [BoundedOrder B]
    [ContactRel A] [ContactRel B] [IsContactJoinSemilattice A] (e : A ≃o B)
    (he : ∀ x y : A, ContactRel.contact (e x) (e y) ↔ ContactRel.contact x y) :
    IsContactJoinSemilattice B where
  ne_bot_of_contact {a b} hab ha := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b) := by
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      exact hab
    have hbot : e.symm a = ⊥ := by rw [ha, OrderIso.map_bot]
    exact ne_bot_of_contact hpre hbot
  contact_symm {a b} h := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b) := by
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      exact h
    have hsym := contact_symm hpre
    rw [← he, e.apply_symm_apply, e.apply_symm_apply] at hsym
    exact hsym
  axiomA1 m i {x y} s t s' t' hxy hs ht hs' ht' := by
    have hxyA : ContactRel.contact (e.symm x) (e.symm y) := by
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      exact hxy
    have hsA : ∀ j, e.symm x ≤ e.symm (s j) := fun j ↦ e.symm.monotone (hs j)
    have htA : ∀ j, e.symm y ≤ e.symm (t j) := fun j ↦ e.symm.monotone (ht j)
    have hs'A : ∀ j, e.symm (s j) = Finset.univ.sup (fun c ↦ e.symm (s' j c)) := fun j ↦ by
      rw [hs' j, orderIso_symm_finsetSup]
    have ht'A : ∀ j, e.symm (t j) = Finset.univ.sup (fun c ↦ e.symm (t' j c)) := fun j ↦ by
      rw [ht' j, orderIso_symm_finsetSup]
    obtain ⟨l, k, hss, htt, hst⟩ :=
      IsContactJoinSemilattice.axiomA1 (B := A) m i _ _ _ _ hxyA hsA htA hs'A ht'A
    refine ⟨l, k, ?_, ?_, ?_⟩
    · intro j u hju
      simpa [← he, e.apply_symm_apply] using hss hju
    · intro j u hju
      simpa [← he, e.apply_symm_apply] using htt hju
    · intro j u
      simpa [← he, e.apply_symm_apply] using hst j u
  axiomA n i {t u} x x' htu hx hx' := by
    have htuA : ¬ e.symm t ≤ e.symm u := fun hle ↦ htu (by simpa using e.monotone hle)
    have hxA : ∀ j, e.symm t ≤ e.symm (x j) := fun j ↦ e.symm.monotone (hx j)
    have hx'A : ∀ j, e.symm (x j) = Finset.univ.sup (fun c ↦ e.symm (x' j c)) := fun j ↦ by
      rw [hx' j, orderIso_symm_finsetSup]
    obtain ⟨j, hjnot, hjc⟩ := IsContactJoinSemilattice.axiomA (B := A) n i _ _ htuA hxA hx'A
    refine ⟨j, fun k hk ↦ hjnot k (e.symm.monotone hk), fun k l ↦ ?_⟩
    simpa [← he, e.apply_symm_apply] using hjc k l

/-- Transport of `IsDistribContactJoinSemilattice` along an order isomorphism `e : A ≃o B`
preserving and reflecting contact. -/
theorem IsDistribContactJoinSemilattice.of_orderIso {A B : Type*}
    [SemilatticeSup A] [BoundedOrder A] [SemilatticeSup B] [BoundedOrder B]
    [ContactRel A] [ContactRel B] [IsDistribContactJoinSemilattice A] (e : A ≃o B)
    (he : ∀ x y : A, ContactRel.contact (e x) (e y) ↔ ContactRel.contact x y) :
    IsDistribContactJoinSemilattice B where
  toIsDistribJoinSemilattice := IsDistribJoinSemilattice.of_orderIso e
  ne_bot_of_contact {a b} hab ha := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b) := by
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      exact hab
    exact ne_bot_of_contact hpre (by rw [ha, OrderIso.map_bot])
  contact_symm {a b} h := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b) := by
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      exact h
    have hsym := contact_symm hpre
    rw [← he, e.apply_symm_apply, e.apply_symm_apply] at hsym
    exact hsym
  contact_sup_right {a b c} h := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b ⊔ e.symm c) := by
      rw [← he, map_sup, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
      exact h
    rcases contact_sup_right hpre with h1 | h2
    · exact Or.inl (by simpa [← he, e.apply_symm_apply] using h1)
    · exact Or.inr (by simpa [← he, e.apply_symm_apply] using h2)
  contact_mono_right {a b d} hab hbd := by
    have hpre : ContactRel.contact (e.symm a) (e.symm b) := by
      rw [← he, e.apply_symm_apply, e.apply_symm_apply]
      exact hab
    have hmono := contact_mono_right hpre (e.symm.monotone hbd)
    simpa [← he, e.apply_symm_apply] using hmono
  contact_self {a} ha := by
    have hne : e.symm a ≠ ⊥ := fun h ↦ ha (by simpa using congrArg e h)
    simpa [← he, e.apply_symm_apply] using contact_self hne

end SubalgebraAndTransfer

/-! ### Non-Degenerate Intended-Domain Witness -/

/-- Non-degenerate CJS and DCJS sanity witness on `TopologicalSpace.RegularCloseds ℝ`:
`[0, 1]` and `[1, 2]` are non-empty proper regular closed subsets in contact in the induced CJS. -/
theorem regularCloseds_cjs_real_witness :
    let _ : IsContactJoinSemilattice (TopologicalSpace.RegularCloseds ℝ) := inferInstance
    let a : TopologicalSpace.RegularCloseds ℝ :=
      ⟨Set.Icc 0 1, TopologicalSpace.isRegularClosed_Icc_zero_one⟩
    let b : TopologicalSpace.RegularCloseds ℝ :=
      ⟨Set.Icc 1 2, TopologicalSpace.isRegularClosed_Icc one_lt_two⟩
    ContactRel.contact a b ∧ a ≠ ⊥ ∧ a ≠ ⊤ ∧ b ≠ ⊤ := by
  refine ⟨TopologicalSpace.RegularCloseds.contact_Icc_zero_one_one_two, ?_, ?_, ?_⟩
  · intro h
    have hmem : (0 : ℝ) ∈ ((⊥ : TopologicalSpace.RegularCloseds ℝ) : Set ℝ) :=
      h ▸ (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
    rw [TopologicalSpace.RegularCloseds.coe_bot] at hmem
    exact hmem
  · intro h
    have hmem : (2 : ℝ) ∈ (⟨Set.Icc (0 : ℝ) 1, TopologicalSpace.isRegularClosed_Icc_zero_one⟩ :
        TopologicalSpace.RegularCloseds ℝ) :=
      h ▸ (trivial : (2 : ℝ) ∈ (⊤ : TopologicalSpace.RegularCloseds ℝ))
    change (2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 at hmem
    norm_num at hmem
  · intro h
    have hmem : (0 : ℝ) ∈ (⟨Set.Icc (1 : ℝ) 2, TopologicalSpace.isRegularClosed_Icc one_lt_two⟩ :
        TopologicalSpace.RegularCloseds ℝ) :=
      h ▸ (trivial : (0 : ℝ) ∈ (⊤ : TopologicalSpace.RegularCloseds ℝ))
    change (0 : ℝ) ∈ Set.Icc (1 : ℝ) 2 at hmem
    norm_num at hmem

end Papers.arxiv_2012_00148
