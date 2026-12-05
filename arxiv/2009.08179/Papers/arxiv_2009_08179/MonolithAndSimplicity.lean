/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. K. Sen, S. K. Maity, Sumanta Das, "The
   endomorphism semiring of a commutative inverse semigroup", arXiv:2009.08179v1,
   https://arxiv.org/abs/2009.08179v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/
module

public import Papers.arxiv_2009_08179.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Data.Fintype.Basic

/-!
# The Monolith and Simplicity for Endomorphism Semirings of Commutative Inverse Semigroups

Formalization of Sections 2 and 3 of `arXiv:2009.08179v1`:
- Non-triviality of `R_I` and `R_L` when `E(G)` has at least two idempotents (Remarks 2.8, 2.11).
- Subdirect irreducibility and characterization of the monolith `R|_E` for any subsemiring
  `E ⊆ End(G)` containing `M_G` and separated by idempotents (Theorem 2.12, Corollary 2.13).
- Structure of the semilattice of idempotents `E(G)`, embedding of `E_{E(G)} = End(E(G))` into
  `End(G)`, and simplicity criteria for subsemirings of `E_{E(G)}` and `M_G` (Theorem 3.1,
  Corollaries 3.2 and 3.3, Theorem 3.4), together with right-ideal closure of `M_G` when `E(G)`
  is finite.

## Source correspondence

- `main.tex` (`arXiv:2009.08179v1`, Sections 2–3):
  - Section 2 preamble (line 92): `mul_right_mem_monolithSubsemiring_of_finite`.
  - Remark 2.8 (lines 156–162): `conI_ne_bot`.
  - Remark 2.11 (lines 184–190): `conL_ne_bot`.
  - Theorem 2.12 (lines 192–208): `monolithCon_restrict_isMonolith`,
    `isSubdirectlyIrreducible_of_isSeparatedByIdempotents`.
  - Corollary 2.13 (lines 210–212): `monolithCon_isMonolith`,
    `isSubdirectlyIrreducible_semigroupEnd`.
  - Section 3 preamble (lines 216–217): `embedIdemEnd`, `idemSemigroupEnd`.
  - Theorem 3.1 (lines 219–230): `isSimpleAlgebra_of_least_and_greatest`,
    `exists_least_and_greatest_of_isSimpleAlgebra`.
  - Corollary 3.2 (lines 232–234): `isSimpleAlgebra_idemSemigroupEnd_iff`.
  - Corollary 3.3 (lines 236–238): `isSimpleAlgebra_idemSemigroupEnd_iff_isLattice`.
  - Theorem 3.4 (lines 240–245): `isSimpleAlgebra_monolithSubsemiring`.

## Formalization notes

- Theorem 3.1, Corollaries 3.2–3.3, and Theorem 3.4 (lines 219–245) omit the hypothesis from
  Theorem 2.12 (`|E(G)| ≥ 2`) that `G` contains at least two idempotents; when `|E(G)| = 1`
  (e.g. `G = {0}`), `E_{E(G)}` and `M_G` are singletons (`Subsingleton`), whereas simplicity
  requires nontriviality (`|A| ≥ 2`, line 61). Each theorem states `(idempotents G).Nontrivial`
  explicitly.
-/

public section

namespace Papers.arxiv_2009_08179

section Monolith

variable {G : Type*} [AddInverseSemigroup G] [Std.Commutative (α := G) (· + ·)]

private lemma add_neg_add_add_neg (a b : G) :
    (a + -a) + ((a + b) + (-a + -b)) = (a + -a) + (b + -b) := by
  calc
    (a + -a) + ((a + b) + (-a + -b))
        = (a + -a) + (a + (b + (-a + -b))) := by simp only [add_assoc]
    _ = (a + -a) + (a + (-a + (b + -b))) := by
          congr 2; rw [← add_assoc, add_comm b (-a), add_assoc]
    _ = ((a + -a) + a) + (-a + (b + -b)) := by simp only [add_assoc]
    _ = a + (-a + (b + -b)) := by rw [AddInverseSemigroup.add_neg_add_self]
    _ = (a + -a) + (b + -b) := by rw [← add_assoc]

/-- For any `a, b ∈ G`, the constant endomorphisms `λ_a` and `λ_b` are `R_I`-related. -/
lemma conI_constEnd (a b : G) : conI G (constEnd a) (constEnd b) := by
  refine Or.inr ⟨a + b, ?_⟩
  ext x
  simp only [SemigroupEnd.add_apply, constEnd_apply, neg_add]
  calc
    (a + -a) + ((a + b) + (-a + -b))
        = (a + -a) + (b + -b) := add_neg_add_add_neg a b
    _ = (b + -b) + (a + -a) := add_comm _ _
    _ = (b + -b) + ((b + a) + (-b + -a)) := (add_neg_add_add_neg b a).symm
    _ = (b + -b) + ((a + b) + (-a + -b)) := by rw [add_comm b a, add_comm (-b) (-a)]

/-- For any `a, b ∈ G`, the constant endomorphisms `λ_a` and `λ_b` are `R_L`-related. -/
lemma conL_constEnd (a b : G) : conL G (constEnd a) (constEnd b) := by
  refine Or.inr ⟨⟨a, fun _ ↦ ?_⟩, ⟨b, fun _ ↦ ?_⟩⟩
  · rw [constEnd_apply, quasiLE_iff, add_neg_mem_idempotents a]
  · rw [constEnd_apply, quasiLE_iff, add_neg_mem_idempotents b]

/-- For any `a, b ∈ G`, `λ_a` and `λ_b` are related by `R = R_I ⊓ R_L`. -/
lemma monolithCon_constEnd (a b : G) : monolithCon G (constEnd a) (constEnd b) :=
  ⟨conI_constEnd a b, conL_constEnd a b⟩

/-- Distinct idempotents induce distinct constant endomorphisms. -/
lemma constEnd_ne_of_mem_idempotents {e₁ e₂ : G}
    (he₁ : e₁ ∈ AddInverseSemigroup.idempotents G)
    (he₂ : e₂ ∈ AddInverseSemigroup.idempotents G) (hne : e₁ ≠ e₂) :
    constEnd e₁ ≠ constEnd e₂ := by
  intro h
  have hx : constEnd e₁ e₁ = constEnd e₂ e₁ := congrArg (fun f ↦ f e₁) h
  simp only [constEnd_apply, add_neg_of_mem_idempotents he₁,
    add_neg_of_mem_idempotents he₂] at hx
  exact hne hx

/-- Remark 2.8: If `G` contains at least two idempotents, then `R_I ≠ ⊥` on `End(G)`. -/
theorem conI_ne_bot (hE : (AddInverseSemigroup.idempotents G).Nontrivial) :
    conI G ≠ ⊥ := by
  rcases hE with ⟨e₁, he₁, e₂, he₂, hne⟩
  intro hbot
  have hrel : conI G (constEnd e₁) (constEnd e₂) := conI_constEnd e₁ e₂
  rw [hbot] at hrel
  exact constEnd_ne_of_mem_idempotents he₁ he₂ hne hrel

/-- Remark 2.11: If `G` contains at least two idempotents, then `R_L ≠ ⊥` on `End(G)`. -/
theorem conL_ne_bot (hE : (AddInverseSemigroup.idempotents G).Nontrivial) :
    conL G ≠ ⊥ := by
  rcases hE with ⟨e₁, he₁, e₂, he₂, hne⟩
  intro hbot
  have hrel : conL G (constEnd e₁) (constEnd e₂) := conL_constEnd e₁ e₂
  rw [hbot] at hrel
  exact constEnd_ne_of_mem_idempotents he₁ he₂ hne hrel

/-- Every endomorphism `f ∈ End(G)` maps `E(G)` into `E(G)`. -/
lemma map_mem_idempotents (f : SemigroupEnd G) {e : G}
    (he : e ∈ AddInverseSemigroup.idempotents G) :
    f e ∈ AddInverseSemigroup.idempotents G := by
  change f e + f e = f e
  rw [← map_add, he]

/-- Helper step for Theorem 2.12: if `S` relates `φ` and `ψ` in `E`, `e ∈ E(G)`, and
`¬ QuasiLE (ψ e) (φ e)`, then `S` relates `λ_{b₁}` and `λ_{b₂}` for all `b₁ ≤_q b₂`. -/
private lemma rel_constEnd_of_not_quasiLE
    (E : AddMulSubsemigroup (SemigroupEnd G))
    (hM : ∀ m : SemigroupEnd G, MemMonolith G m → m ∈ E)
    (S : RingCon E) {φ ψ : E} (hS : S φ ψ)
    {e : G} (he : e ∈ AddInverseSemigroup.idempotents G)
    (hnle : ¬ QuasiLE (ψ.1 e) (φ.1 e))
    {b₁ b₂ : G} (hb : QuasiLE b₁ b₂) :
    S ⟨constEnd b₁, hM _ (stepEnd_self b₁ b₁ ▸ MemMonolith.of_step b₁ b₁ b₁ (quasiLE_refl b₁))⟩
      ⟨constEnd b₂,
        hM _ (stepEnd_self b₂ b₂ ▸ MemMonolith.of_step b₂ b₂ b₂ (quasiLE_refl b₂))⟩ := by
  let μ : E := ⟨stepEnd b₁ b₂ (φ.1 e) hb, hM _ (MemMonolith.of_step b₁ b₂ (φ.1 e) hb)⟩
  let ℓ : E :=
    ⟨constEnd e, hM _ (stepEnd_self e e ▸ MemMonolith.of_step e e e (quasiLE_refl e))⟩
  have hcomp : S (μ * φ * ℓ) (μ * ψ * ℓ) := S.mul (S.mul (S.refl μ) hS) (S.refl ℓ)
  have hleft : μ * φ * ℓ =
      ⟨constEnd b₁,
        hM _ (stepEnd_self b₁ b₁ ▸ MemMonolith.of_step b₁ b₁ b₁ (quasiLE_refl b₁))⟩ := by
    ext x
    change μ.1 (φ.1 (ℓ.1 x)) = constEnd b₁ x
    have hℓx : ℓ.1 x = e := by
      change constEnd e x = e
      rw [constEnd_apply, add_neg_of_mem_idempotents he]
    rw [hℓx, stepEnd_of_quasiLE hb (quasiLE_refl (φ.1 e)), constEnd_apply]
  have hright : μ * ψ * ℓ =
      ⟨constEnd b₂,
        hM _ (stepEnd_self b₂ b₂ ▸ MemMonolith.of_step b₂ b₂ b₂ (quasiLE_refl b₂))⟩ := by
    ext x
    change μ.1 (ψ.1 (ℓ.1 x)) = constEnd b₂ x
    have hℓx : ℓ.1 x = e := by
      change constEnd e x = e
      rw [constEnd_apply, add_neg_of_mem_idempotents he]
    rw [hℓx, stepEnd_of_not_quasiLE hb hnle, constEnd_apply]
  rwa [hleft, hright] at hcomp

/-- Theorem 2.12: For a commutative inverse semigroup `G` with at least two idempotents and any
subsemiring `E ⊆ End(G)` containing `M_G` and separated by idempotents, the restriction `R|_E` of
`R = R_I ⊓ R_L` is the monolith of `E`. -/
theorem monolithCon_restrict_isMonolith
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial)
    (E : AddMulSubsemigroup (SemigroupEnd G))
    (hM : ∀ m : SemigroupEnd G, MemMonolith G m → m ∈ E)
    (hSep : IsSeparatedByIdempotents (E : Set (SemigroupEnd G))) :
    IsMonolith (restrictRingCon (monolithCon G) E) := by
  have hConstMem : ∀ a : G, constEnd a ∈ E := fun a ↦
    hM _ (stepEnd_self a a ▸ MemMonolith.of_step a a a (quasiLE_refl a))
  refine ⟨?_, ?_⟩
  · rcases hE with ⟨e₁, he₁, e₂, he₂, hne_e⟩
    intro hbot
    let c₁ : E := ⟨constEnd e₁, hConstMem e₁⟩
    let c₂ : E := ⟨constEnd e₂, hConstMem e₂⟩
    have hrel : restrictRingCon (monolithCon G) E c₁ c₂ := monolithCon_constEnd e₁ e₂
    rw [hbot] at hrel
    exact constEnd_ne_of_mem_idempotents he₁ he₂ hne_e (congrArg Subtype.val hrel)
  · intro S hSne
    have hex : ∃ φ ψ : E, S φ ψ ∧ φ ≠ ψ := by
      by_contra hall
      push Not at hall
      apply hSne
      ext φ ψ
      exact ⟨fun h ↦ hall φ ψ h, fun h ↦ h ▸ S.refl φ⟩
    rcases hex with ⟨φ, ψ, hSφψ, hne_φψ⟩
    have hval_ne : φ.1 ≠ ψ.1 := fun h ↦ hne_φψ (Subtype.ext h)
    rcases hSep.2 φ.2 ψ.2 hval_ne with ⟨e, he, hfe⟩
    have hφe : φ.1 e ∈ AddInverseSemigroup.idempotents G := map_mem_idempotents φ.1 he
    have hψe : ψ.1 e ∈ AddInverseSemigroup.idempotents G := map_mem_idempotents ψ.1 he
    have h_either : ¬ QuasiLE (ψ.1 e) (φ.1 e) ∨ ¬ QuasiLE (φ.1 e) (ψ.1 e) := by
      by_cases h1 : QuasiLE (ψ.1 e) (φ.1 e)
      · right
        intro h2
        exact hfe (quasiLE_antisymm_of_mem_idempotents hφe hψe h2 h1)
      · exact Or.inl h1
    have h_const_le : ∀ {b₁ b₂ : G}, QuasiLE b₁ b₂ →
        S ⟨constEnd b₁, hConstMem b₁⟩ ⟨constEnd b₂, hConstMem b₂⟩ := by
      intro b₁ b₂ hb
      rcases h_either with h1 | h2
      · exact rel_constEnd_of_not_quasiLE E hM S hSφψ he h1 hb
      · exact rel_constEnd_of_not_quasiLE E hM S (S.symm hSφψ) he h2 hb
    have h_const_all : ∀ p q : G,
        S ⟨constEnd p, hConstMem p⟩ ⟨constEnd q, hConstMem q⟩ := by
      intro p q
      exact S.trans (h_const_le (quasiLE_add_right p q))
        (S.symm (h_const_le (quasiLE_add_left p q)))
    intro f g hR
    by_cases hfg : f = g
    · exact hfg ▸ S.refl f
    · have hfg' : f.1 ≠ g.1 := fun h ↦ hfg (Subtype.ext h)
      rcases hR with ⟨hI, hL⟩
      rcases hI with hIeq | ⟨r, hr⟩
      · exact False.elim (hfg' hIeq)
      · rcases hL with hLeq | ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
        · exact False.elim (hfg' hLeq)
        · let cu : E := ⟨constEnd u, hConstMem u⟩
          let cv : E := ⟨constEnd v, hConstMem v⟩
          let cr : E := ⟨constEnd r, hConstMem r⟩
          have huf : cu + f = f := by
            ext x
            change (u + -u) + f.1 x = f.1 x
            exact quasiLE_iff.mp (hu x)
          have hvg : cv + g = g := by
            ext x
            change (v + -v) + g.1 x = g.1 x
            exact quasiLE_iff.mp (hv x)
          have hrfg : cr + f = cr + g := by
            ext x
            change (r + -r) + f.1 x = (r + -r) + g.1 x
            rw [add_comm (r + -r) (f.1 x), add_comm (r + -r) (g.1 x)]
            exact congrArg (fun k ↦ k x) hr
          have h1 : S f (cr + f) := by
            have hadd := S.add (h_const_all u r) (S.refl f)
            rwa [huf] at hadd
          have h2 : S g (cr + g) := by
            have hadd := S.add (h_const_all v r) (S.refl g)
            rwa [hvg] at hadd
          rw [hrfg] at h1
          exact S.trans h1 (S.symm h2)

/-- Theorem 2.12: `E` is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_of_isSeparatedByIdempotents
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial)
    (E : AddMulSubsemigroup (SemigroupEnd G))
    (hM : ∀ m : SemigroupEnd G, MemMonolith G m → m ∈ E)
    (hSep : IsSeparatedByIdempotents (E : Set (SemigroupEnd G))) :
    IsSubdirectlyIrreducible E := by
  have hMon := monolithCon_restrict_isMonolith hE E hM hSep
  rcases hE with ⟨e₁, he₁, e₂, he₂, hne_e⟩
  let c₁ : E :=
    ⟨constEnd e₁, hM _ (stepEnd_self e₁ e₁ ▸ MemMonolith.of_step e₁ e₁ e₁ (quasiLE_refl e₁))⟩
  let c₂ : E :=
    ⟨constEnd e₂, hM _ (stepEnd_self e₂ e₂ ▸ MemMonolith.of_step e₂ e₂ e₂ (quasiLE_refl e₂))⟩
  have hne_c : c₁ ≠ c₂ := fun h ↦
    constEnd_ne_of_mem_idempotents he₁ he₂ hne_e (congrArg Subtype.val h)
  exact ⟨⟨⟨c₁, c₂, hne_c⟩⟩, restrictRingCon (monolithCon G) E, hMon⟩

/-- Corollary 2.13: If `G` contains at least two idempotents and `End(G)` is separated by
idempotents, then `R = R_I ⊓ R_L` is the monolith of `End(G)`. -/
theorem monolithCon_isMonolith
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial)
    (hSep : IsSeparatedByIdempotents (Set.univ : Set (SemigroupEnd G))) :
    IsMonolith (monolithCon G) := by
  let topE : AddMulSubsemigroup (SemigroupEnd G) :=
    { carrier := Set.univ
      nonempty' := ⟨1, trivial⟩
      add_mem' := fun _ _ ↦ trivial
      mul_mem' := fun _ _ ↦ trivial }
  have hMon := monolithCon_restrict_isMonolith hE topE (fun _ _ ↦ trivial) hSep
  refine ⟨?_, ?_⟩
  · intro hbot
    apply hMon.1
    ext f g
    change monolithCon G f.1 g.1 ↔ f = g
    rw [hbot]
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ h ▸ rfl⟩
  · intro S hSne a b hR
    let S' : RingCon topE := restrictRingCon S topE
    have hS'ne : S' ≠ ⊥ := by
      intro hbot
      apply hSne
      ext x y
      exact ⟨fun h ↦ Subtype.mk.inj ((RingCon.ext_iff.mp hbot ⟨x, trivial⟩ ⟨y, trivial⟩).mp h),
        fun h ↦ (RingCon.ext_iff.mp hbot ⟨x, trivial⟩ ⟨y, trivial⟩).mpr (Subtype.ext h)⟩
    have hR' : restrictRingCon (monolithCon G) topE ⟨a, trivial⟩ ⟨b, trivial⟩ := hR
    exact hMon.2 S' hS'ne hR'

/-- Corollary 2.13: If `G` contains at least two idempotents and `End(G)` is separated by
idempotents, then `End(G)` is subdirectly irreducible. -/
theorem isSubdirectlyIrreducible_semigroupEnd
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial)
    (hSep : IsSeparatedByIdempotents (Set.univ : Set (SemigroupEnd G))) :
    IsSubdirectlyIrreducible (SemigroupEnd G) := by
  rcases hSep.1 with ⟨f, _, g, _, hfg⟩
  exact ⟨⟨⟨f, g, hfg⟩⟩, monolithCon G, monolithCon_isMonolith hE hSep⟩

end Monolith

/-! ### Section 3: Idempotent Subsemigroup `E(G)` and Simplicity -/

section IdempotentsAlgebra

variable {G : Type*} [AddInverseSemigroup G] [Std.Commutative (α := G) (· + ·)]

/-- Every idempotent `e ∈ E(G)` satisfies `-e = e`. -/
@[simp]
lemma neg_of_mem_idempotents {e : G} (he : e ∈ AddInverseSemigroup.idempotents G) : -e = e := by
  have h1 : -e + -(-e) + -e = -e := AddInverseSemigroup.add_neg_add_self (-e)
  rw [AddInverseSemigroup.neg_neg, add_comm (-e) e, add_neg_of_mem_idempotents he] at h1
  rw [add_neg_of_mem_idempotents he] at h1
  exact h1.symm

/-- `E(G)` is closed under `+`. -/
lemma add_mem_idempotents {e₁ e₂ : G}
    (he₁ : e₁ ∈ AddInverseSemigroup.idempotents G)
    (he₂ : e₂ ∈ AddInverseSemigroup.idempotents G) :
    e₁ + e₂ ∈ AddInverseSemigroup.idempotents G := by
  change (e₁ + e₂) + (e₁ + e₂) = e₁ + e₂
  calc
    (e₁ + e₂) + (e₁ + e₂) = (e₁ + e₁) + (e₂ + e₂) := by
      simp only [add_assoc]
      congr 1
      rw [← add_assoc, add_comm e₂ e₁, add_assoc]
    _ = e₁ + e₂ := by rw [he₁, he₂]

instance : Add (AddInverseSemigroup.idempotents G) where
  add a b := ⟨a.1 + b.1, add_mem_idempotents a.2 b.2⟩

instance : Neg (AddInverseSemigroup.idempotents G) where
  neg a := a

instance : Sub (AddInverseSemigroup.idempotents G) where
  sub a b := a + b

instance : AddInverseSemigroup (AddInverseSemigroup.idempotents G) where
  add_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  sub_eq_add_neg _ _ := rfl
  neg_neg _ := rfl
  neg_add_rev a b := Subtype.ext (add_comm a.1 b.1)
  add_neg_add_self a := Subtype.ext (by
    change (a.1 + a.1) + a.1 = a.1
    rw [a.2, a.2])
  add_comm_of_idempotent {a b} _ _ := Subtype.ext (add_comm a.1 b.1)

instance : Std.Commutative (α := AddInverseSemigroup.idempotents G) (· + ·) where
  comm a b := Subtype.ext (add_comm a.1 b.1)

/-- `E(G)` is a semilattice (`SemilatticeSup`) under the order `e₁ ≤ e₂ ↔ QuasiLE e₁ e₂`. -/
instance : SemilatticeSup (AddInverseSemigroup.idempotents G) where
  sup a b := a + b
  le a b := QuasiLE a.1 b.1
  le_refl a := quasiLE_refl a.1
  le_trans _ _ _ := quasiLE_trans
  le_antisymm a b hab hba := Subtype.ext (quasiLE_antisymm_of_mem_idempotents a.2 b.2 hab hba)
  le_sup_left a b := quasiLE_add_right a.1 b.1
  le_sup_right a b := quasiLE_add_left a.1 b.1
  sup_le a b c hac hbc := add_quasiLE_iff.mpr ⟨hac, hbc⟩

@[simp]
lemma idempotents_le_iff (a b : AddInverseSemigroup.idempotents G) :
    a ≤ b ↔ QuasiLE a.1 b.1 := Iff.rfl

@[simp]
lemma idempotents_sup_coe (a b : AddInverseSemigroup.idempotents G) :
    (a ⊔ b).1 = a.1 + b.1 := rfl

/-- Canonical embedding of `End(E(G))` into `End(G)` via `φ ↦ (x ↦ (φ ⟨x + -x, _⟩).1)`. -/
def embedIdemEnd (φ : SemigroupEnd (AddInverseSemigroup.idempotents G)) : SemigroupEnd G :=
  SemigroupEnd.mk' (fun x ↦ (φ ⟨x + -x, add_neg_mem_idempotents x⟩).1) fun x y ↦ by
    have hid : (⟨(x + y) + -(x + y), add_neg_mem_idempotents (x + y)⟩ :
        AddInverseSemigroup.idempotents G) =
        ⟨x + -x, add_neg_mem_idempotents x⟩ + ⟨y + -y, add_neg_mem_idempotents y⟩ := by
      ext
      change (x + y) + -(x + y) = (x + -x) + (y + -y)
      rw [neg_add]
      simp only [add_assoc]
      congr 1
      rw [← add_assoc, add_comm y (-x), add_assoc]
    rw [hid, map_add]
    rfl

lemma embedIdemEnd_apply_idempotent (φ : SemigroupEnd (AddInverseSemigroup.idempotents G))
    (e : AddInverseSemigroup.idempotents G) :
    embedIdemEnd φ e.1 = (φ e).1 := by
  have hid : (⟨e.1 + -e.1, add_neg_mem_idempotents e.1⟩ :
      AddInverseSemigroup.idempotents G) = e :=
    Subtype.ext (add_neg_of_mem_idempotents e.2)
  change (φ ⟨e.1 + -e.1, add_neg_mem_idempotents e.1⟩).1 = (φ e).1
  rw [hid]

lemma embedIdemEnd_injective :
    Function.Injective (embedIdemEnd (G := G)) := by
  intro φ ψ h
  ext e
  have h1 := congrArg (fun f : SemigroupEnd G ↦ f e.1) h
  rwa [embedIdemEnd_apply_idempotent, embedIdemEnd_apply_idempotent] at h1

end IdempotentsAlgebra

/-- The subsemiring `E_{E(G)} = End(E(G))` embedded inside `End(G)`. -/
def idemSemigroupEnd (G : Type*) [AddInverseSemigroup G]
    [Std.Commutative (α := G) (· + ·)] :
    AddMulSubsemigroup (SemigroupEnd G) where
  carrier := Set.range embedIdemEnd
  nonempty' := ⟨embedIdemEnd 1, 1, rfl⟩
  add_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    refine ⟨φ + ψ, ?_⟩
    ext x
    rfl
  mul_mem' := by
    rintro _ _ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
    refine ⟨φ * ψ, ?_⟩
    ext x
    simp only [SemigroupEnd.mul_apply]
    have h1 : (⟨(ψ ⟨x + -x, add_neg_mem_idempotents x⟩).1 +
        -(ψ ⟨x + -x, add_neg_mem_idempotents x⟩).1,
        add_neg_mem_idempotents _⟩ : AddInverseSemigroup.idempotents G) =
        ψ ⟨x + -x, add_neg_mem_idempotents x⟩ :=
      Subtype.ext (add_neg_of_mem_idempotents (ψ ⟨x + -x, add_neg_mem_idempotents x⟩).2)
    exact congrArg (fun e ↦ (φ e).1) h1.symm

section IdempotentsAlgebra

variable {G : Type*} [AddInverseSemigroup G] [Std.Commutative (α := G) (· + ·)]

/-- Every subset of `End(E(G))` with at least two elements is separated by idempotents of `E(G)`. -/
lemma isSeparatedByIdempotents_idempotents
    (A : Set (SemigroupEnd (AddInverseSemigroup.idempotents G)))
    (hA : A.Nontrivial) : IsSeparatedByIdempotents A := by
  refine ⟨hA, fun f _ g _ hfg ↦ ?_⟩
  by_contra hall
  push Not at hall
  apply hfg
  ext e
  exact congrArg Subtype.val (hall e (Subtype.ext e.2))

/-- Theorem 3.1 (i): Let `G` have at least two idempotents and `E` be a subsemiring of `End(E(G))`
containing `M_{E(G)}`. If `E(G)` has both a least and a greatest element, then `E` is simple. -/
theorem isSimpleAlgebra_of_least_and_greatest
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial)
    (E : AddMulSubsemigroup (SemigroupEnd (AddInverseSemigroup.idempotents G)))
    (hM : ∀ m : SemigroupEnd (AddInverseSemigroup.idempotents G),
      MemMonolith (AddInverseSemigroup.idempotents G) m → m ∈ E)
    (hbot : ∃ e₀ : AddInverseSemigroup.idempotents G,
      ∀ e : AddInverseSemigroup.idempotents G, e₀ ≤ e)
    (htop : ∃ e₁ : AddInverseSemigroup.idempotents G,
      ∀ e : AddInverseSemigroup.idempotents G, e ≤ e₁) :
    IsSimpleAlgebra E := by
  have hIdemNontriv : (AddInverseSemigroup.idempotents
      (AddInverseSemigroup.idempotents G)).Nontrivial := by
    rcases hE with ⟨e₁, he₁, e₂, he₂, hne⟩
    refine ⟨⟨e₁, he₁⟩, Subtype.ext he₁, ⟨e₂, he₂⟩, Subtype.ext he₂, ?_⟩
    intro h
    exact hne (congrArg Subtype.val h)
  have hNontrivE : Nontrivial E := by
    rcases hE with ⟨e₁, he₁, e₂, he₂, hne⟩
    let i₁ : AddInverseSemigroup.idempotents G := ⟨e₁, he₁⟩
    let i₂ : AddInverseSemigroup.idempotents G := ⟨e₂, he₂⟩
    refine ⟨⟨⟨constEnd i₁,
        hM _ (stepEnd_self i₁ i₁ ▸ MemMonolith.of_step i₁ i₁ i₁ (quasiLE_refl i₁))⟩,
      ⟨constEnd i₂,
        hM _ (stepEnd_self i₂ i₂ ▸ MemMonolith.of_step i₂ i₂ i₂ (quasiLE_refl i₂))⟩, ?_⟩⟩
    intro h
    have hval := congrArg (fun f : E ↦ (f.1 i₁).1) h
    rw [constEnd_apply, constEnd_apply] at hval
    change e₁ + e₁ = e₂ + e₂ at hval
    rw [he₁, he₂] at hval
    exact hne hval
  have hSetNontriv : (E : Set (SemigroupEnd (AddInverseSemigroup.idempotents G))).Nontrivial := by
    rcases exists_pair_ne E with ⟨x, y, hxy⟩
    exact ⟨x.1, x.2, y.1, y.2, fun h ↦ hxy (Subtype.ext h)⟩
  have hMon := monolithCon_restrict_isMonolith hIdemNontriv E hM
    (isSeparatedByIdempotents_idempotents
      (E : Set (SemigroupEnd (AddInverseSemigroup.idempotents G))) hSetNontriv)
  rcases hbot with ⟨e₀, he₀⟩
  rcases htop with ⟨e₁, he₁⟩
  have hbot_eq : ∀ u : AddInverseSemigroup.idempotents G, e₀ + -e₀ + u = u := by
    intro u
    have h : (e₀.1 + -e₀.1) + (u.1 + -u.1) = u.1 + -u.1 := quasiLE_iff_idem.mp (he₀ u)
    rw [add_neg_of_mem_idempotents e₀.2, add_neg_of_mem_idempotents u.2] at h
    ext
    change (e₀.1 + e₀.1) + u.1 = u.1
    rwa [e₀.2]
  refine ⟨hNontrivE, fun S ↦ ?_⟩
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    ext f g
    refine ⟨fun _ ↦ trivial, fun _ ↦ hMon.2 S hS ?_⟩
    refine ⟨Or.inr ⟨e₁, ?_⟩, Or.inr ⟨⟨e₀, fun e ↦ hbot_eq (f.1 e)⟩, ⟨e₀, fun e ↦ hbot_eq (g.1 e)⟩⟩⟩
    ext e
    change (f.1 e + (e₁ + -e₁)).1 = (g.1 e + (e₁ + -e₁)).1
    congr 1
    have htop_f : f.1 e + e₁ = e₁ := by
      have hle : QuasiLE (f.1 e).1 e₁.1 := he₁ (f.1 e)
      rw [quasiLE_iff, add_neg_of_mem_idempotents (f.1 e).2] at hle
      exact Subtype.ext hle
    have htop_g : g.1 e + e₁ = e₁ := by
      have hle : QuasiLE (g.1 e).1 e₁.1 := he₁ (g.1 e)
      rw [quasiLE_iff, add_neg_of_mem_idempotents (g.1 e).2] at hle
      exact Subtype.ext hle
    have he₁_idem : e₁ + -e₁ = e₁ := add_neg_of_mem_idempotents (Subtype.ext e₁.2)
    rw [he₁_idem, htop_f, htop_g]

/-- Theorem 3.1 (ii): Let `G` have at least two idempotents and `E` be a subsemiring of
`End(E(G))` containing `M_{E(G)}` and `1`. If `E` is simple, then `E(G)` has both a least and
a greatest element. -/
theorem exists_least_and_greatest_of_isSimpleAlgebra
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial)
    (E : AddMulSubsemigroup (SemigroupEnd (AddInverseSemigroup.idempotents G)))
    (hM : ∀ m : SemigroupEnd (AddInverseSemigroup.idempotents G),
      MemMonolith (AddInverseSemigroup.idempotents G) m → m ∈ E)
    (h1 : (1 : SemigroupEnd (AddInverseSemigroup.idempotents G)) ∈ E)
    (hSimp : IsSimpleAlgebra E) :
    (∃ e₀ : AddInverseSemigroup.idempotents G,
      ∀ e : AddInverseSemigroup.idempotents G, e₀ ≤ e) ∧
    (∃ e₁ : AddInverseSemigroup.idempotents G,
      ∀ e : AddInverseSemigroup.idempotents G, e ≤ e₁) := by
  have hIdemNontriv : (AddInverseSemigroup.idempotents
      (AddInverseSemigroup.idempotents G)).Nontrivial := by
    rcases hE with ⟨e₁, he₁, e₂, he₂, hne⟩
    refine ⟨⟨e₁, he₁⟩, Subtype.ext he₁, ⟨e₂, he₂⟩, Subtype.ext he₂, ?_⟩
    intro h
    exact hne (congrArg Subtype.val h)
  have hSetNontriv : (E : Set (SemigroupEnd (AddInverseSemigroup.idempotents G))).Nontrivial := by
    have : Nontrivial E := hSimp.1
    rcases exists_pair_ne E with ⟨x, y, hxy⟩
    exact ⟨x.1, x.2, y.1, y.2, fun h ↦ hxy (Subtype.ext h)⟩
  have hSep :
      IsSeparatedByIdempotents (E : Set (SemigroupEnd (AddInverseSemigroup.idempotents G))) :=
    isSeparatedByIdempotents_idempotents
      (E : Set (SemigroupEnd (AddInverseSemigroup.idempotents G))) hSetNontriv
  have hMon := monolithCon_restrict_isMonolith hIdemNontriv E hM hSep
  have hMonTop : restrictRingCon (monolithCon (AddInverseSemigroup.idempotents G)) E = ⊤ := by
    rcases hSimp.2 (restrictRingCon (monolithCon (AddInverseSemigroup.idempotents G)) E) with h | h
    · exact False.elim (hMon.1 h)
    · exact h
  have ha_ex : ∃ a ∈ AddInverseSemigroup.idempotents G, True := by
    rcases hE with ⟨a, ha, _⟩
    exact ⟨a, ha, trivial⟩
  rcases ha_ex with ⟨a, ha, _⟩
  let a₀ : AddInverseSemigroup.idempotents G := ⟨a, ha⟩
  let idE : E := ⟨1, h1⟩
  let ca : E :=
    ⟨constEnd a₀, hM _ (stepEnd_self a₀ a₀ ▸ MemMonolith.of_step a₀ a₀ a₀ (quasiLE_refl a₀))⟩
  have hrel : restrictRingCon (monolithCon (AddInverseSemigroup.idempotents G)) E idE ca := by
    rw [hMonTop]
    trivial
  rcases hrel with ⟨hI, hL⟩
  refine ⟨?_, ?_⟩
  · rcases hL with hEq | ⟨⟨e₀, he₀⟩, _⟩
    · exfalso
      rcases hE with ⟨x₁, hx₁, x₂, hx₂, hne⟩
      have h1' :=
        congrArg (fun f : SemigroupEnd (AddInverseSemigroup.idempotents G) ↦ (f ⟨x₁, hx₁⟩).1) hEq
      have h2' :=
        congrArg (fun f : SemigroupEnd (AddInverseSemigroup.idempotents G) ↦ (f ⟨x₂, hx₂⟩).1) hEq
      change x₁ = (a₀ + -a₀).1 at h1'
      change x₂ = (a₀ + -a₀).1 at h2'
      exact hne (h1'.trans h2'.symm)
    · refine ⟨e₀, fun e ↦ ?_⟩
      have h := congrArg Subtype.val (he₀ e)
      change (e₀.1 + e₀.1) + e.1 = e.1 at h
      rw [e₀.2] at h
      refine quasiLE_iff_idem.mpr ?_
      rw [add_neg_of_mem_idempotents e₀.2, add_neg_of_mem_idempotents e.2]
      exact h
  · rcases hI with hEq | ⟨e₁, he₁⟩
    · exfalso
      rcases hE with ⟨x₁, hx₁, x₂, hx₂, hne⟩
      have h1' :=
        congrArg (fun f : SemigroupEnd (AddInverseSemigroup.idempotents G) ↦ (f ⟨x₁, hx₁⟩).1) hEq
      have h2' :=
        congrArg (fun f : SemigroupEnd (AddInverseSemigroup.idempotents G) ↦ (f ⟨x₂, hx₂⟩).1) hEq
      change x₁ = (a₀ + -a₀).1 at h1'
      change x₂ = (a₀ + -a₀).1 at h2'
      exact hne (h1'.trans h2'.symm)
    · refine ⟨e₁, fun e ↦ ?_⟩
      have he₁_mem :
          e₁ ∈ AddInverseSemigroup.idempotents (AddInverseSemigroup.idempotents G) :=
        Subtype.ext e₁.2
      have ha₀_mem :
          a₀ ∈ AddInverseSemigroup.idempotents (AddInverseSemigroup.idempotents G) :=
        Subtype.ext a₀.2
      have he₁_idem : e₁ + -e₁ = e₁ := add_neg_of_mem_idempotents he₁_mem
      have h_eval : ∀ x : AddInverseSemigroup.idempotents G, x + e₁ = a₀ + e₁ := by
        intro x
        have hx := congrArg (fun f : SemigroupEnd (AddInverseSemigroup.idempotents G) ↦ f x) he₁
        change x + (e₁ + -e₁) = (a₀ + -a₀) + (e₁ + -e₁) at hx
        rwa [he₁_idem, add_neg_of_mem_idempotents ha₀_mem] at hx
      have ha₀e₁ : a₀ + e₁ = e₁ :=
        ((Subtype.ext e₁.2 : e₁ + e₁ = e₁).symm.trans (h_eval e₁)).symm
      have hxe₁ : e + e₁ = e₁ := (h_eval e).trans ha₀e₁
      change e.1 + -e.1 + e₁.1 = e₁.1
      rw [add_neg_of_mem_idempotents e.2]
      exact congrArg Subtype.val hxe₁

/-- Corollary 3.2: For a commutative inverse semigroup `G` with at least two idempotents,
`End(E(G))` is simple iff `E(G)` has both a least and a greatest element. -/
theorem isSimpleAlgebra_idemSemigroupEnd_iff
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial) :
    IsSimpleAlgebra (SemigroupEnd (AddInverseSemigroup.idempotents G)) ↔
      (∃ e₀ : AddInverseSemigroup.idempotents G,
        ∀ e : AddInverseSemigroup.idempotents G, e₀ ≤ e) ∧
      (∃ e₁ : AddInverseSemigroup.idempotents G,
        ∀ e : AddInverseSemigroup.idempotents G, e ≤ e₁) := by
  let topE : AddMulSubsemigroup (SemigroupEnd (AddInverseSemigroup.idempotents G)) :=
    { carrier := Set.univ
      nonempty' := ⟨1, trivial⟩
      add_mem' := fun _ _ ↦ trivial
      mul_mem' := fun _ _ ↦ trivial }
  have hiff : IsSimpleAlgebra topE ↔
      IsSimpleAlgebra (SemigroupEnd (AddInverseSemigroup.idempotents G)) := by
    refine ⟨fun ⟨hN, hC⟩ ↦ ⟨?_, fun S ↦ ?_⟩, fun ⟨hN, hC⟩ ↦ ⟨?_, fun S ↦ ?_⟩⟩
    · have : Nontrivial topE := hN
      rcases exists_pair_ne topE with ⟨x, y, hxy⟩
      exact ⟨⟨x.1, y.1, fun h ↦ hxy (Subtype.ext h)⟩⟩
    · rcases hC (restrictRingCon S topE) with hbot | htop
      · left
        ext a b
        exact ⟨fun h ↦ Subtype.mk.inj ((RingCon.ext_iff.mp hbot ⟨a, trivial⟩ ⟨b, trivial⟩).mp h),
          fun h ↦ (RingCon.ext_iff.mp hbot ⟨a, trivial⟩ ⟨b, trivial⟩).mpr (Subtype.ext h)⟩
      · right
        ext a b
        exact RingCon.ext_iff.mp htop ⟨a, trivial⟩ ⟨b, trivial⟩
    · have : Nontrivial (SemigroupEnd (AddInverseSemigroup.idempotents G)) := hN
      rcases exists_pair_ne (SemigroupEnd (AddInverseSemigroup.idempotents G)) with ⟨x, y, hxy⟩
      exact ⟨⟨⟨x, trivial⟩, ⟨y, trivial⟩, fun h ↦ hxy (congrArg Subtype.val h)⟩⟩
    · let S' : RingCon (SemigroupEnd (AddInverseSemigroup.idempotents G)) :=
        { r := fun a b ↦ S ⟨a, trivial⟩ ⟨b, trivial⟩
          iseqv := ⟨fun a ↦ S.refl _, fun h ↦ S.symm h, fun h1 h2 ↦ S.trans h1 h2⟩
          add' := fun h1 h2 ↦ S.add h1 h2
          mul' := fun h1 h2 ↦ S.mul h1 h2 }
      rcases hC S' with hbot | htop
      · left
        ext a b
        exact ⟨fun h ↦ Subtype.ext ((RingCon.ext_iff.mp hbot a.1 b.1).mp h),
          fun h ↦ (RingCon.ext_iff.mp hbot a.1 b.1).mpr (congrArg Subtype.val h)⟩
      · right
        ext a b
        exact RingCon.ext_iff.mp htop a.1 b.1
  rw [← hiff]
  exact ⟨exists_least_and_greatest_of_isSimpleAlgebra hE topE (fun _ _ ↦ trivial) trivial,
    fun ⟨hb, ht⟩ ↦ isSimpleAlgebra_of_least_and_greatest hE topE (fun _ _ ↦ trivial) hb ht⟩

/-- Corollary 3.3: When `E(G)` is finite (with at least two elements), `End(E(G))` is simple iff
`E(G)` admits a lattice structure extending its semilattice order. -/
theorem isSimpleAlgebra_idemSemigroupEnd_iff_isLattice
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial)
    [Finite (AddInverseSemigroup.idempotents G)] :
    IsSimpleAlgebra (SemigroupEnd (AddInverseSemigroup.idempotents G)) ↔
      ∃ (L : Lattice (AddInverseSemigroup.idempotents G)),
        L.toSemilatticeSup =
          (inferInstance : SemilatticeSup (AddInverseSemigroup.idempotents G)) := by
  classical
  have : Fintype (AddInverseSemigroup.idempotents G) := Fintype.ofFinite _
  rw [isSimpleAlgebra_idemSemigroupEnd_iff hE]
  refine ⟨fun ⟨⟨e₀, he₀⟩, _⟩ ↦ ?_, fun ⟨L, hL⟩ ↦ ?_⟩
  · let lbFinset (a b : AddInverseSemigroup.idempotents G) :
        Finset (AddInverseSemigroup.idempotents G) :=
      Finset.univ.filter (fun z : AddInverseSemigroup.idempotents G ↦ z ≤ a ∧ z ≤ b)
    have hlbNonempty : ∀ a b, (lbFinset a b).Nonempty := fun a b ↦
      ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, he₀ a, he₀ b⟩⟩
    let infFn (a b : AddInverseSemigroup.idempotents G) : AddInverseSemigroup.idempotents G :=
      (lbFinset a b).sup' (hlbNonempty a b) id
    have hinf_le_left : ∀ a b, infFn a b ≤ a := fun a b ↦
      Finset.sup'_le _ _ fun z hz ↦ (Finset.mem_filter.mp hz).2.1
    have hinf_le_right : ∀ a b, infFn a b ≤ b := fun a b ↦
      Finset.sup'_le _ _ fun z hz ↦ (Finset.mem_filter.mp hz).2.2
    have hle_inf : ∀ a b c, a ≤ b → a ≤ c → a ≤ infFn b c := fun a b c hab hac ↦
      Finset.le_sup' id (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hab, hac⟩)
    refine ⟨{ inf := infFn
              inf_le_left := hinf_le_left
              inf_le_right := hinf_le_right
              le_inf := hle_inf }, rfl⟩
  · rcases hE with ⟨e₀, he₀, _⟩
    let i₀ : AddInverseSemigroup.idempotents G := ⟨e₀, he₀⟩
    have hfold : ∀ (l : List (AddInverseSemigroup.idempotents G))
        (acc : AddInverseSemigroup.idempotents G),
        L.toSemilatticeSup.toPartialOrder.le (l.foldl L.inf acc) acc ∧
          ∀ x ∈ l, L.toSemilatticeSup.toPartialOrder.le (l.foldl L.inf acc) x := by
      intro l
      induction l with
      | nil =>
        intro acc
        exact ⟨L.le_refl acc, fun _ hx ↦ nomatch hx⟩
      | cons a tl ih =>
        intro acc
        rcases ih (L.inf acc a) with ⟨hacc, htl⟩
        refine ⟨L.le_trans _ _ _ hacc (L.inf_le_left acc a), fun x hx ↦ ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact L.le_trans _ _ _ hacc (L.inf_le_right acc x)
        · exact htl x hmem
    have huniv : (Finset.univ : Finset (AddInverseSemigroup.idempotents G)).Nonempty :=
      ⟨i₀, Finset.mem_univ i₀⟩
    refine ⟨⟨Finset.univ.toList.foldl L.inf i₀, fun e ↦ ?_⟩,
      ⟨Finset.univ.sup' huniv id, fun e ↦ Finset.le_sup' id (Finset.mem_univ e)⟩⟩
    have hle : L.toSemilatticeSup.toPartialOrder.le (Finset.univ.toList.foldl L.inf i₀) e :=
      (hfold Finset.univ.toList i₀).2 e (Finset.mem_toList.mpr (Finset.mem_univ e))
    rw [hL] at hle
    exact hle

end IdempotentsAlgebra

/-! ### Theorem 3.4: Simplicity of `M_G` -/

section MonolithSimple

variable {G : Type*} [AddInverseSemigroup G] [Std.Commutative (α := G) (· + ·)]

/-- Every element `m ∈ M_G` satisfies `m(x) = m(x + -x)` for all `x ∈ G`. -/
lemma memMonolith_apply_add_neg {m : SemigroupEnd G} (hm : MemMonolith G m) (x : G) :
    m x = m (x + -x) := by
  induction hm with
  | of_step a b c hab =>
    by_cases hxc : QuasiLE x c
    · have hxc' : QuasiLE (x + -x) c := quasiLE_add_neg_left_iff.mpr hxc
      rw [stepEnd_of_quasiLE hab hxc, stepEnd_of_quasiLE hab hxc']
    · have hxc' : ¬ QuasiLE (x + -x) c := mt quasiLE_add_neg_left_iff.mp hxc
      rw [stepEnd_of_not_quasiLE hab hxc, stepEnd_of_not_quasiLE hab hxc']
  | add _ _ ih1 ih2 =>
    simp only [SemigroupEnd.add_apply, ih1, ih2]
  | mul _ _ _ ih2 =>
    simp only [SemigroupEnd.mul_apply, ih2]

/-- `M_G` is separated by idempotents whenever `|E(G)| ≥ 2`. -/
lemma isSeparatedByIdempotents_monolithSubsemiring [Nonempty G]
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial) :
    IsSeparatedByIdempotents (monolithSubsemiring G : Set (SemigroupEnd G)) := by
  refine ⟨?_, ?_⟩
  · rcases hE with ⟨e₁, he₁, e₂, he₂, hne_e⟩
    exact ⟨constEnd e₁, constEnd_mem_monolithSubsemiring e₁,
      constEnd e₂, constEnd_mem_monolithSubsemiring e₂,
      constEnd_ne_of_mem_idempotents he₁ he₂ hne_e⟩
  · intro f g hf hg hfg
    have hf' : MemMonolith G f := hf
    have hg' : MemMonolith G g := hg
    by_contra hall
    push Not at hall
    apply hfg
    ext x
    rw [memMonolith_apply_add_neg hf' x, memMonolith_apply_add_neg hg' x]
    exact hall (x + -x) (add_neg_mem_idempotents x)

/-- Every element `m ∈ M_G` is `R_I`-equivalent to some constant endomorphism `λ_a`. -/
lemma exists_conI_constEnd_of_memMonolith {m : SemigroupEnd G} (hm : MemMonolith G m) :
    ∃ a : G, conI G m (constEnd a) := by
  induction hm with
  | of_step a b c hab =>
    refine ⟨a, Or.inr ⟨a + b, ?_⟩⟩
    ext x
    simp only [SemigroupEnd.add_apply, constEnd_apply, neg_add]
    have hsum : (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
      simp only [add_assoc]
      congr 1
      rw [← add_assoc, add_comm b (-a), add_assoc]
    rw [hsum]
    by_cases hxc : QuasiLE x c
    · rw [stepEnd_of_quasiLE hab hxc]
    · rw [stepEnd_of_not_quasiLE hab hxc, ← add_assoc (b + -b), add_comm (b + -b) (a + -a),
        add_assoc (a + -a), add_neg_mem_idempotents b, ← add_assoc (a + -a) (a + -a) (b + -b),
        add_neg_mem_idempotents a]
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨a₁, ha₁⟩
    rcases ih2 with ⟨a₂, ha₂⟩
    refine ⟨a₁ + a₂, ?_⟩
    rw [← constEnd_add]
    exact (conI G).add ha₁ ha₂
  | mul _ _ ih1 ih2 =>
    rcases ih1 with ⟨a₁, ha₁⟩
    rcases ih2 with ⟨a₂, ha₂⟩
    refine ⟨a₁, ?_⟩
    have hmul := (conI G).mul ha₁ ha₂
    rw [constEnd_mul] at hmul
    exact hmul

/-- Every element `m ∈ M_G` has a `≤_q`-lower bounded range. -/
lemma exists_lowerBound_of_memMonolith {m : SemigroupEnd G} (hm : MemMonolith G m) :
    ∃ u : G, ∀ x : G, QuasiLE u (m x) := by
  induction hm with
  | of_step a b c hab =>
    refine ⟨a, fun x ↦ ?_⟩
    by_cases hxc : QuasiLE x c
    · rw [stepEnd_of_quasiLE hab hxc, quasiLE_add_neg_right_iff]
      exact quasiLE_refl a
    · rw [stepEnd_of_not_quasiLE hab hxc, quasiLE_add_neg_right_iff]
      exact hab
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨u₁, hu₁⟩
    rcases ih2 with ⟨u₂, hu₂⟩
    refine ⟨u₁, fun x ↦ ?_⟩
    rw [SemigroupEnd.add_apply, quasiLE_iff, ← add_assoc, quasiLE_iff.mp (hu₁ x)]
  | mul _ _ ih1 _ =>
    rcases ih1 with ⟨u₁, hu₁⟩
    exact ⟨u₁, fun x ↦ hu₁ _⟩

/-- Theorem 3.4: For any commutative inverse semigroup `G` with at least two idempotents, the
subsemiring `M_G` generated by all step endomorphisms `μ_{a,b,c}` is congruence-simple. -/
theorem isSimpleAlgebra_monolithSubsemiring [Nonempty G]
    (hE : (AddInverseSemigroup.idempotents G).Nontrivial) :
    IsSimpleAlgebra (monolithSubsemiring G) := by
  have hSep := isSeparatedByIdempotents_monolithSubsemiring hE
  have hMon := monolithCon_restrict_isMonolith hE (monolithSubsemiring G) (fun _ hm ↦ hm) hSep
  refine ⟨?_, fun S ↦ ?_⟩
  · rcases hSep.1 with ⟨f, hf, g, hg, hfg⟩
    exact ⟨⟨⟨f, hf⟩, ⟨g, hg⟩, fun h ↦ hfg (congrArg Subtype.val h)⟩⟩
  · by_cases hS : S = ⊥
    · exact Or.inl hS
    · right
      ext f g
      refine ⟨fun _ ↦ trivial, fun _ ↦ hMon.2 S hS ?_⟩
      rcases exists_conI_constEnd_of_memMonolith f.2 with ⟨af, haf⟩
      rcases exists_conI_constEnd_of_memMonolith g.2 with ⟨ag, hag⟩
      have hI : conI G f.1 g.1 :=
        (conI G).trans haf ((conI G).trans (conI_constEnd af ag) ((conI G).symm hag))
      rcases exists_lowerBound_of_memMonolith f.2 with ⟨uf, huf⟩
      rcases exists_lowerBound_of_memMonolith g.2 with ⟨ug, hug⟩
      exact ⟨hI, Or.inr ⟨⟨uf, huf⟩, ⟨ug, hug⟩⟩⟩

/-- Inline remark in Section 2 (`main.tex`, line 92): when `E(G)` is finite, `M_G` is closed under
right multiplication by arbitrary `f ∈ End(G)` (hence, together with `mul_mem_monolithSubsemiring`,
`M_G` is a two-sided ideal of `End(G)`). -/
theorem mul_right_mem_monolithSubsemiring_of_finite [Nonempty G]
    [Finite (AddInverseSemigroup.idempotents G)] {m : SemigroupEnd G}
    (hm : m ∈ monolithSubsemiring G) (f : SemigroupEnd G) :
    m * f ∈ monolithSubsemiring G := by
  classical
  have : Fintype (AddInverseSemigroup.idempotents G) := Fintype.ofFinite _
  have hstep : ∀ (a b c : G) (hab : QuasiLE a b),
      stepEnd a b c hab * f ∈ monolithSubsemiring G := by
    intro a b c hab
    let S : Finset (AddInverseSemigroup.idempotents G) :=
      Finset.univ.filter fun e : AddInverseSemigroup.idempotents G ↦ QuasiLE (f e.1) c
    by_cases hS : S.Nonempty
    · let g : AddInverseSemigroup.idempotents G := S.sup' hS id
      have hfg : QuasiLE (f g.1) c := by
        have hsup : ∀ (s : Finset (AddInverseSemigroup.idempotents G)) (hs : s.Nonempty),
            (∀ e ∈ s, QuasiLE (f e.1) c) → QuasiLE (f (s.sup' hs id).1) c := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
          | @insert e t het ih =>
            intro _ hmem
            by_cases ht : t.Nonempty
            · rw [Finset.sup'_insert ht]
              change QuasiLE (f (e.1 + (t.sup' ht id).1)) c
              rw [map_add]
              exact add_quasiLE_iff.mpr ⟨hmem e (Finset.mem_insert_self e t),
                ih ht fun z hz ↦ hmem z (Finset.mem_insert_of_mem hz)⟩
            · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ht
              change QuasiLE (f (({e} : Finset _).sup' _ id).1) c
              rw [Finset.sup'_singleton]
              exact hmem e (Finset.mem_insert_self e ∅)
        exact hsup S hS fun e he ↦ (Finset.mem_filter.mp he).2
      have hiff : ∀ x : G, QuasiLE (f x) c ↔ QuasiLE x g.1 := by
        intro x
        refine ⟨fun hfx ↦ ?_, fun hxg ↦ quasiLE_trans (map_quasiLE f.toAddHom hxg) hfg⟩
        let ex : AddInverseSemigroup.idempotents G := ⟨x + -x, add_neg_mem_idempotents x⟩
        have hex : ex ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ ex, ?_⟩
          have hneg : f (-x) = -(f x) := AddInverseSemigroup.map_neg f.toAddHom x
          change QuasiLE (f (x + -x)) c
          rw [map_add, hneg, quasiLE_add_neg_left_iff]
          exact hfx
        exact quasiLE_add_neg_left_iff.mp (Finset.le_sup' id hex)
      have heq : stepEnd a b c hab * f = stepEnd a b g.1 hab := by
        ext x
        rw [SemigroupEnd.mul_apply]
        by_cases hfx : QuasiLE (f x) c
        · rw [stepEnd_of_quasiLE hab hfx, stepEnd_of_quasiLE hab ((hiff x).mp hfx)]
        · rw [stepEnd_of_not_quasiLE hab hfx,
            stepEnd_of_not_quasiLE hab (mt (hiff x).mpr hfx)]
      rw [heq]
      exact stepEnd_mem_monolithSubsemiring a b g.1 hab
    · have heq : stepEnd a b c hab * f = constEnd b := by
        ext x
        rw [SemigroupEnd.mul_apply, constEnd_apply]
        have hnot : ¬ QuasiLE (f x) c := by
          intro hfx
          let ex : AddInverseSemigroup.idempotents G := ⟨x + -x, add_neg_mem_idempotents x⟩
          have hex : ex ∈ S := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ ex, ?_⟩
            have hneg : f (-x) = -(f x) := AddInverseSemigroup.map_neg f.toAddHom x
            change QuasiLE (f (x + -x)) c
            rw [map_add, hneg, quasiLE_add_neg_left_iff]
            exact hfx
          exact hS ⟨ex, hex⟩
        exact stepEnd_of_not_quasiLE hab hnot
      rw [heq]
      exact constEnd_mem_monolithSubsemiring b
  change MemMonolith G m at hm
  induction hm with
  | of_step a b c hab => exact hstep a b c hab
  | add _ _ ih1 ih2 =>
    rw [right_distrib]
    exact (monolithSubsemiring G).add_mem ih1 ih2
  | mul hf _ _ ih2 =>
    rw [mul_assoc]
    exact (monolithSubsemiring G).mul_mem hf ih2

end MonolithSimple

end Papers.arxiv_2009_08179
