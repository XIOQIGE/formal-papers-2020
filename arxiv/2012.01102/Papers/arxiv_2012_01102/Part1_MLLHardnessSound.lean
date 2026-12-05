module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Acclavio, Ross Horne, Lutz
   Straßburger, "An Analytic Propositional Proof System on Graphs", arXiv:2012.01102,
   https://arxiv.org/abs/2012.01102, DOI: https://doi.org/10.46298/lmcs-18(4:1)2022. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_01102.Part1_MLLHardness

/-!
# Two-Bucket `OneInThreeSAT` to `MLL-` Reduction: Soundness (with Mix)

Proves soundness of `oneInThreeToMLL` in unit-free multiplicative linear logic with mix (`MLL-`)
via single-step `⊗`-inversion over chain-locked pieces (`mllProves_tens_inv_of_pieces`) and atom
duality balance (`MLLProves.atomOcc_dual_eq`), yielding the exact equivalence
`mllProves_oneInThreeToMLL_iff`, using only standard Lean axioms.
-/

namespace Papers.arxiv_2012_01102

open Computability

public section

private lemma not_mllProves_atom (a : Atom) : ¬ MLLProves {.atom a} := by
  intro h
  have hd := MLLProves.atomOcc_dual_eq h a
  simp only [MLLSequent.atomOcc_singleton, MLLFormula.atomOcc_atom] at hd
  have hne : a ≠ atomDual a := (atomDual_ne_self a).symm
  simp [hne] at hd

private lemma not_mllProves_pos_tens (b v : ℕ) :
    ¬ MLLProves {.tens (.atom (.pos b)) (.atom (.pos v))} := by
  intro h
  have hd := MLLProves.atomOcc_dual_eq h (.pos b)
  change (MLLFormula.tens (.atom (.pos b)) (.atom (.pos v))).atomOcc (.pos b) =
    (MLLFormula.tens (.atom (.pos b)) (.atom (.pos v))).atomOcc (.neg b) at hd
  simp only [MLLFormula.atomOcc_tens, MLLFormula.atomOcc_atom] at hd
  have h1 : (LinearLogic.Literal.pos b : Atom) ≠ .neg b := by intro hc; cases hc
  have h2 : (LinearLogic.Literal.pos v : Atom) ≠ .neg b := by intro hc; cases hc
  simp only [↓reduceIte, h1, h2] at hd
  omega

/-- Structural invariant satisfied by every chain piece when all base atoms are `< N` and all
chain atoms are `≥ N`. -/
private def IsGoodBasePiece (N : ℕ) (φ : MLLFormula) : Prop :=
  (∀ b < N, φ.atomOcc (.neg b) = 0) ∧
  (∃ b < N, 1 ≤ φ.atomOcc (.pos b)) ∧
  (∀ ψ₁ ψ₂, φ = .tens ψ₁ ψ₂ → ¬ MLLProves {ψ₁} ∧ ¬ MLLProves {ψ₂}) ∧
  (∀ ψ₁ ψ₂, φ ≠ .par ψ₁ ψ₂)

private lemma isGoodBasePiece_chainPiece {N : ℕ} {bs : List ℕ} {base r : ℕ}
    (hbs : ∀ b ∈ bs, b < N) (hbase : N ≤ base) (hr : r < bs.length) :
    IsGoodBasePiece N (chainPiece bs base r) := by
  have hb : bs.getD r 0 < N := by
    rw [List.getD_eq_getElem (hn := hr)]
    exact hbs _ (List.getElem_mem hr)
  set x := bs.getD r 0
  rw [chainPiece_def]
  change IsGoodBasePiece N
    (if bs.length ≤ 1 then .atom (.pos x)
     else if r = 0 then .tens (.atom (.pos x)) (.atom (.pos base))
     else if r + 1 < bs.length then
       .tens (.atom (.neg (base + (r - 1)))) (.tens (.atom (.pos x)) (.atom (.pos (base + r))))
     else .tens (.atom (.neg (base + (bs.length - 2)))) (.atom (.pos x)))
  split_ifs with h1 h2 h3
  · refine ⟨fun b _ ↦ by simp, ⟨x, hb, by simp⟩, ?_, ?_⟩
    · intro _ _ h; cases h
    · intro _ _ h; cases h
  · refine ⟨fun b _ ↦ by simp, ⟨x, hb, by simp⟩, ?_, ?_⟩
    · intro _ _ h; cases h; exact ⟨not_mllProves_atom _, not_mllProves_atom _⟩
    · intro _ _ h; cases h
  · refine ⟨fun b hbN ↦ by simp [show base + (r - 1) ≠ b by omega], ⟨x, hb, by simp⟩, ?_, ?_⟩
    · intro _ _ h; cases h; exact ⟨not_mllProves_atom _, not_mllProves_pos_tens _ _⟩
    · intro _ _ h; cases h
  · refine ⟨fun b hbN ↦ by simp [show base + (bs.length - 2) ≠ b by omega],
      ⟨x, hb, by simp⟩, ?_, ?_⟩
    · intro _ _ h; cases h; exact ⟨not_mllProves_atom _, not_mllProves_atom _⟩
    · intro _ _ h; cases h

private lemma atomOcc_eq_zero_of_forall {Γ : MLLSequent} {a : Atom}
    (h : ∀ φ ∈ Γ, φ.atomOcc a = 0) : MLLSequent.atomOcc a Γ = 0 := by
  induction Γ using Multiset.induction with
  | empty => simp
  | @cons φ s ih =>
    rw [MLLSequent.atomOcc_cons, h φ (Multiset.mem_cons_self φ s),
      ih fun ψ hψ ↦ h ψ (Multiset.mem_cons_of_mem hψ)]

private lemma not_mllProves_of_all_goodBase {N : ℕ} {Γ : MLLSequent}
    (hgood : ∀ φ ∈ Γ, IsGoodBasePiece N φ) : ¬ MLLProves Γ := by
  intro h
  have hne : Γ ≠ 0 := MLLProves.nonempty h
  obtain ⟨φ, hφ⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨Δ, rfl⟩ := Multiset.exists_cons_of_mem hφ
  obtain ⟨b, hbN, hbpos⟩ := (hgood φ (Multiset.mem_cons_self φ Δ)).2.1
  have hd := MLLProves.atomOcc_dual_eq h (.pos b)
  have hneg : MLLSequent.atomOcc (.neg b) (φ ::ₘ Δ) = 0 :=
    atomOcc_eq_zero_of_forall fun ψ hψ ↦ (hgood ψ hψ).1 b hbN
  have hpos : 1 ≤ MLLSequent.atomOcc (.pos b) (φ ::ₘ Δ) := by
    rw [MLLSequent.atomOcc_cons]; omega
  change MLLSequent.atomOcc (.pos b) (φ ::ₘ Δ) = MLLSequent.atomOcc (.neg b) (φ ::ₘ Δ) at hd
  omega

/-- Single-step inversion for `⊗` in `MLL-` (with `mix`) when every side formula is a good base
piece: neither `mix` nor any side-piece `⊗` can fire before `.tens A₁ A₂` is split. -/
private lemma mllProves_tens_inv_of_pieces {N : ℕ} {A₁ A₂ : MLLFormula} {Γ : MLLSequent}
    (h : MLLProves (.tens A₁ A₂ ::ₘ Γ)) (hgood : ∀ φ ∈ Γ, IsGoodBasePiece N φ) :
    ∃ Γ₁ Γ₂ : MLLSequent, Γ₁ + Γ₂ = Γ ∧ MLLProves (A₁ ::ₘ Γ₁) ∧ MLLProves (A₂ ::ₘ Γ₂) := by
  obtain ⟨S, hS, h'⟩ : ∃ S : MLLSequent, (MLLFormula.tens A₁ A₂ ::ₘ Γ) = S ∧ MLLProves S :=
    ⟨_, rfl, h⟩
  cases h' with
  | ax a =>
    have hmem : .tens A₁ A₂ ∈ ({.atom a, .atom (atomDual a)} : MLLSequent) := by
      rw [← hS]; exact Multiset.mem_cons_self (.tens A₁ A₂) Γ
    simp at hmem
  | @par Δ B₁ B₂ _ =>
    have heq : MLLFormula.par B₁ B₂ ::ₘ Δ = MLLFormula.tens A₁ A₂ ::ₘ Γ := hS.symm
    have hne : MLLFormula.par B₁ B₂ ≠ .tens A₁ A₂ := by intro hc; cases hc
    have hmem : MLLFormula.par B₁ B₂ ∈ Γ := by
      have : MLLFormula.par B₁ B₂ ∈ (.tens A₁ A₂ ::ₘ Γ) := by
        rw [← heq]; exact Multiset.mem_cons_self _ _
      exact (Multiset.mem_cons.mp this).resolve_left hne
    exact absurd rfl ((hgood _ hmem).2.2.2 B₁ B₂)
  | @mix Δ₁ Δ₂ h₁ h₂ =>
    have heq : Δ₁ + Δ₂ = MLLFormula.tens A₁ A₂ ::ₘ Γ := hS.symm
    have hmem : .tens A₁ A₂ ∈ Δ₁ + Δ₂ := by
      rw [heq]; exact Multiset.mem_cons_self _ _
    rcases Multiset.mem_add.mp hmem with hA1 | hA2
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hA1
      rw [Multiset.cons_add] at heq
      have hsub : u + Δ₂ = Γ := (Multiset.cons_inj_right _).mp heq
      exact absurd h₂ (not_mllProves_of_all_goodBase fun φ hφ ↦
        hgood φ (hsub ▸ Multiset.mem_add.mpr (Or.inr hφ)))
    · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hA2
      rw [Multiset.add_cons] at heq
      have hsub : Δ₁ + u = Γ := (Multiset.cons_inj_right _).mp heq
      exact absurd h₁ (not_mllProves_of_all_goodBase fun φ hφ ↦
        hgood φ (hsub ▸ Multiset.mem_add.mpr (Or.inl hφ)))
  | @tens Δ₁ Δ₂ B₁ B₂ h₁ h₂ =>
    have heq : MLLFormula.tens B₁ B₂ ::ₘ (Δ₁ + Δ₂) = MLLFormula.tens A₁ A₂ ::ₘ Γ := hS.symm
    by_cases hBA : MLLFormula.tens B₁ B₂ = .tens A₁ A₂
    · cases hBA
      exact ⟨Δ₁, Δ₂, (Multiset.cons_inj_right _).mp heq, h₁, h₂⟩
    · have hB_in : MLLFormula.tens B₁ B₂ ∈ Γ := by
        have : MLLFormula.tens B₁ B₂ ∈ (.tens A₁ A₂ ::ₘ Γ) := by
          rw [← heq]; exact Multiset.mem_cons_self _ _
        exact (Multiset.mem_cons.mp this).resolve_left hBA
      have hA_in : MLLFormula.tens A₁ A₂ ∈ Δ₁ + Δ₂ := by
        have : MLLFormula.tens A₁ A₂ ∈ (.tens B₁ B₂ ::ₘ (Δ₁ + Δ₂)) := by
          rw [heq]; exact Multiset.mem_cons_self _ _
        exact (Multiset.mem_cons.mp this).resolve_left (Ne.symm hBA)
      have hBg := hgood _ hB_in
      rcases Multiset.mem_add.mp hA_in with hA1 | hA2
      · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hA1
        rw [Multiset.cons_add, Multiset.cons_swap] at heq
        have hsub : MLLFormula.tens B₁ B₂ ::ₘ (u + Δ₂) = Γ := (Multiset.cons_inj_right _).mp heq
        have hΔ₂_good : ∀ φ ∈ Δ₂, IsGoodBasePiece N φ := fun φ hφ ↦
          hgood φ (hsub ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hφ)))
        have hΔ₂_zero : Δ₂ = 0 := by
          by_contra hne
          obtain ⟨φ, hφ⟩ := Multiset.exists_mem_of_ne_zero hne
          obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hφ
          obtain ⟨b, hbN, hbpos⟩ := (hΔ₂_good φ (Multiset.mem_cons_self _ _)).2.1
          have hnegB₂ : B₂.atomOcc (.neg b) = 0 := by
            have := hBg.1 b hbN; simp only [MLLFormula.atomOcc_tens] at this; omega
          have hneg2 : MLLSequent.atomOcc (.neg b) (B₂ ::ₘ φ ::ₘ r) = 0 := by
            rw [MLLSequent.atomOcc_cons, hnegB₂,
              atomOcc_eq_zero_of_forall fun ψ hψ ↦ (hΔ₂_good ψ hψ).1 b hbN]
          have hd2 := MLLProves.atomOcc_dual_eq h₂ (.pos b)
          change MLLSequent.atomOcc (.pos b) (B₂ ::ₘ φ ::ₘ r) =
            MLLSequent.atomOcc (.neg b) (B₂ ::ₘ φ ::ₘ r) at hd2
          rw [hneg2] at hd2
          simp only [MLLSequent.atomOcc_cons] at hd2
          omega
        subst hΔ₂_zero
        exact absurd h₂ (hBg.2.2.1 B₁ B₂ rfl).2
      · obtain ⟨u, rfl⟩ := Multiset.exists_cons_of_mem hA2
        rw [Multiset.add_cons, Multiset.cons_swap] at heq
        have hsub : MLLFormula.tens B₁ B₂ ::ₘ (Δ₁ + u) = Γ := (Multiset.cons_inj_right _).mp heq
        have hΔ₁_good : ∀ φ ∈ Δ₁, IsGoodBasePiece N φ := fun φ hφ ↦
          hgood φ (hsub ▸ Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hφ)))
        have hΔ₁_zero : Δ₁ = 0 := by
          by_contra hne
          obtain ⟨φ, hφ⟩ := Multiset.exists_mem_of_ne_zero hne
          obtain ⟨r, rfl⟩ := Multiset.exists_cons_of_mem hφ
          obtain ⟨b, hbN, hbpos⟩ := (hΔ₁_good φ (Multiset.mem_cons_self _ _)).2.1
          have hnegB₁ : B₁.atomOcc (.neg b) = 0 := by
            have := hBg.1 b hbN; simp only [MLLFormula.atomOcc_tens] at this; omega
          have hneg1 : MLLSequent.atomOcc (.neg b) (B₁ ::ₘ φ ::ₘ r) = 0 := by
            rw [MLLSequent.atomOcc_cons, hnegB₁,
              atomOcc_eq_zero_of_forall fun ψ hψ ↦ (hΔ₁_good ψ hψ).1 b hbN]
          have hd1 := MLLProves.atomOcc_dual_eq h₁ (.pos b)
          change MLLSequent.atomOcc (.pos b) (B₁ ::ₘ φ ::ₘ r) =
            MLLSequent.atomOcc (.neg b) (B₁ ::ₘ φ ::ₘ r) at hd1
          rw [hneg1] at hd1
          simp only [MLLSequent.atomOcc_cons] at hd1
          omega
        subst hΔ₁_zero
        exact absurd h₁ (hBg.2.2.1 B₁ B₂ rfl).1

private lemma parFold_atomOcc {L : List MLLFormula} (hL : L ≠ []) (a : Atom) :
    (parFold L).atomOcc a = (L.map (MLLFormula.atomOcc a)).sum := by
  induction L with
  | nil => exact absurd rfl hL
  | cons φ rest ih =>
    cases rest with
    | nil => simp [parFold_singleton]
    | cons ψ rest' =>
      simp only [parFold_cons_cons, MLLFormula.atomOcc_par, List.map_cons, List.sum_cons]
      rw [ih (List.cons_ne_nil _ _)]
      simp

private lemma bucketT_atomOcc {n m : ℕ} (hn : 1 ≤ n) (a : Atom) :
    (bucketT n m).atomOcc a =
      match a with
      | .pos _ => 0
      | .neg b => if b < n + m then 1 else 0 := by
  rw [bucketT_def, parFold_atomOcc (by simp [bucketTAtoms_def]; omega), List.map_map]
  cases a with
  | pos k =>
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    simp [Function.comp_apply]
  | neg k =>
    rw [bucketTAtoms_def, list_sum_map_range_eq_finset_sum]
    simp only [Function.comp_apply, MLLFormula.atomOcc_atom]
    by_cases hk : k < n + m
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    · simp only [hk, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro b hb
      have hne : b ≠ k := fun h ↦ hk (h ▸ Finset.mem_range.mp hb)
      simp [hne]

private lemma bucketF_atomOcc_ge {n m w : ℕ} (hn : 1 ≤ n) (hw : n + m ≤ w) :
    (bucketF n m).atomOcc (.pos w) = 0 ∧ (bucketF n m).atomOcc (.neg w) = 0 := by
  have hne : ((bucketFAtoms n m).map fun a ↦ MLLFormula.atom (.neg a)) ≠ [] := by
    simp [bucketFAtoms_def]; omega
  constructor
  · rw [bucketF_def, parFold_atomOcc hne, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨b, _, rfl⟩ := hx
    simp [Function.comp_apply]
  · rw [bucketF_def, parFold_atomOcc hne, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    have hblt : (b : ℕ) < n + m := by
      rw [bucketFAtoms_def, List.mem_append] at hb
      rcases hb with hb | hb
      · exact List.mem_range.mp hb
      · rw [List.mem_map] at hb; obtain ⟨k, hk, rfl⟩ := hb
        have hlt : k < m := List.mem_range.mp hk
        change n + k < n + m; omega
    have hne' : (b : ℕ) ≠ w := Nat.ne_of_lt (lt_of_lt_of_le hblt hw)
    simp [Function.comp_apply, hne']

private lemma itemBaseAtoms_length_le (Ψ : OneInThreeSATInstance) (v : ℕ) (pol : Bool) :
    (itemBaseAtoms Ψ v pol).length ≤ 1 + 3 * Ψ.clauses.length := by
  rw [itemBaseAtoms_def, List.length_cons, List.length_flatMap]
  have hle : ∀ c ∈ List.range Ψ.clauses.length, (litClauseAtoms Ψ v pol c).length ≤ 3 := by
    intro c _
    rw [litClauseAtoms_def]
    simp only [List.length_append]
    split_ifs <;> simp
  have hsum : ((List.range Ψ.clauses.length).map fun c ↦ (litClauseAtoms Ψ v pol c).length).sum ≤
      3 * Ψ.clauses.length := by
    rw [list_sum_map_range_eq_finset_sum]
    calc ∑ c ∈ Finset.range Ψ.clauses.length, (litClauseAtoms Ψ v pol c).length
        ≤ ∑ _c ∈ Finset.range Ψ.clauses.length, 3 :=
          Finset.sum_le_sum fun c hc ↦ hle c (List.mem_range.mpr (Finset.mem_range.mp hc))
      _ = 3 * Ψ.clauses.length := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
  omega

private lemma itemBaseAtoms_lt {Ψ : OneInThreeSATInstance} {v : ℕ} (hv : v < Ψ.numVars)
    (pol : Bool) {b : ℕ} (hb : b ∈ itemBaseAtoms Ψ v pol) :
    b < Ψ.numVars + Ψ.clauses.length := by
  rw [itemBaseAtoms_def, List.mem_cons] at hb
  rcases hb with rfl | hb
  · omega
  · rw [List.mem_flatMap] at hb
    obtain ⟨c, hc, hbc⟩ := hb
    have hclt : c < Ψ.clauses.length := List.mem_range.mp hc
    rw [litClauseAtoms_def] at hbc
    simp only [List.mem_append] at hbc
    rcases hbc with (h1 | h2) | h3
    · split_ifs at h1 <;> simp_all
    · split_ifs at h2 <;> simp_all
    · split_ifs at h3 <;> simp_all

private lemma chainPiece_atomOcc_pos_base {N : ℕ} {bs : List ℕ} {base r b : ℕ}
    (hbase : N ≤ base) (hb : b < N) :
    (chainPiece bs base r).atomOcc (.pos b) = if bs.getD r 0 = b then 1 else 0 := by
  set x := bs.getD r 0
  rw [chainPiece_def]
  change (if bs.length ≤ 1 then MLLFormula.atom (.pos x)
    else if r = 0 then .tens (.atom (.pos x)) (.atom (.pos base))
    else if r + 1 < bs.length then
      .tens (.atom (.neg (base + (r - 1)))) (.tens (.atom (.pos x)) (.atom (.pos (base + r))))
    else .tens (.atom (.neg (base + (bs.length - 2)))) (.atom (.pos x))).atomOcc (.pos b) =
    if x = b then 1 else 0
  have h1 : base ≠ b := by omega
  have h2 : base + r ≠ b := by omega
  by_cases ha : bs.length ≤ 1
  · simp only [ha, ↓reduceIte, MLLFormula.atomOcc_atom]
    by_cases hxb : x = b <;> simp [hxb]
  · simp only [ha, ↓reduceIte]
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, MLLFormula.atomOcc_tens, MLLFormula.atomOcc_atom]
      by_cases hxb : x = b <;> simp [hxb, h1]
    · simp only [hr0, ↓reduceIte]
      by_cases hlt : r + 1 < bs.length
      · simp only [hlt, ↓reduceIte, MLLFormula.atomOcc_tens, MLLFormula.atomOcc_atom]
        by_cases hxb : x = b <;> simp [hxb, h2]
      · simp only [hlt, ↓reduceIte, MLLFormula.atomOcc_tens, MLLFormula.atomOcc_atom]
        by_cases hxb : x = b <;> simp [hxb]

private lemma chainPiece_atomOcc_pos_link {N : ℕ} {bs : List ℕ} {base r : ℕ}
    (hbs : ∀ b ∈ bs, b < N) (hbase : N ≤ base) (hr : r + 1 < bs.length) :
    (chainPiece bs base r).atomOcc (.pos (base + r)) = 1 := by
  have hb : bs.getD r 0 < N := by
    rw [List.getD_eq_getElem (hn := by omega)]
    exact hbs _ (List.getElem_mem (by omega))
  set x := bs.getD r 0
  rw [chainPiece_def]
  have h1 : ¬ bs.length ≤ 1 := by omega
  change (if bs.length ≤ 1 then MLLFormula.atom (.pos x)
    else if r = 0 then .tens (.atom (.pos x)) (.atom (.pos base))
    else if r + 1 < bs.length then
      .tens (.atom (.neg (base + (r - 1)))) (.tens (.atom (.pos x)) (.atom (.pos (base + r))))
    else .tens (.atom (.neg (base + (bs.length - 2)))) (.atom (.pos x))).atomOcc
    (.pos (base + r)) = 1
  simp only [h1, ↓reduceIte]
  by_cases h2 : r = 0
  · subst h2; simp [show x ≠ base by omega]
  · simp [h2, hr, show x ≠ base + r by omega]

private lemma chainPiece_atomOcc_neg_chain {bs : List ℕ} {base r w : ℕ}
    (hr : r < bs.length) (hpos : 0 < (chainPiece bs base r).atomOcc (.neg w)) :
    2 ≤ bs.length ∧ 1 ≤ r ∧ w = base + (r - 1) := by
  rw [chainPiece_def] at hpos
  dsimp only at hpos
  split_ifs at hpos with h1 h2 h3
  · simp at hpos
  · simp at hpos
  · simp only [MLLFormula.atomOcc_tens, MLLFormula.atomOcc_atom] at hpos
    have h0 : (LinearLogic.Literal.neg (base + (r - 1)) : Atom) = .neg w := by
      by_contra hne; simp [hne] at hpos
    exact ⟨by omega, by omega, by cases h0; rfl⟩
  · simp only [MLLFormula.atomOcc_tens, MLLFormula.atomOcc_atom] at hpos
    have h0 : (LinearLogic.Literal.neg (base + (bs.length - 2)) : Atom) = .neg w := by
      by_contra hne; simp [hne] at hpos
    exact ⟨by omega, by omega, by cases h0; omega⟩

private lemma chainBase_inj {n m s₁ s₂ r₁ r₂ : ℕ}
    (hr₁ : r₁ < 1 + 3 * m) (hr₂ : r₂ < 1 + 3 * m)
    (heq : n + m + s₁ * (1 + 3 * m) + r₁ = n + m + s₂ * (1 + 3 * m) + r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  have hpos : 0 < 1 + 3 * m := by omega
  have h' : s₁ * (1 + 3 * m) + r₁ = s₂ * (1 + 3 * m) + r₂ := by omega
  have hq : (s₁ * (1 + 3 * m) + r₁) / (1 + 3 * m) = (s₂ * (1 + 3 * m) + r₂) / (1 + 3 * m) :=
    congrArg (· / (1 + 3 * m)) h'
  rw [mul_comm s₁ _, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr₁, add_zero,
    mul_comm s₂ _, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr₂, add_zero] at hq
  exact ⟨hq, by rw [hq] at h'; omega⟩

private lemma chainBase_of_slot (n m s : ℕ) :
    chainBase n m (s / 2) (decide (s % 2 = 0)) = n + m + s * (1 + 3 * m) := by
  rw [chainBase_def]
  have : 2 * (s / 2) + cond (decide (s % 2 = 0)) 0 1 = s := by
    by_cases h : s % 2 = 0 <;> simp [h] <;> omega
  rw [this]

private lemma chainPiece_ge2_inj {Ψ : OneInThreeSATInstance} {s₁ s₂ r₁ r₂ : ℕ}
    (h1 : 2 ≤ (itemBaseAtoms Ψ (s₁ / 2) (decide (s₁ % 2 = 0))).length)
    (hr₁ : r₁ < (itemBaseAtoms Ψ (s₁ / 2) (decide (s₁ % 2 = 0))).length)
    (hr₂ : r₂ < (itemBaseAtoms Ψ (s₂ / 2) (decide (s₂ % 2 = 0))).length)
    (heq :
      chainPiece (itemBaseAtoms Ψ (s₁ / 2) (decide (s₁ % 2 = 0)))
        (chainBase Ψ.numVars Ψ.clauses.length (s₁ / 2) (decide (s₁ % 2 = 0))) r₁ =
      chainPiece (itemBaseAtoms Ψ (s₂ / 2) (decide (s₂ % 2 = 0)))
        (chainBase Ψ.numVars Ψ.clauses.length (s₂ / 2) (decide (s₂ % 2 = 0))) r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  set bs₁ := itemBaseAtoms Ψ (s₁ / 2) (decide (s₁ % 2 = 0))
  set bs₂ := itemBaseAtoms Ψ (s₂ / 2) (decide (s₂ % 2 = 0))
  have hlen₁ : bs₁.length ≤ 1 + 3 * Ψ.clauses.length := itemBaseAtoms_length_le Ψ _ _
  have hlen₂ : bs₂.length ≤ 1 + 3 * Ψ.clauses.length := itemBaseAtoms_length_le Ψ _ _
  rw [chainBase_of_slot, chainBase_of_slot] at heq
  rw [chainPiece_def, chainPiece_def] at heq
  dsimp only at heq
  have hnot1 : ¬ bs₁.length ≤ 1 := by omega
  simp only [hnot1, ↓reduceIte] at heq
  by_cases h1b : bs₂.length ≤ 1
  · simp only [h1b, ↓reduceIte] at heq
    split_ifs at heq
  · simp only [h1b, ↓reduceIte] at heq
    by_cases ha : r₁ = 0 <;> by_cases hb : r₂ = 0
    · simp only [ha, hb, ↓reduceIte] at heq
      injection heq with _ hR
      injection hR with hA
      injection hA with hv
      have ⟨hs, _⟩ := chainBase_inj (n := Ψ.numVars) (m := Ψ.clauses.length)
        (s₁ := s₁) (s₂ := s₂) (r₁ := 0) (r₂ := 0) (by omega) (by omega)
        (by simpa only [add_zero] using hv)
      exact ⟨hs, by omega⟩
    · simp only [ha, hb, ↓reduceIte] at heq
      split_ifs at heq <;> (injection heq with hL _; injection hL with hA; cases hA)
    · simp only [ha, hb, ↓reduceIte] at heq
      split_ifs at heq <;> (injection heq with hL _; injection hL with hA; cases hA)
    · simp only [ha, hb, ↓reduceIte] at heq
      by_cases hlt1 : r₁ + 1 < bs₁.length <;> by_cases hlt2 : r₂ + 1 < bs₂.length
      · simp only [hlt1, hlt2, ↓reduceIte] at heq
        injection heq with _ hR
        injection hR with _ hRR
        injection hRR with hA
        injection hA with hv
        have ⟨hs, hr⟩ := chainBase_inj (n := Ψ.numVars) (m := Ψ.clauses.length)
          (r₁ := r₁) (r₂ := r₂) (by omega) (by omega) hv
        exact ⟨hs, hr⟩
      · simp only [hlt1, hlt2, ↓reduceIte] at heq
        injection heq with _ hR; cases hR
      · simp only [hlt1, hlt2, ↓reduceIte] at heq
        injection heq with _ hR; cases hR
      · simp only [hlt1, hlt2, ↓reduceIte] at heq
        injection heq with hL _
        injection hL with hA
        injection hA with hv
        have ⟨hs, _⟩ := chainBase_inj (n := Ψ.numVars) (m := Ψ.clauses.length)
          (r₁ := bs₁.length - 2) (r₂ := bs₂.length - 2) (by omega) (by omega) hv
        subst hs
        exact ⟨rfl, by omega⟩

private lemma list_filter_range_getD_eq_count (L : List ℕ) (x : ℕ) :
    ((List.range L.length).filter fun r ↦ decide (L.getD r 0 = x)).length = L.count x := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.count_cons,
      List.getD_cons_zero]
    have hfilt :
        ((List.range t.length).map Nat.succ).filter (fun r ↦ decide ((a :: t).getD r 0 = x)) =
          ((List.range t.length).filter (fun r ↦ decide (t.getD r 0 = x))).map Nat.succ := by
      rw [List.filter_map]; rfl
    rw [hfilt]
    by_cases hax : a = x
    · subst hax
      simp only [decide_true, List.length_cons, List.length_map, ih, beq_self_eq_true, ↓reduceIte]
    · simp only [hax, decide_false, Bool.false_eq_true, List.length_map, ih, beq_iff_eq,
        ↓reduceIte, add_zero]

private lemma list_sum_map_finRange {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ v : Fin n, f v := by
  have h1 : (List.finRange n).map f =
      (List.range n).map fun i ↦ if h : i < n then f ⟨i, h⟩ else 0 := by
    refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
    have hilt : i < n := by simpa using hi
    simp [hilt]
  rw [h1, list_sum_map_range_eq_finset_sum,
    ← Fin.sum_univ_eq_sum_range (fun i ↦ if h : i < n then f ⟨i, h⟩ else 0)]
  refine Finset.sum_congr rfl fun v _ ↦ by simp [v.2]

/-- Soundness of `oneInThreeToMLL`: every `MLL-`-provable image comes from a satisfiable
`OneInThreeSAT` instance. -/
public theorem mllProves_oneInThree_sound {Ψ : OneInThreeSATInstance}
    (hprov : MLLProves {oneInThreeToMLL Ψ}) :
    0 < countOneInThreeSAT Ψ := by
  by_cases hn0 : Ψ.numVars = 0
  · rw [countOneInThreeSAT_def, Finset.card_pos]
    refine ⟨fun i ↦ Fin.elim0 (hn0 ▸ i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c _ ↦ ?_⟩⟩
    exact absurd c.1.1.isLt (by omega)
  · rw [oneInThreeToMLL_def] at hprov
    simp only [hn0, ↓reduceIte] at hprov
    have hn_pos : 1 ≤ Ψ.numVars := by omega
    set n := Ψ.numVars
    set m := Ψ.clauses.length
    set N := n + m
    have h1 := mllProves_par_inv.mp hprov
    rw [Multiset.cons_swap, allLitItemsFormula_def] at h1
    have hne_s : List.range (2 * n) ≠ [] := by simp; omega
    have hne_ch : ∀ s ∈ List.range (2 * n),
        chainPieces (itemBaseAtoms Ψ (s / 2) (decide (s % 2 = 0)))
          (chainBase n m (s / 2) (decide (s % 2 = 0))) ≠ [] := fun _ _ ↦ by
      simp [chainPieces_def, itemBaseAtoms_def]
    have h1' : MLLProves (parFold ((List.range (2 * n)).map fun s ↦
        parFold (chainPieces (itemBaseAtoms Ψ (s / 2) (decide (s % 2 = 0)))
          (chainBase n m (s / 2) (decide (s % 2 = 0))))) ::ₘ
        {.tens (bucketT n m) (bucketF n m)}) := h1
    have h2 := (mllProves_parFold_map_iff (List.range (2 * n))
      (fun s ↦ chainPieces (itemBaseAtoms Ψ (s / 2) (decide (s % 2 = 0)))
        (chainBase n m (s / 2) (decide (s % 2 = 0))))
      hne_s hne_ch {.tens (bucketT n m) (bucketF n m)}).mp h1'
    set bsOf : ℕ → List ℕ := fun s ↦ itemBaseAtoms Ψ (s / 2) (decide (s % 2 = 0))
    set baseOf : ℕ → ℕ := fun s ↦ chainBase n m (s / 2) (decide (s % 2 = 0))
    set allPieces : List MLLFormula :=
      (List.range (2 * n)).flatMap fun s ↦ chainPieces (bsOf s) (baseOf s)
    have h2' : MLLProves (.tens (bucketT n m) (bucketF n m) ::ₘ (allPieces : MLLSequent)) := by
      simpa [add_comm] using h2
    have hall_mem : ∀ φ ∈ allPieces,
        ∃ s < 2 * n, ∃ r < (bsOf s).length, φ = chainPiece (bsOf s) (baseOf s) r := by
      intro φ hφ
      rw [List.mem_flatMap] at hφ
      obtain ⟨s, hs, hφs⟩ := hφ
      rw [chainPieces_def, List.mem_map] at hφs
      obtain ⟨r, hr, rfl⟩ := hφs
      exact ⟨s, List.mem_range.mp hs, r, List.mem_range.mp hr, rfl⟩
    have hgood_all : ∀ φ ∈ (allPieces : MLLSequent), IsGoodBasePiece N φ := by
      intro φ hφ
      obtain ⟨s, hs, r, hr, rfl⟩ := hall_mem φ (Multiset.mem_coe.mp hφ)
      refine isGoodBasePiece_chainPiece
        (fun b hb ↦ itemBaseAtoms_lt (by omega) _ hb)
        (by simp [baseOf, chainBase_def, N]) hr
    obtain ⟨ΓT, ΓF, hadd, hT, hF⟩ := mllProves_tens_inv_of_pieces h2' hgood_all
    have hΓT_le : ΓT ≤ (allPieces : MLLSequent) := by
      rw [← hadd]; exact Multiset.le_add_right _ _
    have hΓF_le : ΓF ≤ (allPieces : MLLSequent) := by
      rw [← hadd]; exact Multiset.le_add_left _ _
    have hΓT_sub : ∀ φ ∈ ΓT, φ ∈ allPieces := fun φ hφ ↦
      Multiset.mem_coe.mp (Multiset.mem_of_le hΓT_le hφ)
    have hcount_ge2 : ∀ {s r : ℕ}, s < 2 * n → 2 ≤ (bsOf s).length → r < (bsOf s).length →
        allPieces.count (chainPiece (bsOf s) (baseOf s) r) = 1 := by
      intro s r hs hlen hr
      rw [List.count_flatMap, list_sum_map_range_eq_finset_sum]
      have hsum_s :
          (∑ x ∈ Finset.range (2 * n),
            (chainPieces (bsOf x) (baseOf x)).count (chainPiece (bsOf s) (baseOf s) r)) =
          (chainPieces (bsOf s) (baseOf s)).count (chainPiece (bsOf s) (baseOf s) r) := by
        refine Finset.sum_eq_single s ?_ (fun hnot ↦ absurd (Finset.mem_range.mpr hs) hnot)
        intro s' _ hne
        rw [List.count_eq_zero]
        intro hmem
        rw [chainPieces_def, List.mem_map] at hmem
        obtain ⟨r', hr', heq⟩ := hmem
        exact hne (chainPiece_ge2_inj hlen hr (List.mem_range.mp hr') heq.symm).1.symm
      simp only [Function.comp_apply]
      rw [hsum_s, chainPieces_def, List.count_eq_countP, List.countP_map,
        List.countP_eq_length_filter]
      have hsub : ∀ r' ∈ List.range (bsOf s).length,
          ((· == chainPiece (bsOf s) (baseOf s) r) ∘ chainPiece (bsOf s) (baseOf s)) r' =
            decide (r' = r) := by
        intro r' hr'
        simp only [Function.comp_apply]
        by_cases heq : r' = r
        · subst heq; simp
        · simp only [heq, decide_false, beq_eq_false_iff_ne]
          intro hc
          exact heq (chainPiece_ge2_inj hlen hr (List.mem_range.mp hr') hc.symm).2.symm
      rw [List.filter_congr hsub]
      have hnd : ((List.range (bsOf s).length).filter fun r' ↦ decide (r' = r)).Nodup :=
        List.Nodup.filter _ List.nodup_range
      have hmem : ∀ x, x ∈ ((List.range (bsOf s).length).filter fun r' ↦ decide (r' = r)) ↔
          x = r := by
        intro x; simp [List.mem_filter, List.mem_range]; omega
      cases hL : (List.range (bsOf s).length).filter (fun r' ↦ decide (r' = r)) with
      | nil => exact absurd ((hmem r).mpr rfl) (by simp [hL])
      | cons a t =>
        have ha : a = r := (hmem a).mp (by simp [hL])
        subst ha
        cases t with
        | nil => rfl
        | cons b t' =>
          have hb : b = a := (hmem b).mp (by simp [hL])
          subst hb
          rw [hL, List.nodup_cons] at hnd
          exact absurd List.mem_cons_self hnd.1
    have hchain_prop_gen : ∀ {Bform : MLLFormula} {Δ : MLLSequent},
        MLLProves (Bform ::ₘ Δ) → Δ ≤ (allPieces : MLLSequent) →
        (∀ w, N ≤ w → Bform.atomOcc (.pos w) = 0 ∧ Bform.atomOcc (.neg w) = 0) →
        ∀ {s : ℕ}, s < 2 * n → 2 ≤ (bsOf s).length →
          chainPiece (bsOf s) (baseOf s) 0 ∈ Δ →
          ∀ r < (bsOf s).length, chainPiece (bsOf s) (baseOf s) r ∈ Δ := by
      intro Bform Δ hBΔ hΔle hBzero s hs hlen h0 r
      induction r with
      | zero => intro _; exact h0
      | succ r ih =>
        intro hr
        have hprev := ih (by omega)
        set w := baseOf s + r
        have hwN : N ≤ w := by dsimp only [w, baseOf, N]; rw [chainBase_def]; omega
        have hpos_occ : 1 ≤ MLLSequent.atomOcc (.pos w) Δ := by
          obtain ⟨u, hu⟩ := Multiset.exists_cons_of_mem hprev
          rw [hu, MLLSequent.atomOcc_cons,
            chainPiece_atomOcc_pos_link (fun b hb ↦ itemBaseAtoms_lt (by omega) _ hb)
              (by dsimp only [baseOf]; rw [chainBase_def]; omega) hr]
          omega
        have hd := MLLProves.atomOcc_dual_eq hBΔ (.pos w)
        change MLLSequent.atomOcc (.pos w) (Bform ::ₘ Δ) =
          MLLSequent.atomOcc (.neg w) (Bform ::ₘ Δ) at hd
        rw [MLLSequent.atomOcc_cons, MLLSequent.atomOcc_cons,
          (hBzero w hwN).1, (hBzero w hwN).2, zero_add, zero_add] at hd
        have hex_neg : ∃ ψ ∈ Δ, 0 < ψ.atomOcc (.neg w) := by
          by_contra hnone
          push Not at hnone
          have h0' := atomOcc_eq_zero_of_forall fun ψ hψ ↦ Nat.eq_zero_of_le_zero (hnone ψ hψ)
          omega
        obtain ⟨ψ, hψ_in, hψ_occ⟩ := hex_neg
        obtain ⟨s', hs', r', hr', rfl⟩ :=
          hall_mem ψ (Multiset.mem_coe.mp (Multiset.mem_of_le hΔle hψ_in))
        obtain ⟨_, hr'1, hw_eq⟩ := chainPiece_atomOcc_neg_chain hr' hψ_occ
        have hlen₁ : (bsOf s).length ≤ 1 + 3 * m := itemBaseAtoms_length_le Ψ _ _
        have hlen₂ : (bsOf s').length ≤ 1 + 3 * m := itemBaseAtoms_length_le Ψ _ _
        have hw_eq' : n + m + s * (1 + 3 * m) + r = n + m + s' * (1 + 3 * m) + (r' - 1) := by
          rw [← chainBase_of_slot n m s, ← chainBase_of_slot n m s']; exact hw_eq
        have ⟨hs_eq, hr_eq⟩ := chainBase_inj (by omega) (by omega) hw_eq'
        subst hs_eq
        have hr'_eq : r' = r + 1 := by omega
        subst hr'_eq
        exact hψ_in
    have hchain_iff_ΓT : ∀ {s r : ℕ}, s < 2 * n → 2 ≤ (bsOf s).length → r < (bsOf s).length →
        (chainPiece (bsOf s) (baseOf s) r ∈ ΓT ↔ chainPiece (bsOf s) (baseOf s) 0 ∈ ΓT) := by
      intro s r hs hlen hr
      constructor
      · intro hr_in
        by_contra hnot0
        have h0F : chainPiece (bsOf s) (baseOf s) 0 ∈ ΓF := by
          have hmem_all : chainPiece (bsOf s) (baseOf s) 0 ∈ (allPieces : MLLSequent) := by
            rw [Multiset.mem_coe, List.mem_flatMap]
            exact ⟨s, List.mem_range.mpr hs,
              by rw [chainPieces_def, List.mem_map]; exact ⟨0, List.mem_range.mpr (by omega), rfl⟩⟩
          rw [← hadd, Multiset.mem_add] at hmem_all
          exact hmem_all.resolve_left hnot0
        have hrF : chainPiece (bsOf s) (baseOf s) r ∈ ΓF :=
          hchain_prop_gen hF hΓF_le (fun w hw ↦ bucketF_atomOcc_ge hn_pos hw) hs hlen h0F r hr
        have hcnt := hcount_ge2 hs hlen hr
        have hboth : 2 ≤ Multiset.count (chainPiece (bsOf s) (baseOf s) r) (ΓT + ΓF) := by
          rw [Multiset.count_add]
          have h1 := Multiset.count_pos.mpr hr_in
          have h2 := Multiset.count_pos.mpr hrF
          omega
        rw [hadd, Multiset.coe_count, hcnt] at hboth
        omega
      · intro h0
        exact hchain_prop_gen hT hΓT_le
          (fun w hw ↦ ⟨by rw [bucketT_atomOcc hn_pos (.pos w)],
            by rw [bucketT_atomOcc hn_pos (.neg w)]; simp [show ¬ w < n + m by omega]⟩)
          hs hlen h0 r hr
    have hvar_split : ∀ (v : Fin n),
        2 ≤ (bsOf (2 * v.1)).length → 2 ≤ (bsOf (2 * v.1 + 1)).length →
          (chainPiece (bsOf (2 * v.1)) (baseOf (2 * v.1)) 0 ∈ ΓT ↔
            chainPiece (bsOf (2 * v.1 + 1)) (baseOf (2 * v.1 + 1)) 0 ∉ ΓT) := by
      intro v hT2 hF2
      have hhd_occ : MLLSequent.atomOcc (.pos v.1) ΓT = 1 := by
        have hd := MLLProves.atomOcc_dual_eq hT (.pos v.1)
        change MLLSequent.atomOcc (.pos v.1) (bucketT n m ::ₘ ΓT) =
          MLLSequent.atomOcc (.neg v.1) (bucketT n m ::ₘ ΓT) at hd
        rw [MLLSequent.atomOcc_cons, MLLSequent.atomOcc_cons,
          bucketT_atomOcc hn_pos (.pos v.1), bucketT_atomOcc hn_pos (.neg v.1)] at hd
        have hvlt : v.1 < n + m := by omega
        have hnegΓ : MLLSequent.atomOcc (.neg v.1) ΓT = 0 :=
          atomOcc_eq_zero_of_forall fun φ hφ ↦
            (hgood_all φ (Multiset.mem_of_le hΓT_le hφ)).1 v.1 hvlt
        simp only [hvlt, ↓reduceIte, zero_add, hnegΓ, add_zero] at hd
        exact hd
      set pT := chainPiece (bsOf (2 * v.1)) (baseOf (2 * v.1)) 0
      set pF := chainPiece (bsOf (2 * v.1 + 1)) (baseOf (2 * v.1 + 1)) 0
      have hp_ne : pT ≠ pF := fun hc ↦ by
        have h0T : 0 < (bsOf (2 * v.1)).length := by omega
        have h0F : 0 < (bsOf (2 * v.1 + 1)).length := by omega
        have := (chainPiece_ge2_inj hT2 h0T h0F hc).1
        omega
      have hpT_occ : pT.atomOcc (.pos v.1) = 1 := by
        rw [chainPiece_atomOcc_pos_base (N := N) (by simp [baseOf, chainBase_def, N]) (by omega)]
        simp [bsOf, itemBaseAtoms_def, show (2 * v.1) / 2 = v.1 by omega]
      have hpF_occ : pF.atomOcc (.pos v.1) = 1 := by
        rw [chainPiece_atomOcc_pos_base (N := N) (by simp [baseOf, chainBase_def, N]) (by omega)]
        simp [bsOf, itemBaseAtoms_def, show (2 * v.1 + 1) / 2 = v.1 by omega]
      have honly : ∀ φ ∈ ΓT, 0 < φ.atomOcc (.pos v.1) → φ = pT ∨ φ = pF := by
        intro φ hφ hpos
        obtain ⟨s, hs, r, hr, rfl⟩ := hall_mem φ (hΓT_sub φ hφ)
        rw [chainPiece_atomOcc_pos_base (N :=
          N) (by simp [baseOf, chainBase_def, N]) (by omega)] at hpos
        have hget : (bsOf s).getD r 0 = v.1 := by
          by_contra hne; simp only [hne, ↓reduceIte] at hpos; omega
        rw [List.getD_eq_getElem (hn := hr)] at hget
        cases r with
        | zero =>
          simp only [bsOf, itemBaseAtoms_def, List.getElem_cons_zero] at hget
          have : s = 2 * v.1 ∨ s = 2 * v.1 + 1 := by omega
          rcases this with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        | succ r' =>
          simp only [bsOf, itemBaseAtoms_def, List.getElem_cons_succ] at hget
          have hmem : v.1 ∈ (List.range m).flatMap
              (litClauseAtoms Ψ (s / 2) (decide (s % 2 = 0))) := by
            rw [← hget]; exact List.getElem_mem _
          rw [List.mem_flatMap] at hmem
          obtain ⟨c, _, hbc⟩ := hmem
          rw [litClauseAtoms_def] at hbc
          simp only [List.mem_append] at hbc
          rcases hbc with (ha | hb) | hc
          · split_ifs at ha <;> simp_all; omega
          · split_ifs at hb <;> simp_all; omega
          · split_ifs at hc <;> simp_all; omega
      have hcntT : Multiset.count pT ΓT ≤ 1 := by
        calc Multiset.count pT ΓT
            ≤ Multiset.count pT (allPieces : MLLSequent) := Multiset.count_le_of_le pT hΓT_le
          _ = 1 := by rw [Multiset.coe_count]; exact hcount_ge2 (by omega) hT2 (by omega)
      have hcntF : Multiset.count pF ΓT ≤ 1 := by
        calc Multiset.count pF ΓT
            ≤ Multiset.count pF (allPieces : MLLSequent) := Multiset.count_le_of_le pF hΓT_le
          _ = 1 := by rw [Multiset.coe_count]; exact hcount_ge2 (by omega) hF2 (by omega)
      have hsum_occ :
          MLLSequent.atomOcc (.pos v.1) ΓT = Multiset.count pT ΓT + Multiset.count pF ΓT := by
        have haux : ∀ (Δ : MLLSequent),
            (∀ φ ∈ Δ, 0 < φ.atomOcc (.pos v.1) → φ = pT ∨ φ = pF) →
            MLLSequent.atomOcc (.pos v.1) Δ = Multiset.count pT Δ + Multiset.count pF Δ := by
          intro Δ hΔ
          induction Δ using Multiset.induction with
          | empty => simp
          | @cons φ u ih =>
            rw [MLLSequent.atomOcc_cons, Multiset.count_cons, Multiset.count_cons,
              ih fun ψ hψ ↦ hΔ ψ (Multiset.mem_cons_of_mem hψ)]
            by_cases hφ0 : φ.atomOcc (.pos v.1) = 0
            · have hneT : φ ≠ pT := fun h ↦ by rw [h, hpT_occ] at hφ0; omega
              have hneF : φ ≠ pF := fun h ↦ by rw [h, hpF_occ] at hφ0; omega
              simp [hφ0, hneT.symm, hneF.symm]
            · rcases hΔ φ (Multiset.mem_cons_self _ _) (by omega) with rfl | rfl
              · simp [hpT_occ, hp_ne.symm]; omega
              · simp [hpF_occ, hp_ne]; omega
        exact haux ΓT honly
      rw [hsum_occ] at hhd_occ
      have hmemT : pT ∈ ΓT ↔ Multiset.count pT ΓT = 1 :=
        ⟨fun h ↦ by have := Multiset.count_pos.mpr h; omega,
         fun h ↦ Multiset.count_pos.mp (by omega)⟩
      have hmemF : pF ∈ ΓT ↔ Multiset.count pF ΓT = 1 :=
        ⟨fun h ↦ by have := Multiset.count_pos.mpr h; omega,
         fun h ↦ Multiset.count_pos.mp (by omega)⟩
      rw [hmemT, hmemF]; omega
    rw [countOneInThreeSAT_def, Finset.card_pos]
    suffices ∃ τ : Fin n → Bool, ∀ c ∈ Ψ.clauses, c.Satisfies τ by
      obtain ⟨τ, hτ⟩ := this
      exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
    classical
    let τ : Fin n → Bool := fun v ↦
      if 2 ≤ (bsOf (2 * v.1)).length then
        decide (chainPiece (bsOf (2 * v.1)) (baseOf (2 * v.1)) 0 ∈ ΓT)
      else if 2 ≤ (bsOf (2 * v.1 + 1)).length then
        !(decide (chainPiece (bsOf (2 * v.1 + 1)) (baseOf (2 * v.1 + 1)) 0 ∈ ΓT))
      else true
    have hτ_iff : ∀ (v : Fin n) (pol : Bool),
        let s := 2 * v.1 + cond pol 0 1
        2 ≤ (bsOf s).length →
        (chainPiece (bsOf s) (baseOf s) 0 ∈ ΓT ↔ τ v = pol) := by
      intro v pol
      cases pol
      · dsimp only [cond]
        intro hF2
        by_cases hT2 : 2 ≤ (bsOf (2 * v.1)).length
        · simp only [τ, hT2, ↓reduceIte, decide_eq_false_iff_not]
          have hsp := hvar_split v hT2 hF2
          tauto
        · simp [τ, hT2, hF2]
      · simp only [cond, add_zero]
        intro hT2
        simp only [τ, hT2, ↓reduceIte, decide_eq_true_eq]
    refine ⟨τ, fun c hc_mem ↦ ?_⟩
    obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc_mem
    have hcl_occ : MLLSequent.atomOcc (.pos (n + ci)) ΓT = 1 := by
      have hd := MLLProves.atomOcc_dual_eq hT (.pos (n + ci))
      change MLLSequent.atomOcc (.pos (n + ci)) (bucketT n m ::ₘ ΓT) =
        MLLSequent.atomOcc (.neg (n + ci)) (bucketT n m ::ₘ ΓT) at hd
      rw [MLLSequent.atomOcc_cons, MLLSequent.atomOcc_cons,
        bucketT_atomOcc hn_pos (.pos (n + ci)), bucketT_atomOcc hn_pos (.neg (n + ci))] at hd
      have hclt : n + ci < n + m := by omega
      have hnegΓ : MLLSequent.atomOcc (.neg (n + ci)) ΓT = 0 :=
        atomOcc_eq_zero_of_forall fun φ hφ ↦ (hgood_all φ (Multiset.mem_of_le hΓT_le hφ)).1 _ hclt
      simp only [hclt, ↓reduceIte, zero_add, hnegΓ, add_zero] at hd
      exact hd
    let slotOf (v : Fin n) : ℕ := 2 * v.1 + cond (τ v) 0 1
    let Lcl : List MLLFormula :=
      (List.finRange n).flatMap fun v ↦
        ((List.range (bsOf (slotOf v)).length).filter fun r ↦
          decide ((bsOf (slotOf v)).getD r 0 = n + ci)).map
          (chainPiece (bsOf (slotOf v)) (baseOf (slotOf v)))
    let Scl : MLLSequent := ΓT.filter fun φ ↦ 0 < φ.atomOcc (.pos (n + ci))
    have hScl_card : MLLSequent.atomOcc (.pos (n + ci)) ΓT = Multiset.card Scl := by
      have haux : ∀ (Δ : MLLSequent),
          (∀ φ ∈ Δ, φ.atomOcc (.pos (n + ci)) ≤ 1) →
          MLLSequent.atomOcc (.pos (n + ci)) Δ =
            Multiset.card (Δ.filter fun φ ↦ 0 < φ.atomOcc (.pos (n + ci))) := by
        intro Δ hΔ
        induction Δ using Multiset.induction with
        | empty => simp
        | @cons φ u ih =>
          rw [MLLSequent.atomOcc_cons, Multiset.filter_cons,
            ih fun ψ hψ ↦ hΔ ψ (Multiset.mem_cons_of_mem hψ)]
          have hle := hΔ φ (Multiset.mem_cons_self _ _)
          by_cases h0 : 0 < φ.atomOcc (.pos (n + ci))
          · simp [h0]; omega
          · simp [h0]; omega
      refine haux ΓT fun φ hφ ↦ ?_
      obtain ⟨s, hs, r, hr, rfl⟩ := hall_mem φ (hΓT_sub φ hφ)
      rw [chainPiece_atomOcc_pos_base (N := N) (by simp [baseOf, chainBase_def, N]) (by omega)]
      split_ifs <;> omega
    have hScl_nodup : Scl.Nodup := by
      rw [Multiset.nodup_iff_count_le_one]
      intro φ
      by_cases hmem : φ ∈ Scl
      · have hφT : φ ∈ ΓT := (Multiset.mem_filter.mp hmem).1
        have hpos : 0 < φ.atomOcc (.pos (n + ci)) := (Multiset.mem_filter.mp hmem).2
        obtain ⟨s, hs, r, hr, rfl⟩ := hall_mem φ (hΓT_sub φ hφT)
        rw [chainPiece_atomOcc_pos_base (N :=
          N) (by simp [baseOf, chainBase_def, N]) (by omega)] at hpos
        have hget : (bsOf s).getD r 0 = n + ci := by
          by_contra hne; simp only [hne, ↓reduceIte] at hpos; omega
        have hr1 : 1 ≤ r := by
          rcases eq_or_ne r 0 with rfl | hne
          · simp [bsOf, itemBaseAtoms_def] at hget; omega
          · omega
        calc Multiset.count (chainPiece (bsOf s) (baseOf s) r) Scl
            ≤ Multiset.count (chainPiece (bsOf s) (baseOf s) r) ΓT :=
              Multiset.count_le_of_le _ (Multiset.filter_le _ _)
          _ ≤ Multiset.count (chainPiece (bsOf s) (baseOf s) r) (allPieces : MLLSequent) :=
              Multiset.count_le_of_le _ hΓT_le
          _ = 1 := by rw [Multiset.coe_count]; exact hcount_ge2 hs (by omega) hr
      · rw [Multiset.count_eq_zero.mpr hmem]; omega
    have hslot_lt : ∀ v : Fin n, slotOf v < 2 * n := fun v ↦ by
      have hv := v.2; dsimp only [slotOf]; cases τ v <;> simp only [cond] <;> omega
    have hslot_div : ∀ v : Fin n, slotOf v / 2 = v.1 := fun v ↦ by
      dsimp only [slotOf]; cases τ v <;> simp only [cond] <;> omega
    have hLcl_nodup : Lcl.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun v _ ↦ ?_, ?_⟩
      · refine (List.nodup_map_iff_inj_on (List.Nodup.filter _ List.nodup_range)).mpr ?_
        intro r₁ hr₁ r₂ hr₂ heq
        have hr₁' := List.mem_filter.mp hr₁
        have hr₂' := List.mem_filter.mp hr₂
        have hr₁_lt : r₁ < (bsOf (slotOf v)).length := List.mem_range.mp hr₁'.1
        have hr₂_lt : r₂ < (bsOf (slotOf v)).length := List.mem_range.mp hr₂'.1
        have hget₁ : (bsOf (slotOf v)).getD r₁ 0 = n + ci := of_decide_eq_true hr₁'.2
        have hr1 : 1 ≤ r₁ := by
          rcases eq_or_ne r₁ 0 with rfl | hne
          · simp [bsOf, itemBaseAtoms_def, hslot_div v] at hget₁
            have hv := v.2; omega
          · omega
        have hlen2 : 2 ≤ (itemBaseAtoms Ψ (slotOf v / 2) (decide (slotOf v % 2 = 0))).length := by
          change 2 ≤ (bsOf (slotOf v)).length; omega
        exact (chainPiece_ge2_inj hlen2 hr₁_lt hr₂_lt heq).2
      · refine (List.nodup_finRange n).imp_of_mem fun {v₁ v₂} _ _ hne φ hφ₁ hφ₂ ↦ ?_
        rw [List.mem_map] at hφ₁ hφ₂
        obtain ⟨r₁, hr₁, rfl⟩ := hφ₁
        obtain ⟨r₂, hr₂, heq⟩ := hφ₂
        have hr₁' := List.mem_filter.mp hr₁
        have hr₂' := List.mem_filter.mp hr₂
        have hr₁_lt : r₁ < (bsOf (slotOf v₁)).length := List.mem_range.mp hr₁'.1
        have hr₂_lt : r₂ < (bsOf (slotOf v₂)).length := List.mem_range.mp hr₂'.1
        have hget₁ : (bsOf (slotOf v₁)).getD r₁ 0 = n + ci := of_decide_eq_true hr₁'.2
        have hr1 : 1 ≤ r₁ := by
          rcases eq_or_ne r₁ 0 with rfl | hne0
          · simp [bsOf, itemBaseAtoms_def, hslot_div v₁] at hget₁
            have hv := v₁.2; omega
          · omega
        have hlen2 : 2 ≤ (itemBaseAtoms Ψ (slotOf v₁ / 2) (decide (slotOf v₁ % 2 = 0))).length := by
          change 2 ≤ (bsOf (slotOf v₁)).length; omega
        have hseq := (chainPiece_ge2_inj hlen2 hr₁_lt hr₂_lt heq.symm).1
        have hv_eq : v₁.1 = v₂.1 := by
          rw [← hslot_div v₁, ← hslot_div v₂, hseq]
        exact hne (Fin.ext hv_eq)
    have hScl_eq : Scl = (Lcl : MLLSequent) := by
      refine (Multiset.Nodup.ext hScl_nodup (Multiset.coe_nodup.mpr hLcl_nodup)).mpr fun φ ↦ ?_
      constructor
      · intro hφ
        have hφT : φ ∈ ΓT := (Multiset.mem_filter.mp hφ).1
        have hpos : 0 < φ.atomOcc (.pos (n + ci)) := (Multiset.mem_filter.mp hφ).2
        obtain ⟨s, hs, r, hr, rfl⟩ := hall_mem φ (hΓT_sub φ hφT)
        rw [chainPiece_atomOcc_pos_base (N :=
          N) (by simp [baseOf, chainBase_def, N]) (by omega)] at hpos
        have hget : (bsOf s).getD r 0 = n + ci := by
          by_contra hne; simp only [hne, ↓reduceIte] at hpos; omega
        have hr1 : 1 ≤ r := by
          rcases eq_or_ne r 0 with rfl | hne
          · simp [bsOf, itemBaseAtoms_def] at hget; omega
          · omega
        have hlen2 : 2 ≤ (bsOf s).length := by omega
        have h0in : chainPiece (bsOf s) (baseOf s) 0 ∈ ΓT := (hchain_iff_ΓT hs hlen2 hr).mp hφT
        let v : Fin n := ⟨s / 2, by omega⟩
        let pol : Bool := decide (s % 2 = 0)
        have hs_eq : 2 * v.1 + cond pol 0 1 = s := by
          by_cases he : s % 2 = 0 <;> simp [v, pol, he] <;> omega
        have hτv : τ v = pol :=
          (hτ_iff v pol (by rw [hs_eq]; exact hlen2)).mp (by rw [hs_eq]; exact h0in)
        have hslot : slotOf v = s := by simp only [slotOf, hτv, hs_eq]
        rw [Multiset.mem_coe, List.mem_flatMap]
        refine ⟨v, List.mem_finRange v, ?_⟩
        rw [List.mem_map]
        refine ⟨r, List.mem_filter.mpr ⟨List.mem_range.mpr (by rw [hslot]; exact hr), ?_⟩, ?_⟩
        · rw [hslot]; exact decide_eq_true hget
        · rw [hslot]
      · intro hφ
        rw [Multiset.mem_coe, List.mem_flatMap] at hφ
        obtain ⟨v, _, hφv⟩ := hφ
        rw [List.mem_map] at hφv
        obtain ⟨r, hr, rfl⟩ := hφv
        have hr' := List.mem_filter.mp hr
        have hrlt : r < (bsOf (slotOf v)).length := List.mem_range.mp hr'.1
        have hget : (bsOf (slotOf v)).getD r 0 = n + ci := of_decide_eq_true hr'.2
        have hr1 : 1 ≤ r := by
          rcases eq_or_ne r 0 with rfl | hne
          · simp [bsOf, itemBaseAtoms_def, hslot_div v] at hget
            have hv := v.2; omega
          · omega
        have hlen2 : 2 ≤ (bsOf (slotOf v)).length := by omega
        have hs : slotOf v < 2 * n := hslot_lt v
        have h0in : chainPiece (bsOf (slotOf v)) (baseOf (slotOf v)) 0 ∈ ΓT :=
          (hτ_iff v (τ v) hlen2).mpr rfl
        have hrin : chainPiece (bsOf (slotOf v)) (baseOf (slotOf v)) r ∈ ΓT :=
          (hchain_iff_ΓT hs hlen2 hrlt).mpr h0in
        rw [Multiset.mem_filter]
        refine ⟨hrin, ?_⟩
        rw [chainPiece_atomOcc_pos_base (N := N) (by simp [baseOf, chainBase_def, N]) (by omega)]
        simp only [hget, ↓reduceIte]
        omega
    have hLcl_len : Lcl.length =
        (if τ (Ψ.clauses[ci]'hci).1.1 = (Ψ.clauses[ci]'hci).1.2 then 1 else 0) +
        (if τ (Ψ.clauses[ci]'hci).2.1.1 = (Ψ.clauses[ci]'hci).2.1.2 then 1 else 0) +
        (if τ (Ψ.clauses[ci]'hci).2.2.1 = (Ψ.clauses[ci]'hci).2.2.2 then 1 else 0) := by
      have hlen1 : Lcl.length = ∑ v : Fin n, (bsOf (slotOf v)).count (Ψ.numVars + ci) := by
        rw [List.length_flatMap, list_sum_map_finRange]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [List.length_map, list_filter_range_getD_eq_count]
      rw [hlen1]
      have hbs_slot : ∀ v : Fin n, bsOf (slotOf v) = itemBaseAtoms Ψ v.1 (τ v) := fun v ↦ by
        cases htv : τ v <;> simp [bsOf, slotOf, htv, show (2 * v.1 + 1) / 2 = v.1 by omega,
          show (2 * v.1 + 1) % 2 = 1 by omega]
      simp only [hbs_slot, count_itemBaseAtoms Ψ (Fin.isLt _) _ (Ψ.numVars + ci)]
      have hci1 : Ψ.numVars ≤ Ψ.numVars + ci := Nat.le_add_right _ _
      have hci2 : Ψ.numVars + ci < Ψ.numVars + Ψ.clauses.length := by omega
      have hsub : Ψ.numVars + ci - Ψ.numVars = ci := Nat.add_sub_cancel_left _ _
      have hvar0 : ∀ v : Fin n, (if Ψ.numVars + ci = v.1 then 1 else 0) = 0 := fun v ↦ by
        have hv := v.2; simp [show Ψ.numVars + ci ≠ v.1 by omega]
      simp only [hci1, hci2, and_self, ↓reduceDIte, hsub, hvar0, zero_add,
        count_litClauseAtoms Ψ _ _ hci, ↓reduceIte, Finset.sum_add_distrib]
      have hpoint : ∀ (l : OneInThreeLiteral n),
          (∑ v : Fin n, if l.1.val = v.val ∧ l.2 = τ v then 1 else 0) =
            if τ l.1 = l.2 then 1 else 0 := by
        intro l
        rw [Finset.sum_eq_single l.1]
        · simp [eq_comm]
        · intro v _ hne
          have hval : l.1.val ≠ v.val := fun h ↦ hne (Fin.ext h.symm)
          simp [hval]
        · intro hnot; exact absurd (Finset.mem_univ l.1) hnot
      rw [hpoint, hpoint, hpoint]
    rw [hScl_card, hScl_eq, Multiset.coe_card, hLcl_len] at hcl_occ
    rw [OneInThreeClause.satisfies_iff]
    by_cases h1 : τ (Ψ.clauses[ci]'hci).1.1 = (Ψ.clauses[ci]'hci).1.2 <;>
    by_cases h2 : τ (Ψ.clauses[ci]'hci).2.1.1 = (Ψ.clauses[ci]'hci).2.1.2 <;>
    by_cases h3 : τ (Ψ.clauses[ci]'hci).2.2.1 = (Ψ.clauses[ci]'hci).2.2.2
    · simp only [h1, h2, h3, ↓reduceIte] at hcl_occ; omega
    · simp only [h1, h2, h3, ↓reduceIte] at hcl_occ; omega
    · simp only [h1, h2, h3, ↓reduceIte] at hcl_occ; omega
    · exact Or.inl ⟨h1, h2, h3⟩
    · simp only [h1, h2, h3, ↓reduceIte] at hcl_occ; omega
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · simp only [h1, h2, h3, ↓reduceIte] at hcl_occ; omega

/-- Exact correctness of the `OneInThreeSAT` to `MLL-` reduction. -/
public theorem mllProves_oneInThreeToMLL_iff (Ψ : OneInThreeSATInstance) :
    MLLProves {oneInThreeToMLL Ψ} ↔ 0 < countOneInThreeSAT Ψ :=
  ⟨mllProves_oneInThree_sound, mllProves_oneInThree_complete⟩

end

end Papers.arxiv_2012_01102
