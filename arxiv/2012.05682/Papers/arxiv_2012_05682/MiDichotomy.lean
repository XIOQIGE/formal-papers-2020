module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Johannes Greiner, Jakub
   Rydval, "Tractable Combinations of Temporal CSPs", arXiv:2012.05682,
   https://arxiv.org/abs/2012.05682, DOI: https://doi.org/10.46298/lmcs-18(2:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2012_05682.MixOperation
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Temporal Structures Preserved by $\mathrm{mi}$ (`arXiv:2012.05682`, §5.1)

This module formalizes Section 5.1 of Bodirsky, Greiner, and Rydval (*Tractable Combinations of
Temporal CSPs*, `arXiv:2012.05682`, `LMCS` 18(2:11), 2022):

* **Proposition 5.2 (`thm:mi+leq`)**: FO expansions of $(\mathbb{Q}; \le)$ preserved by `opMi` but
  not `opLl` primitively positively define `relRmi` and `relJ`.
* **Lemma 5.3 (`thm:mixClosureFromLeq`)**: binary polymorphism `f` with `f(0, 0) = 2 > f(0, b) = 1
  > f(a, 0) = 0` for all `a, b > 0`.
* **Proposition 5.4 (`thm:produce-mix`)**:
  - `0`-megatheorem counterexample (`counterexample_prop5_4_ratLtX`) showing that the literal
    statement with `opPp` fails for $(\mathbb{Q}; <, X)$;
  - sharp repair (`isStructurePolymorphism_opMix_of_opMi_not_ppDef_le`) under `opMi` +
    `IsFOExpansionOfRatLt`.
* **Proposition 5.5 (`thm:mix`)** (including Claims 1 & 2 and Tables 3–5) and **Proposition 5.6
  (`thm:mi`)**.
-/

public section

namespace Papers.arxiv_2012_05682

open FirstOrder FirstOrder.Language Cslib.Logic PaperLib.ModelTheory PaperLib.UniversalAlgebra
open PaperLib.Temporal PaperLib.CSP

universe u v

section SharedPPHelpers

theorem isPPDefinable_of_isPPDefinable_in_ppDef {L₁ L₂ : Language.{u, v}} {M : Type}
    [Language.Structure L₁ M] [Language.Structure L₂ M]
    (hrel : ∀ {k : ℕ} (r : L₁.Relations k),
      IsPPDefinable L₂ M {x : Fin k → M | Structure.RelMap r x})
    {V : Type} {R : Set (V → M)} (hR : IsPPDefinable L₁ M R) :
    IsPPDefinable L₂ M R := by
  obtain ⟨φ, rfl⟩ := hR
  suffices hlist : ∀ l : List (PPAtom L₁ (V ⊕ Fin φ.numQuant)),
      IsPPDefinable L₂ M {w : (V ⊕ Fin φ.numQuant) → M | ∀ a ∈ l, a.Realize M w} by
    exact (hlist φ.atoms).exists_fin
  intro l
  induction l with
  | nil =>
    have heq : {w : (V ⊕ Fin φ.numQuant) → M |
        ∀ a ∈ ([] : List (PPAtom L₁ (V ⊕ Fin φ.numQuant))), a.Realize M w} = Set.univ := by
      ext w; simp
    rw [heq]; exact IsPPDefinable.univ
  | cons a as ih =>
    have heq : {w : (V ⊕ Fin φ.numQuant) → M | ∀ b ∈ a :: as, b.Realize M w} =
        {w | a.Realize M w} ∩ {w | ∀ b ∈ as, b.Realize M w} := by
      ext w; simp
    rw [heq]
    refine IsPPDefinable.inter ?_ ih
    cases a with
    | falsum => exact IsPPDefinable.empty
    | varEq x y => exact IsPPDefinable.varEq x y
    | rel r xs => exact (hrel r).preimage_comp xs

theorem isPPDefinable_fin_inter {L : Language.{u, v}} {M : Type} [L.Structure M]
    {V : Type} {α : Type} (l : List α) (P : α → Set (V → M))
    (hP : ∀ x ∈ l, IsPPDefinable L M (P x)) :
    IsPPDefinable L M {w : V → M | ∀ x ∈ l, w ∈ P x} := by
  induction l with
  | nil =>
    have : {w : V → M | ∀ x ∈ ([] : List α), w ∈ P x} = Set.univ := by ext w; simp
    rw [this]; exact IsPPDefinable.univ
  | cons a as ih =>
    have : {w : V → M | ∀ x ∈ a :: as, w ∈ P x} = P a ∩ {w | ∀ x ∈ as, w ∈ P x} := by
      ext w; simp
    rw [this]
    exact (hP a List.mem_cons_self).inter (ih fun x hx => hP x (List.mem_cons_of_mem a hx))

theorem isPPDefinable_relJ_of_relRmi {L : Language.{u, v}} [L.Structure ℚ]
    (h : IsPPDefinable L ℚ relRmi) : IsPPDefinable L ℚ relJ := by
  have heq : relJ = relRmi ∩ {x : Fin 3 → ℚ | x ∘ ![1, 0, 2] ∈ relRmi} := by
    ext x
    rw [relJ_iff_relRmi]
    have hcomp : x ∘ ![1, 0, 2] = ![x 1, x 0, x 2] := by ext i; fin_cases i <;> rfl
    simp [hcomp]
  rw [heq]
  exact h.inter (h.preimage_comp ![1, 0, 2])

end SharedPPHelpers

private lemma shift_mem_of_temporal {n : ℕ} {R : Set (Fin n → ℚ)} (hR : IsTemporalRelation R)
    {t : Fin n → ℚ} (ht : t ∈ R) (c : ℚ) : (fun i => t i - c) ∈ R := by
  let α : ℚ ≃o ℚ :=
    { toFun := fun q => q - c
      invFun := fun q => q + c
      left_inv := fun q => by ring
      right_inv := fun q => by ring
      map_rel_iff' := by
        intro a b; change a - c ≤ b - c ↔ a ≤ b; constructor <;> intro h <;> linarith }
  exact hR.map_orderIso α ht

private lemma binary_apply_mem {n : ℕ} {f : (Fin 2 → ℚ) → ℚ} {R : Set (Fin n → ℚ)}
    (hR : IsPolymorphism f R) {a b : Fin n → ℚ} (ha : a ∈ R) (hb : b ∈ R) :
    (fun i => f ![a i, b i]) ∈ R := by
  have h := hR ![a, b] (fun j => by
    fin_cases j
    · exact ha
    · exact hb)
  convert h using 1
  ext i; congr 1; ext j; fin_cases j <;> rfl

private lemma opMix_apply_mem {n : ℕ} {R : Set (Fin n → ℚ)} (hR : IsPolymorphism opMix R)
    {a b : Fin n → ℚ} (ha : a ∈ R) (hb : b ∈ R) : (fun i => opMix ![a i, b i]) ∈ R :=
  binary_apply_mem hR ha hb

private lemma exists_rat_orderIso_three_012 {a b c : ℚ} (hab : a < b) (hbc : b < c) :
    ∃ α : ℚ ≃o ℚ, α a = 0 ∧ α b = 1 ∧ α c = 2 := by
  obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating ![a, b, c] ![0, 1, 2]
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      · exact hab
      · exact lt_trans hab hbc
      · exact hbc)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      all_goals norm_num)
  exact ⟨α, hα 0, hα 1, hα 2⟩

section Section5Mi

/-- **Proposition 5.2 (`thm:mi+leq`, `LMCS-Revision.tex:1242–1291`).**
Let `(L, ℚ)` be a temporal structure in which `≤` is primitively positively definable, preserved by
`opMi` but not by `opLl`. Then both `relRmi` and `relJ` are primitively positively definable in `L`.
-/
theorem prop_mi_plus_le_ppDefines_J (L : Language.{u, v}) [L.IsRelational] [L.Structure ℚ]
    [htemp : IsTemporalStructure L]
    (hle : IsPPDefinable L ℚ relLe)
    (hmi : IsStructurePolymorphism L opMi)
    (hnll : ¬IsStructurePolymorphism L opLl) :
    IsPPDefinable L ℚ relRmi ∧ IsPPDefinable L ℚ relJ := by
  classical
  have hex : ∃ (k : ℕ) (r : L.Relations k),
      ¬IsPolymorphism opLl {x : Fin k → ℚ | Structure.RelMap r x} := by
    by_contra hall
    push Not at hall
    exact hnll ((isStructurePolymorphism_iff_forall_rel (L := L)).mpr fun {k} r => hall k r)
  obtain ⟨k, r, hr_nll⟩ := hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    apply hr_nll
    intro ts hts
    have heq : (fun i : Fin 0 => opLl (fun j => ts j i)) = ts 0 := funext fun i => Fin.elim0 i
    rw [heq]; exact hts 0
  let _ : NeZero k := ⟨hk_pos.ne'⟩
  let R : Set (Fin k → ℚ) := {x | Structure.RelMap r x}
  have hR_temp : IsTemporalRelation R := htemp.definable_rel r
  have hR_mi : IsPolymorphism opMi R :=
    (isStructurePolymorphism_iff_forall_rel (L := L)).mp hmi r
  obtain ⟨cs, hcs_eq, hcs_tight⟩ := exists_tightened_miClauses hR_temp hR_mi
  have hex_c : ∃ c ∈ cs, ∃ y : Fin k, c.geVar = some y ∧ ∃ w₁ ∈ c.gtVars,
      ∃ t₁ ∈ R, t₁ c.head = t₁ y ∧ t₁ c.head < t₁ w₁ ∧
        (∀ w ∈ c.gtVars, t₁ c.head ≤ t₁ w) ∧ (∀ z ∈ c.neVars, t₁ c.head = t₁ z) := by
    by_contra hno
    push Not at hno
    let toLl (c : MiClause k) : LlClause k :=
      match c.geVar with
      | none => ⟨some (c.head, c.gtVars), false, c.neVars.map (c.head, ·)⟩
      | some y => ⟨some (c.head, y :: c.gtVars), true, c.neVars.map (c.head, ·)⟩
    have hR_eq_ll : R = {a | ∀ c ∈ cs, (toLl c).Eval a} := by
      ext a
      rw [hcs_eq]; simp only [Set.mem_ofPred_eq]
      constructor
      · intro ha c hc
        have hac := ha c hc
        cases hge : c.geVar with
        | none =>
          simp only [toLl, hge, LlClause.eval_iff, Bool.false_eq_true, false_and, or_false,
            List.mem_map]
          rcases hac with ⟨_, hno', _⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
          · rw [hge] at hno'; exact nomatch hno'
          · exact Or.inr ⟨(c.head, z), ⟨z, hz, rfl⟩, hne⟩
          · exact Or.inl ⟨w, hw, hlt⟩
        | some y =>
          simp only [toLl, hge, LlClause.eval_iff, List.mem_cons, List.mem_map, true_and]
          rcases hac with ⟨y', hy', hle_y⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt⟩
          · rcases Option.some.inj (hge.symm.trans (Option.mem_def.mp hy')) with rfl
            rcases lt_or_eq_of_le hle_y with hlt_y | heq_y
            · exact Or.inl (Or.inl ⟨y, Or.inl rfl, hlt_y⟩)
            · by_cases hne_z : ∃ z ∈ c.neVars, a c.head ≠ a z
              · obtain ⟨z, hz, hne⟩ := hne_z
                exact Or.inr ⟨(c.head, z), ⟨z, hz, rfl⟩, hne⟩
              · by_cases hlt_w : ∃ w ∈ c.gtVars, a w < a c.head
                · obtain ⟨w, hw, hlt⟩ := hlt_w
                  exact Or.inl (Or.inl ⟨w, Or.inr hw, hlt⟩)
                · push Not at hne_z hlt_w
                  refine Or.inl (Or.inr fun v hv => ?_)
                  rcases hv with rfl | hv_gt
                  · exact heq_y.symm
                  · have haR : a ∈ R := by rw [hcs_eq]; exact ha
                    have hle_a : a c.head ≤ a v := hlt_w v hv_gt
                    rcases lt_or_eq_of_le hle_a with hlt_v | heq_v
                    · obtain ⟨z, hz, hne⟩ := hno c hc y hge v hv_gt a haR heq_y.symm hlt_v hlt_w
                      exact False.elim (hne (hne_z z hz))
                    · exact heq_v
          · exact Or.inr ⟨(c.head, z), ⟨z, hz, rfl⟩, hne⟩
          · exact Or.inl (Or.inl ⟨w, Or.inr hw, hlt⟩)
      · intro ha c hc
        have hal := ha c hc
        cases hge : c.geVar with
        | none =>
          simp only [toLl, hge, LlClause.eval_iff, Bool.false_eq_true, false_and, or_false,
            List.mem_map] at hal
          rcases hal with ⟨w, hw, hlt⟩ | ⟨p, ⟨z, hz, rfl⟩, hne⟩
          · exact Or.inr (Or.inr ⟨w, hw, hlt⟩)
          · exact Or.inr (Or.inl ⟨z, hz, hne⟩)
        | some y =>
          simp only [toLl, hge, LlClause.eval_iff, List.mem_cons, List.mem_map, true_and] at hal
          rcases hal with (⟨w, hw_eq | hw, hlt⟩ | hall) | ⟨p, ⟨z, hz, rfl⟩, hne⟩
          · exact Or.inl ⟨y, hge, hw_eq ▸ hlt.le⟩
          · exact Or.inr (Or.inr ⟨w, hw, hlt⟩)
          · exact Or.inl ⟨y, hge, (hall y (Or.inl rfl)).symm.le⟩
          · exact Or.inr (Or.inl ⟨z, hz, hne⟩)
    apply hr_nll
    change IsPolymorphism opLl R
    rw [hR_eq_ll]
    intro ts hts c hc
    exact (toLl c).isPolymorphism_opLl ts (fun j => hts j c hc)
  obtain ⟨c, hc_mem, y, hge_y, w₁, hw₁_gt, t₁, ht₁R, ht₁_xy, ht₁_w₁, ht₁_gt, ht₁_ne⟩ := hex_c
  have ht_spec := hcs_tight c hc_mem
  obtain ⟨t₂, ht₂R, ht₂_w₁, ht₂_y_all, ht₂_ne, ht₂_gt_oth⟩ := ht_spec.2.2.2.2 w₁ hw₁_gt
  have ht₂_y : t₂ c.head < t₂ y := ht₂_y_all y hge_y
  have hdef_Rmi : IsPPDefinable L ℚ relRmi := by
    let W := Fin 3 ⊕ Fin k
    have hR_w : IsPPDefinable L ℚ {w : W → ℚ | Structure.RelMap r (w ∘ Sum.inr)} :=
      IsPPDefinable.rel r Sum.inr
    have hx_eq : IsPPDefinable L ℚ {w : W → ℚ | w (Sum.inl 0) = w (Sum.inr c.head)} :=
      IsPPDefinable.varEq (Sum.inl 0) (Sum.inr c.head)
    have hy_le : IsPPDefinable L ℚ {w : W → ℚ | w (Sum.inl 1) ≤ w (Sum.inr y)} := by
      have h := hle.preimage_comp ![Sum.inl (1 : Fin 3), Sum.inr y]
      convert h using 1; ext w; exact Iff.rfl
    have hz_le : IsPPDefinable L ℚ {w : W → ℚ | w (Sum.inl 2) ≤ w (Sum.inr w₁)} := by
      have h := hle.preimage_comp ![Sum.inl (2 : Fin 3), Sum.inr w₁]
      convert h using 1; ext w; exact Iff.rfl
    let gtOth := c.gtVars.filter (· ≠ w₁)
    have hgt_def : IsPPDefinable L ℚ
        {w : W → ℚ | ∀ v ∈ gtOth, w (Sum.inr c.head) ≤ w (Sum.inr v)} := by
      refine isPPDefinable_fin_inter gtOth
        (fun v => {w : W → ℚ | w (Sum.inr c.head) ≤ w (Sum.inr v)}) fun v _ => ?_
      have h := hle.preimage_comp (W := W) ![Sum.inr c.head, Sum.inr v]
      convert h using 1; ext w; exact Iff.rfl
    have hne_def : IsPPDefinable L ℚ
        {w : W → ℚ | ∀ z ∈ c.neVars, w (Sum.inr c.head) = w (Sum.inr z)} :=
      isPPDefinable_fin_inter c.neVars
        (fun z => {w : W → ℚ | w (Sum.inr c.head) = w (Sum.inr z)})
        fun z _ => IsPPDefinable.varEq (Sum.inr c.head) (Sum.inr z)
    have hbig := (hR_w.inter (hx_eq.inter (hy_le.inter (hz_le.inter
      (hgt_def.inter hne_def))))).exists_fin
    convert hbig using 1
    ext a
    simp only [mem_relRmi_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro (hab | hac)
      · let target : ℚ := max (a 0 + 1) (a 2)
        obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating ![t₁ c.head, t₁ w₁] ![a 0, target]
          (fun i j hij => by
            fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
            exact ht₁_w₁)
          (fun i j hij => by
            fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
            change a 0 < target
            dsimp [target]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _))
        have hα0 : α (t₁ c.head) = a 0 := hα 0
        have hα1 : α (t₁ w₁) = target := hα 1
        refine ⟨α ∘ t₁, hR_temp.map_orderIso α ht₁R, hα0.symm, ?_, ?_, ?_, ?_⟩
        · change a 1 ≤ α (t₁ y); rw [← ht₁_xy, hα0]; exact hab
        · change a 2 ≤ α (t₁ w₁); rw [hα1]; exact le_max_right _ _
        · intro v hv
          exact α.monotone (ht₁_gt v (List.mem_filter.mp hv).1)
        · intro z hz
          change α (t₁ c.head) = α (t₁ z); rw [ht₁_ne z hz]
      · let target : ℚ := max (a 0 + 1) (a 1)
        obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating
          ![t₂ w₁, t₂ c.head, t₂ y] ![a 2, a 0, target]
          (fun i j hij => by
            fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
            · exact ht₂_w₁
            · exact lt_trans ht₂_w₁ ht₂_y
            · exact ht₂_y)
          (fun i j hij => by
            fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
            · exact hac
            · change a 2 < target
              exact lt_trans hac (lt_of_lt_of_le (by linarith) (le_max_left _ _))
            · change a 0 < target
              exact lt_of_lt_of_le (by linarith) (le_max_left _ _))
        have hα0 : α (t₂ w₁) = a 2 := hα 0
        have hα1 : α (t₂ c.head) = a 0 := hα 1
        have hα2 : α (t₂ y) = target := hα 2
        refine ⟨α ∘ t₂, hR_temp.map_orderIso α ht₂R, hα1.symm, ?_, ?_, ?_, ?_⟩
        · change a 1 ≤ α (t₂ y); rw [hα2]; exact le_max_right _ _
        · change a 2 ≤ α (t₂ w₁); rw [hα0]
        · intro v hv
          obtain ⟨hv_gt, hv_ne⟩ := List.mem_filter.mp hv
          exact α.monotone (ht₂_gt_oth v hv_gt (by simpa using hv_ne))
        · intro z hz
          change α (t₂ c.head) = α (t₂ z); rw [ht₂_ne z hz]
    · rintro ⟨u, huR, hax, hby, hcw, hgt_u, hne_u⟩
      change a 0 = u c.head at hax
      change a 1 ≤ u y at hby
      change a 2 ≤ u w₁ at hcw
      have hu_c : c.Eval u := by
        have hu' : u ∈ R := huR
        rw [hcs_eq] at hu'
        exact hu' c hc_mem
      rcases hu_c with ⟨y', hy', hle_y⟩ | ⟨z, hz, hne⟩ | ⟨w, hw, hlt_w⟩
      · rcases Option.some.inj ((Option.mem_def.mp hy').symm.trans hge_y) with rfl
        exact Or.inl (by linarith)
      · exact absurd (hne_u z hz) hne
      · by_cases hww₁ : w = w₁
        · subst hww₁; exact Or.inr (by linarith)
        · have hv_mem : w ∈ gtOth := List.mem_filter.mpr ⟨hw, by simp [hww₁]⟩
          exact absurd hlt_w (not_lt_of_ge (hgt_u w hv_mem))
  exact ⟨hdef_Rmi, isPPDefinable_relJ_of_relRmi hdef_Rmi⟩

/-- **Lemma 5.3 (`thm:mixClosureFromLeq`, `LMCS-Revision.tex:1295–1319`).**
Let `(L, ℚ)` be a countable-signature first-order expansion of $(\mathbb{Q}; <)$ preserved by
`opMi` in which `≤` is not primitively positively definable. Then `L` has a binary polymorphism `f`
satisfying `f(0, 0) = 2`, `f(0, b) = 1` for all `b > 0`, and `f(a, 0) = 0` for all `a > 0`. -/
theorem lemma_mixClosureFromLeq {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ l, L.Relations l)] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hmi : IsStructurePolymorphism L opMi)
    (hnle : ¬IsPPDefinable L ℚ relLe) :
    ∃ f : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L f ∧
      f ![0, 0] = 2 ∧
      (∀ b : ℚ, 0 < b → f ![0, b] = 1) ∧
      (∀ a : ℚ, 0 < a → f ![a, 0] = 0) := by
  let _ : IsTemporalStructure L := hexp.1
  have hcat := IsTemporalStructure.isOmegaCategorical L
  have hex_not_le : ∃ (m : ℕ) (f : (Fin m → ℚ) → ℚ),
      IsStructurePolymorphism L f ∧ ¬IsPolymorphism f relLe := by
    by_contra hall
    push Not at hall
    exact hnle ((bodirsky_nesetril_iff hcat relLe).mpr fun {m} _ f hf => hall m f hf)
  obtain ⟨g₀, hg₀_pol, hg₀_nle⟩ := exists_binary_polymorphism_not_relLe L hex_not_le
  have hpol_lt : ∀ {m : ℕ} (h : (Fin m → ℚ) → ℚ),
      IsStructurePolymorphism L h → IsPolymorphism h relLt := by
    intro m h hh
    obtain ⟨rLt, hrLt⟩ := hexp.2
    have hR := (isStructurePolymorphism_iff_forall_rel (L := L)).mp hh rLt
    convert hR using 1; ext x; exact (hrLt x).symm
  have hg₀_lt : IsPolymorphism g₀ relLt := hpol_lt g₀ hg₀_pol
  have hex_g : ∃ g : (Fin 2 → ℚ) → ℚ, IsStructurePolymorphism L g ∧
      ∃ p₁ p₂ q : ℚ, p₁ < p₂ ∧ g ![p₂, q] < g ![p₁, q] := by
    simp only [IsPolymorphism, mem_relLe_iff, not_forall] at hg₀_nle
    obtain ⟨ts, hts, hbad⟩ := hg₀_nle
    have h0 : ts 0 0 ≤ ts 0 1 := hts 0
    have h1 : ts 1 0 ≤ ts 1 1 := hts 1
    have hgt : g₀ ![ts 0 1, ts 1 1] < g₀ ![ts 0 0, ts 1 0] := by
      have hbad' : g₀ (fun j => ts j 1) < g₀ (fun j => ts j 0) := not_le.mp hbad
      convert hbad' using 1 <;> (congr 1; ext j; fin_cases j <;> rfl)
    rcases lt_or_eq_of_le h0 with h0lt | h0eq
    · rcases lt_or_eq_of_le h1 with h1lt | h1eq
      · have hlt := hg₀_lt ts (fun j => by
          fin_cases j
          · exact h0lt
          · exact h1lt)
        change g₀ (fun j => ts j 0) < g₀ (fun j => ts j 1) at hlt
        have hlt' : g₀ ![ts 0 0, ts 1 0] < g₀ ![ts 0 1, ts 1 1] := by
          convert hlt using 1 <;> (congr 1; ext j; fin_cases j <;> rfl)
        linarith
      · exact ⟨g₀, hg₀_pol, ts 0 0, ts 0 1, ts 1 0, h0lt, h1eq ▸ hgt⟩
    · rcases lt_or_eq_of_le h1 with h1lt | h1eq
      · let gSwap : (Fin 2 → ℚ) → ℚ := fun x => g₀ ![x 1, x 0]
        have hswap_pol : IsStructurePolymorphism L gSwap := by
          have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
          have h := hcl.comp_mem (show g₀ ∈ structurePolymorphisms L ℚ 2 from hg₀_pol)
            (g := ![fun x : Fin 2 → ℚ => x 1, fun x => x 0])
            (fun i => by
              fin_cases i
              · exact hcl.proj_mem 1
              · exact hcl.proj_mem 0)
          change gSwap ∈ structurePolymorphisms L ℚ 2
          convert h using 1; ext x; simp only [gSwap]; congr 1; ext i; fin_cases i <;> rfl
        exact ⟨gSwap, hswap_pol, ts 1 0, ts 1 1, ts 0 0, h1lt, by
          dsimp only [gSwap]; simpa [h0eq] using hgt⟩
      · rw [h0eq, h1eq] at hgt; exact absurd hgt (lt_irrefl _)
  obtain ⟨g, hg_pol, p₁, p₂, q, hp, hgp⟩ := hex_g
  have hcl := (isLocallyClosed_structurePolymorphisms L ℚ).1
  have hα_pol : ∀ α : ℚ ≃o ℚ, (fun x : Fin 1 → ℚ => α (x 0)) ∈ structurePolymorphisms L ℚ 1 := by
    intro α
    change IsStructurePolymorphism L (fun x : Fin 1 → ℚ => α (x 0))
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r ts hts
    exact (hexp.1.definable_rel r).map_orderIso α (hts 0)
  have hmi_00_10 : opMi ![0, 0] < opMi ![1, 0] := by
    rw [opMi_lt_iff]
    refine ⟨Or.inr ⟨by norm_num, by norm_num [miRank_eq]⟩, ?_⟩
    rintro (h | ⟨_, h⟩) <;> norm_num [miRank_eq] at h
  have hmi_10_01 : opMi ![1, 0] < opMi ![0, 1] := by
    rw [opMi_lt_iff]
    refine ⟨Or.inr ⟨by norm_num, by norm_num [miRank_eq]⟩, ?_⟩
    rintro (h | ⟨_, h⟩) <;> norm_num [miRank_eq] at h
  have hmi_01_11 : opMi ![0, 1] < opMi ![1, 1] := by
    rw [opMi_lt_iff]
    refine ⟨Or.inl (by norm_num), ?_⟩
    rintro (h | ⟨h, _⟩) <;> norm_num at h
  obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating ![opMi ![0, 0], opMi ![1, 0] ] ![p₁, p₂]
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      exact hmi_00_10)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      exact hp)
  let β : ℚ ≃o ℚ :=
    { toFun := fun x => x + q, invFun := fun x => x - q,
      left_inv := fun x => by ring, right_inv := fun x => by ring,
      map_rel_iff' := by
        intro a b; change a + q ≤ b + q ↔ a ≤ b; constructor <;> intro h <;> linarith }
  obtain ⟨γ, hγ⟩ := exists_rat_orderIso_interpolating ![g ![p₂, q], g ![p₁, q] ] ![0, 1]
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      exact hgp)
    (fun i j hij => by
      fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
      norm_num)
  let g' : (Fin 2 → ℚ) → ℚ := fun x => γ (g ![α (x 0), β (x 1)])
  have hg'_pol : IsStructurePolymorphism L g' := by
    have hα0 : (fun x : Fin 2 → ℚ => α (x 0)) ∈ structurePolymorphisms L ℚ 2 :=
      hcl.comp_mem (hα_pol α) (fun _ : Fin 1 => hcl.proj_mem 0)
    have hβ1 : (fun x : Fin 2 → ℚ => β (x 1)) ∈ structurePolymorphisms L ℚ 2 :=
      hcl.comp_mem (hα_pol β) (fun _ : Fin 1 => hcl.proj_mem 1)
    have hg1 : (fun x : Fin 2 → ℚ => g ![α (x 0), β (x 1)]) ∈ structurePolymorphisms L ℚ 2 := by
      have h := hcl.comp_mem (show g ∈ structurePolymorphisms L ℚ 2 from hg_pol)
        (g := ![fun x => α (x 0), fun x => β (x 1)])
        (fun i => by
          fin_cases i
          · exact hα0
          · exact hβ1)
      convert h using 1; ext x; congr 1; ext i; fin_cases i <;> rfl
    exact hcl.comp_mem (hα_pol γ) (fun _ : Fin 1 => hg1)
  have hg'_lt : IsPolymorphism g' relLt := hpol_lt g' hg'_pol
  let g'' : (Fin 2 → ℚ) → ℚ := fun x => g' ![opMi x, x 1]
  have hg''_pol : IsStructurePolymorphism L g'' := by
    have h := hcl.comp_mem (show g' ∈ structurePolymorphisms L ℚ 2 from hg'_pol)
      (g := ![opMi, fun x : Fin 2 → ℚ => x 1])
      (fun i => by
        fin_cases i
        · exact hmi
        · exact hcl.proj_mem 1)
    change g'' ∈ structurePolymorphisms L ℚ 2
    have heq : g'' = fun x => g' (fun i => (![opMi, fun x : Fin 2 → ℚ => x 1] i) x) := by
      ext x; dsimp only [g'']; congr 1
    rwa [heq]
  have hg''_00 : g'' ![0, 0] = 1 := by
    have hα0 : α (opMi ![0, 0]) = p₁ := hα 0
    have hβ0 : β 0 = q := by simp [β]
    have hγ1 : γ (g ![p₁, q]) = 1 := hγ 1
    have h1 : (![(0 : ℚ), 0] : Fin 2 → ℚ) 1 = 0 := rfl
    dsimp only [g'', g']; rw [h1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hα0, hβ0, hγ1]
  have hmi_pos_0 : ∀ c : ℚ, 0 < c → opMi ![c, 0] = opMi ![1, 0] := fun c hc => by
    apply le_antisymm
    · rw [opMi_le_iff]; right
      exact ⟨by simp [min_eq_right hc.le], by norm_num [miRank_eq, hc, hc.ne']⟩
    · rw [opMi_le_iff]; right
      exact ⟨by simp [min_eq_right hc.le], by norm_num [miRank_eq, hc, hc.ne']⟩
  have hmi_0_pos : ∀ c : ℚ, 0 < c → opMi ![0, c] = opMi ![0, 1] := fun c hc => by
    apply le_antisymm
    · rw [opMi_le_iff]; right
      exact ⟨by simp [min_eq_left hc.le], by norm_num [miRank_eq, hc.ne, hc.not_gt]⟩
    · rw [opMi_le_iff]; right
      exact ⟨by simp [min_eq_left hc.le], by norm_num [miRank_eq, hc.ne, hc.not_gt]⟩
  have hg''_pos0 : ∀ c : ℚ, 0 < c → g'' ![c, 0] = 0 := fun c hc => by
    have hα1 : α (opMi ![1, 0]) = p₂ := hα 1
    have hβ0 : β 0 = q := by simp [β]
    have hγ0 : γ (g ![p₂, q]) = 0 := hγ 0
    have h1 : (![(c : ℚ), 0] : Fin 2 → ℚ) 1 = 0 := rfl
    dsimp only [g'', g']; rw [h1, hmi_pos_0 c hc]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hα1, hβ0, hγ0]
  have hg''_0pos : ∀ c : ℚ, 0 < c → 1 < g'' ![0, c] := fun c hc => by
    rw [← hg''_00]
    have hlt := hg'_lt ![![opMi ![0, 0], opMi ![0, c] ], ![0, c] ] (fun j => by
      fin_cases j
      · change opMi ![0, 0] < opMi ![0, c]
        rw [hmi_0_pos c hc]; exact lt_trans hmi_00_10 hmi_10_01
      · change (0 : ℚ) < c; exact hc)
    have h0 : (fun j => ![![opMi ![0, 0], opMi ![0, c] ], ![0, c] ] j 0) = ![opMi ![0, 0], 0] := by
      ext j; fin_cases j <;> rfl
    have h1 : (fun j => ![![opMi ![0, 0], opMi ![0, c] ], ![0, c] ] j 1) = ![opMi ![0, c], c] := by
      ext j; fin_cases j <;> rfl
    change g' (fun j => ![![opMi ![0, 0], opMi ![0, c] ], ![0, c] ] j 0) <
      g' (fun j => ![![opMi ![0, 0], opMi ![0, c] ], ![0, c] ] j 1) at hlt
    rw [h0, h1] at hlt
    exact hlt
  let f₀ : (Fin 2 → ℚ) → ℚ := fun x => opMi ![g'' ![x 1, x 0], g'' x]
  have hf₀_pol : IsStructurePolymorphism L f₀ := by
    have hg''_swap : (fun x : Fin 2 → ℚ => g'' ![x 1, x 0]) ∈ structurePolymorphisms L ℚ 2 := by
      have h := hcl.comp_mem (show g'' ∈ structurePolymorphisms L ℚ 2 from hg''_pol)
        (g := ![fun x : Fin 2 → ℚ => x 1, fun x => x 0])
        (fun i => by
          fin_cases i
          · exact hcl.proj_mem 1
          · exact hcl.proj_mem 0)
      convert h using 1; ext x; congr 1; ext i; fin_cases i <;> rfl
    have h := hcl.comp_mem (show opMi ∈ structurePolymorphisms L ℚ 2 from hmi)
      (g := ![fun x => g'' ![x 1, x 0], g''])
      (fun i => by
        fin_cases i
        · exact hg''_swap
        · exact hg''_pol)
    change f₀ ∈ structurePolymorphisms L ℚ 2
    have heq : f₀ = fun x => opMi (fun i => (![fun x => g'' ![x 1, x 0], g''] i) x) := by
      ext x; dsimp only [f₀]; congr 1; ext i; fin_cases i <;> rfl
    rwa [heq]
  obtain ⟨δ, hδ0, hδ1, hδ2⟩ := exists_rat_orderIso_three_012 hmi_10_01 hmi_01_11
  let f : (Fin 2 → ℚ) → ℚ := fun x => δ (f₀ x)
  have hf_pol : IsStructurePolymorphism L f :=
    hcl.comp_mem (hα_pol δ) (fun _ : Fin 1 => show f₀ ∈ structurePolymorphisms L ℚ 2 from hf₀_pol)
  refine ⟨f, hf_pol, ?_, ?_, ?_⟩
  · dsimp only [f, f₀]
    have hsw : (![(![(0 : ℚ), 0] : Fin 2 → ℚ) 1, (![0, 0] : Fin 2 → ℚ) 0]) = ![0, 0] := by
      ext i; fin_cases i <;> rfl
    rw [hsw, hg''_00, hδ2]
  · intro b hb
    dsimp only [f, f₀]
    have hsw : (![(![(0 : ℚ), b] : Fin 2 → ℚ) 1, (![0, b] : Fin 2 → ℚ) 0]) = ![b, 0] := by
      ext i; fin_cases i <;> rfl
    rw [hsw, hg''_pos0 b hb, hmi_0_pos (g'' ![0, b]) (by linarith [hg''_0pos b hb]), hδ1]
  · intro a ha
    dsimp only [f, f₀]
    have hsw : (![(![(a : ℚ), 0] : Fin 2 → ℚ) 1, (![a, 0] : Fin 2 → ℚ) 0]) = ![0, a] := by
      ext i; fin_cases i <;> rfl
    rw [hsw, hg''_pos0 a ha, hmi_pos_0 (g'' ![0, a]) (by linarith [hg''_0pos a ha]), hδ0]

/-- Relation symbols for the Proposition 5.4 counterexample structure $(\mathbb{Q}; <, X)$. -/
inductive RatLtXRel : ℕ → Type where
  | lt : RatLtXRel 2
  | relX : RatLtXRel 3
  deriving DecidableEq

/-- Signature of $(\mathbb{Q}; <, X)$. -/
@[expose] def RatLtXLang : Language.{0, 0} where
  Functions _ := Empty
  Relations := RatLtXRel

instance : RatLtXLang.IsRelational := fun _ => Empty.instIsEmpty

/-- Canonical structure $(\mathbb{Q}; <, X)$. -/
instance ratLtXStructure : RatLtXLang.Structure ℚ where
  funMap f := isEmptyElim f
  RelMap
    | .lt, x => x 0 < x 1
    | .relX, x => x ∈ relX

/-- **Counterexample to literal Proposition 5.4 (`thm:produce-mix`, `LMCS-Revision.tex:1325–1329`)
under standard Lean axioms (`0` megatheorems).**
The temporal first-order expansion $(\mathbb{Q}; <, X)$ is preserved by `opPp` and does not
primitively positively define `≤`, yet is NOT preserved by `opMix`. -/
theorem counterexample_prop5_4_ratLtX :
    IsFOExpansionOfRatLt RatLtXLang ∧
    IsStructurePolymorphism RatLtXLang opPp ∧
    ¬IsPPDefinable RatLtXLang ℚ relLe ∧
    ¬IsStructurePolymorphism RatLtXLang opMix := by
  have htemp : IsTemporalStructure RatLtXLang :=
    ⟨fun {k} r => by
      cases r
      · exact isTemporalRelation_relLt
      · exact isTemporalRelation_relX⟩
  have hmx : IsStructurePolymorphism RatLtXLang opMx := by
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r; cases r
    · exact isPolymorphism_opMx_relLt
    · exact isPolymorphism_opMx_relX
  refine ⟨⟨htemp, ⟨.lt, fun _ => Iff.rfl⟩⟩, ?_, ?_, ?_⟩
  · rw [isStructurePolymorphism_iff_forall_rel]
    intro k r
    exact (htemp.definable_rel r).isPolymorphism_of_mem_localClosure
      ((isStructurePolymorphism_iff_forall_rel (L := RatLtXLang)).mp hmx r)
      opPp_mem_localClosure_opMx
  · intro hle
    have hmx_le := hle.isPolymorphism (by decide : 1 ≤ 2) hmx
    have hres := hmx_le ![![0, 0], ![0, 1] ] (fun j => by
      fin_cases j
      · exact le_refl (0 : ℚ)
      · change (0 : ℚ) ≤ 1; norm_num)
    change opMx (fun j => ![![0, 0], ![0, 1] ] j 0) ≤
      opMx (fun j => ![![0, 0], ![0, 1] ] j 1) at hres
    have hres' : opMx ![0, 0] ≤ opMx ![0, 1] := by
      convert hres using 1 <;> (congr 1; ext j; fin_cases j <;> rfl)
    have hlt : opMx ![0, 1] < opMx ![0, 0] := by
      rw [opMx_lt_iff]
      exact ⟨Or.inr ⟨by norm_num, by simp [mxRank_eq]⟩,
        by rintro (h | ⟨_, h⟩) <;> simp [mxRank_eq] at h⟩
    linarith
  · intro hmix
    have hmix_X :=
      (isStructurePolymorphism_iff_forall_rel (L := RatLtXLang)).mp hmix RatLtXRel.relX
    have hres := hmix_X ![![0, 0, 1], ![0, 1, 0] ] (fun j => by
      fin_cases j
      · left; exact ⟨rfl, by norm_num⟩
      · right; left; exact ⟨rfl, by norm_num⟩)
    change (fun i => opMix (fun j => ![![0, 0, 1], ![0, 1, 0] ] j i)) ∈ relX at hres
    have hres' : ![opMix ![0, 0], opMix ![0, 1], opMix ![1, 0] ] ∈ relX := by
      have heq : ![opMix ![0, 0], opMix ![0, 1], opMix ![1, 0] ] =
          fun i => opMix (fun j => ![![0, 0, 1], ![0, 1, 0] ] j i) := by
        ext i; fin_cases i
        · exact congrArg opMix (by ext j; fin_cases j <;> rfl)
        · exact congrArg opMix (by ext j; fin_cases j <;> rfl)
        · exact congrArg opMix (by ext j; fin_cases j <;> rfl)
      rwa [heq]
    have hv := opMix_figure1_values
    simp only [mem_relX_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, hv.1, hv.2.1, hv.2.2.2.2.1] at hres'
    rcases hres' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> norm_num at h

/-- **Sharp repair of Proposition 5.4 (`thm:produce-mix`, `LMCS-Revision.tex:1325–1378`).**
Let `(L, ℚ)` be a countable-signature first-order expansion of $(\mathbb{Q}; <)$ preserved by
`opMi` in which `≤` is not primitively positively definable. Then `L` is preserved by `opMix`. -/
theorem isStructurePolymorphism_opMix_of_opMi_not_ppDef_le {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ l, L.Relations l)] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hmi : IsStructurePolymorphism L opMi)
    (hnle : ¬IsPPDefinable L ℚ relLe) :
    IsStructurePolymorphism L opMix := by
  classical
  let _ : IsTemporalStructure L := hexp.1
  obtain ⟨f, hf_pol, hf00, hf0b, hfa0⟩ := lemma_mixClosureFromLeq hexp hmi hnle
  have hpp_pol : IsStructurePolymorphism L opPp := by
    rw [isStructurePolymorphism_iff_forall_rel]
    intro k r
    exact (hexp.1.definable_rel r).isPolymorphism_of_mem_localClosure
      ((isStructurePolymorphism_iff_forall_rel (L := L)).mp hmi r)
      opPp_mem_localClosure_opMi
  have hf_lt : IsPolymorphism f relLt := by
    obtain ⟨rLt, hrLt⟩ := hexp.2
    have h := (isStructurePolymorphism_iff_forall_rel (L := L)).mp hf_pol rLt
    convert h using 1; ext x; exact (hrLt x).symm
  rw [isStructurePolymorphism_iff_forall_rel]
  intro k r ts hts
  let R : Set (Fin k → ℚ) := {x | Structure.RelMap r x}
  have hR_temp : IsTemporalRelation R := hexp.1.definable_rel r
  have hR_f : IsPolymorphism f R := (isStructurePolymorphism_iff_forall_rel (L := L)).mp hf_pol r
  have hR_pp : IsPolymorphism opPp R :=
    (isStructurePolymorphism_iff_forall_rel (L := L)).mp hpp_pol r
  let a : Fin k → ℚ := ts 0
  let b : Fin k → ℚ := ts 1
  have haR : a ∈ R := hts 0
  have hbR : b ∈ R := hts 1
  have hstratum : ∀ v : ℚ, ∃ w ∈ R,
      ∃ cγ cα cβ : ℚ, cγ < cα ∧ cα < cβ ∧
        (∀ i : Fin k, min (a i) (b i) = v → b i < a i → w i = cγ) ∧
        (∀ i : Fin k, min (a i) (b i) = v → a i < b i → w i = cα) ∧
        (∀ i : Fin k, min (a i) (b i) = v → a i = b i → w i = cβ) ∧
        (∀ i : Fin k, v < min (a i) (b i) → cβ < w i) := by
    intro v
    let a' : Fin k → ℚ := fun i => a i - v
    let b' : Fin k → ℚ := fun i => b i - v
    have ha'R : a' ∈ R := shift_mem_of_temporal hR_temp haR v
    have hb'R : b' ∈ R := shift_mem_of_temporal hR_temp hbR v
    have hfabR : (fun i => f ![a' i, b' i]) ∈ R := binary_apply_mem hR_f ha'R hb'R
    have hppbaR : (fun i => opPp ![b' i, a' i]) ∈ R := binary_apply_mem hR_pp hb'R ha'R
    let u : Fin k → ℚ := fun i => opPp ![f ![a' i, b' i], opPp ![b' i, a' i] ]
    have huR : u ∈ R := binary_apply_mem hR_pp hfabR hppbaR
    let uγ : ℚ := opPp ![0, opPp ![0, 0] ]
    let uβ : ℚ := opPp ![2, opPp ![0, 0] ]
    let uα : ℚ := opPp ![1, opPp ![1, 0] ]
    have hpp_0 : ∀ x : ℚ, opPp ![0, x] = opPp ![0, 0] := fun x =>
      le_antisymm ((opPp_le_iff _ _).mpr (Or.inl ⟨le_rfl, le_rfl⟩))
        ((opPp_le_iff _ _).mpr (Or.inl ⟨le_rfl, le_rfl⟩))
    have hpp_pos : ∀ x y : ℚ, 0 < x → opPp ![x, y] = opPp ![1, y] := fun x y hx =>
      le_antisymm ((opPp_le_iff _ _).mpr (Or.inr ⟨hx, by norm_num, le_rfl⟩))
        ((opPp_le_iff _ _).mpr (Or.inr ⟨by norm_num, hx, le_rfl⟩))
    have hu_γ : ∀ i, min (a i) (b i) = v → b i < a i → u i = uγ := by
      intro i hmin hba
      have hb0 : b' i = 0 := by dsimp [b']; rw [min_eq_right hba.le] at hmin; linarith
      have ha0 : 0 < a' i := by dsimp [a']; rw [min_eq_right hba.le] at hmin; linarith
      dsimp only [u, uγ]
      rw [hb0, hfa0 _ ha0, hpp_0 (opPp ![0, a' i]), hpp_0 (opPp ![0, 0])]
    have hu_β : ∀ i, min (a i) (b i) = v → a i = b i → u i = uβ := by
      intro i hmin hab
      have ha0 : a' i = 0 := by dsimp [a']; rw [hab, min_self] at hmin; linarith
      have hb0 : b' i = 0 := by dsimp [b']; rw [hab, min_self] at hmin; linarith
      dsimp only [u, uβ]; rw [ha0, hb0, hf00]
    have hu_α : ∀ i, min (a i) (b i) = v → a i < b i → u i = uα := by
      intro i hmin hab
      have ha0 : a' i = 0 := by dsimp [a']; rw [min_eq_left hab.le] at hmin; linarith
      have hb0 : 0 < b' i := by dsimp [b']; rw [min_eq_left hab.le] at hmin; linarith
      dsimp only [u, uα]; rw [ha0, hf0b _ hb0, hpp_pos _ _ hb0]
    have huγ_lt_uβ : uγ < uβ := by
      dsimp only [uγ, uβ]; rw [opPp_lt_iff]
      left; exact ⟨le_rfl, by norm_num⟩
    have huβ_lt_uα : uβ < uα := by
      dsimp only [uβ, uα]; rw [opPp_lt_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      right; refine ⟨by norm_num, by norm_num, ?_⟩
      rw [opPp_lt_iff]; left; exact ⟨le_rfl, by norm_num⟩
    have hu_gt : ∀ i, v < min (a i) (b i) → uα < u i := by
      intro i hgt
      have ha0 : 0 < a' i := by dsimp [a']; linarith [(lt_min_iff.mp hgt).1]
      have hb0 : 0 < b' i := by dsimp [b']; linarith [(lt_min_iff.mp hgt).2]
      have hfgt : 2 < f ![a' i, b' i] := by
        rw [← hf00]
        have h := hf_lt ![![0, a' i], ![0, b' i] ] (fun j => by fin_cases j <;> assumption)
        change f (fun j => ![![0, a' i], ![0, b' i] ] j 0) <
          f (fun j => ![![0, a' i], ![0, b' i] ] j 1) at h
        convert h using 1 <;> (congr 1; ext j; fin_cases j <;> rfl)
      dsimp only [u, uα]; rw [opPp_lt_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      right; refine ⟨by norm_num, by linarith, ?_⟩
      rw [opPp_lt_iff]; right; exact ⟨by norm_num, hb0, ha0⟩
    let u_s : Fin k → ℚ := fun i => u i - uβ
    have hu_sR : u_s ∈ R := shift_mem_of_temporal hR_temp huR uβ
    let z : Fin k → ℚ := fun i => f ![a' i, u_s i]
    have hzR : z ∈ R := binary_apply_mem hR_f ha'R hu_sR
    have hz_α : ∀ i, min (a i) (b i) = v → a i < b i → z i = 1 := by
      intro i hmin hab
      have ha0 : a' i = 0 := by dsimp [a']; rw [min_eq_left hab.le] at hmin; linarith
      have hu0 : 0 < u_s i := by dsimp [u_s]; rw [hu_α i hmin hab]; linarith
      dsimp only [z]; rw [ha0, hf0b _ hu0]
    have hz_β : ∀ i, min (a i) (b i) = v → a i = b i → z i = 2 := by
      intro i hmin hab
      have ha0 : a' i = 0 := by dsimp [a']; rw [hab, min_self] at hmin; linarith
      have hu0 : u_s i = 0 := by dsimp [u_s]; rw [hu_β i hmin hab, sub_self]
      dsimp only [z]; rw [ha0, hu0, hf00]
    have hz_gt : ∀ i, v < min (a i) (b i) → 2 < z i := by
      intro i hgt
      have ha0 : 0 < a' i := by dsimp [a']; linarith [(lt_min_iff.mp hgt).1]
      have hu0 : 0 < u_s i := by dsimp [u_s]; linarith [hu_gt i hgt]
      rw [← hf00]
      have h := hf_lt ![![0, a' i], ![0, u_s i] ] (fun j => by fin_cases j <;> assumption)
      change f (fun j => ![![0, a' i], ![0, u_s i] ] j 0) <
        f (fun j => ![![0, a' i], ![0, u_s i] ] j 1) at h
      convert h using 1 <;> ((try dsimp only [z]); congr 1; ext j; fin_cases j <;> rfl)
    let u_g : Fin k → ℚ := fun i => u i - uγ
    have hu_gR : u_g ∈ R := shift_mem_of_temporal hR_temp huR uγ
    let w : Fin k → ℚ := fun i => opPp ![u_g i, z i]
    have hwR : w ∈ R := binary_apply_mem hR_pp hu_gR hzR
    refine ⟨w, hwR, opPp ![0, 0], opPp ![1, 1], opPp ![1, 2], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [opPp_lt_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
      left; exact ⟨le_rfl, by norm_num⟩
    · simp only [opPp_lt_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
      right; exact ⟨by norm_num, by norm_num, by norm_num⟩
    · intro i hmin hba
      dsimp only [w, u_g]; rw [hu_γ i hmin hba, sub_self, hpp_0]
    · intro i hmin hab
      dsimp only [w, u_g]; rw [hu_α i hmin hab, hz_α i hmin hab]
      exact hpp_pos _ _ (by linarith)
    · intro i hmin hab
      dsimp only [w, u_g]; rw [hu_β i hmin hab, hz_β i hmin hab]
      exact hpp_pos _ _ (by linarith)
    · intro i hgt
      dsimp only [w, u_g]
      simp only [opPp_lt_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
      right
      exact ⟨by norm_num, by linarith [hu_gt i hgt], hz_gt i hgt⟩
  let V : Finset ℚ := Finset.univ.image fun i : Fin k => min (a i) (b i)
  let vals : List ℚ := V.sort (· ≤ ·)
  have hvals_sorted : vals.Pairwise (· < ·) := by
    have hle := V.pairwise_sort (· ≤ ·)
    have hnd := List.nodup_iff_pairwise_ne.mp (V.sort_nodup (· ≤ ·))
    exact (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hvals_mem : ∀ i : Fin k, min (a i) (b i) ∈ vals := fun i =>
    (V.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  suffices hfold : ∀ (l : List ℚ), l.Pairwise (· < ·) →
      ∃ acc ∈ R, ∀ i j : Fin k, min (a i) (b i) ∈ l → min (a j) (b j) ∈ l →
        (acc i ≤ acc j ↔ opMix ![a i, b i] ≤ opMix ![a j, b j]) by
    obtain ⟨acc, haccR, hacc_prof⟩ := hfold vals hvals_sorted
    have hprof : SameOrderProfile acc (fun i => opMix ![a i, b i]) :=
      fun i j => hacc_prof i j (hvals_mem i) (hvals_mem j)
    have hmem := (isTemporalRelation_iff_orderInvariant R).mp hR_temp hprof haccR
    convert hmem using 1
    ext i; congr 1; ext j; fin_cases j <;> rfl
  intro l
  induction l with
  | nil => intro _; exact ⟨a, haR, fun _ _ hi => nomatch hi⟩
  | cons v vs ih =>
    intro hpw
    obtain ⟨hv_lt, hvs_pw⟩ := List.pairwise_cons.mp hpw
    obtain ⟨acc, haccR, hacc_ord⟩ := ih hvs_pw
    obtain ⟨w, hwR, cγ, cα, cβ, hγα, hαβ, hwγ, hwα, hwβ, hwgt⟩ := hstratum v
    let w' : Fin k → ℚ := fun i => w i - cβ
    have hw'R : w' ∈ R := shift_mem_of_temporal hR_temp hwR cβ
    let acc' : Fin k → ℚ := fun i => opPp ![w' i, acc i]
    have hacc'R : acc' ∈ R := binary_apply_mem hR_pp hw'R haccR
    have hw'_le0 : ∀ i, min (a i) (b i) = v → w' i ≤ 0 := fun i hmin => by
      dsimp only [w']
      rcases lt_trichotomy (a i) (b i) with h | h | h
      · rw [hwα i hmin h]; linarith
      · rw [hwβ i hmin h]; linarith
      · rw [hwγ i hmin h]; linarith
    have hw'_ord_v : ∀ i j, min (a i) (b i) = v → min (a j) (b j) = v →
        (w' i ≤ w' j ↔ opMix ![a i, b i] ≤ opMix ![a j, b j]) := by
      intro i j hi hj
      rw [opMix_le_iff]
      simp only [hi, hj, lt_self_iff_false, true_and, false_or]
      dsimp only [w']
      rcases lt_trichotomy (a i) (b i) with h1 | h1 | h1 <;>
        rcases lt_trichotomy (a j) (b j) with h2 | h2 | h2
      · rw [hwα i hi h1, hwα j hj h2]; constructor <;> intro _ <;>
          first | exact Or.inr (Or.inl ⟨h1, h2.le⟩) | linarith
      · rw [hwα i hi h1, hwβ j hj h2]; constructor <;> intro _ <;>
          first | exact Or.inr (Or.inr h2) | linarith
      · rw [hwα i hi h1, hwγ j hj h2]; constructor <;> intro h
        · linarith
        · rcases h with h' | ⟨_, h'⟩ | h' <;> linarith
      · rw [hwβ i hi h1, hwα j hj h2]; constructor <;> intro h
        · linarith
        · rcases h with h' | ⟨h', _⟩ | h' <;> linarith
      · rw [hwβ i hi h1, hwβ j hj h2]; constructor <;> intro _ <;>
          first | exact Or.inr (Or.inr h2) | linarith
      · rw [hwβ i hi h1, hwγ j hj h2]; constructor <;> intro h
        · linarith
        · rcases h with h' | ⟨h', _⟩ | h' <;> linarith
      · rw [hwγ i hi h1, hwα j hj h2]; constructor <;> intro _ <;>
          first | exact Or.inl h1 | linarith
      · rw [hwγ i hi h1, hwβ j hj h2]; constructor <;> intro _ <;>
          first | exact Or.inl h1 | linarith
      · rw [hwγ i hi h1, hwγ j hj h2]; constructor <;> intro _ <;>
          first | exact Or.inl h1 | linarith
    refine ⟨acc', hacc'R, fun i j hi hj => ?_⟩
    rcases List.mem_cons.mp hi with hi_eq | hi_vs <;>
      rcases List.mem_cons.mp hj with hj_eq | hj_vs
    · dsimp only [acc']
      simp only [opPp_le_iff, ppPreorder_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hwi := hw'_le0 i hi_eq
      have hwj := hw'_le0 j hj_eq
      rw [← hw'_ord_v i j hi_eq hj_eq]
      constructor
      · rintro (⟨_, h⟩ | ⟨hpos, _, _⟩)
        · exact h
        · linarith
      · intro h; exact Or.inl ⟨hwi, h⟩
    · have hlt_v : v < min (a j) (b j) := hv_lt _ hj_vs
      have hwi := hw'_le0 i hi_eq
      have hwj : 0 < w' j := by dsimp [w']; linarith [hwgt j hlt_v]
      have hl : acc' i ≤ acc' j := by
        simp only [acc', opPp_le_iff, ppPreorder_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Or.inl ⟨hwi, by linarith⟩
      have hr : opMix ![a i, b i] ≤ opMix ![a j, b j] :=
        (opMix_le_iff _ _ _ _).mpr (Or.inl (hi_eq.symm ▸ hlt_v))
      exact iff_of_true hl hr
    · have hlt_v : v < min (a i) (b i) := hv_lt _ hi_vs
      have hwi : 0 < w' i := by dsimp [w']; linarith [hwgt i hlt_v]
      have hwj := hw'_le0 j hj_eq
      have hnl : ¬acc' i ≤ acc' j := by
        simp only [acc', opPp_le_iff, ppPreorder_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
        rintro (⟨h, _⟩ | ⟨_, h, _⟩) <;> linarith
      have hnr : ¬opMix ![a i, b i] ≤ opMix ![a j, b j] := by
        rw [opMix_le_iff]; rintro (h | ⟨h, _⟩) <;> linarith
      exact iff_of_false hnl hnr
    · have hwi : 0 < w' i := by dsimp [w']; linarith [hwgt i (hv_lt _ hi_vs)]
      have hwj : 0 < w' j := by dsimp [w']; linarith [hwgt j (hv_lt _ hj_vs)]
      dsimp only [acc']
      simp only [opPp_le_iff, ppPreorder_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← hacc_ord i j hi_vs hj_vs]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
        · linarith
        · exact h
      · intro h; exact Or.inr ⟨hwi, hwj, h⟩

/-- **Claim 1 in Proposition 5.5 (`LMCS-Revision.tex:1402–1409`).** -/
theorem mix_claim1_symm {n : ℕ} {R : Set (Fin n → ℚ)} {x y : Fin n} {zs : List (Fin n)}
    (hR_j : ∀ t ∈ R, (t y ≤ t x ∨ ∃ z ∈ zs, t z < t x) ∧ (t x ≤ t y ∨ ∃ z ∈ zs, t z < t y))
    (hrep : ∀ t ∈ R, t y < t x ∨ ∃ z ∈ zs, t z < t x) :
    ∀ t ∈ R, t x < t y ∨ ∃ z ∈ zs, t z < t y := by
  intro t ht
  rcases (hR_j t ht).2 with hxy | ⟨z, hz, htz⟩
  · rcases lt_or_eq_of_le hxy with hlt | heq
    · exact Or.inl hlt
    · rcases hrep t ht with hyx | ⟨z, hz, htz⟩
      · linarith
      · exact Or.inr ⟨z, hz, heq ▸ htz⟩
  · exact Or.inr ⟨z, hz, htz⟩

/-- **Claim 2 in Proposition 5.5 (`LMCS-Revision.tex:1411–1441`, Table 3).** -/
theorem mix_claim2_symm {n : ℕ} {R : Set (Fin n → ℚ)}
    (hR_temp : IsTemporalRelation R) (hR_mix : IsPolymorphism opMix R)
    {x y z0 : Fin n} {zOth : List (Fin n)}
    (hCy : ∀ t ∈ R, t x ≤ t y ∨ t z0 < t y ∨ ∃ z ∈ zOth, t z < t y)
    (htc : ∃ tc ∈ R, tc x = tc y ∧ tc x ≤ tc z0 ∧ ∀ z ∈ zOth, tc x ≤ tc z)
    (hdrop_x : ∀ t ∈ R, t y ≤ t x ∨ ∃ z ∈ zOth, t z < t x) :
    ∀ t ∈ R, t x ≤ t y ∨ ∃ z ∈ zOth, t z < t y := by
  intro t ht
  by_contra hbad
  push Not at hbad
  obtain ⟨ht_yx, ht_le_oth⟩ := hbad
  have hz0 : t z0 < t y := by
    rcases hCy t ht with h | h | ⟨z, hz, hlt⟩
    · linarith
    · exact h
    · exact absurd hlt (not_lt_of_ge (ht_le_oth z hz))
  obtain ⟨tc, htcR, htc_xy, _, htc_oth⟩ := htc
  obtain ⟨α₁, _, hα₁_1, hα₁_2⟩ := exists_rat_orderIso_three_012 hz0 ht_yx
  let tc' : Fin n → ℚ := fun i => tc i - tc x + 1
  have htc'R : tc' ∈ R := by
    have h := shift_mem_of_temporal hR_temp htcR (tc x - 1)
    convert h using 1; ext i; ring
  let t' : Fin n → ℚ := α₁ ∘ t
  have ht'R : t' ∈ R := hR_temp.map_orderIso α₁ ht
  let res : Fin n → ℚ := fun i => opMix ![t' i, tc' i]
  have hresR : res ∈ R := opMix_apply_mem hR_mix ht'R htc'R
  have hv := opMix_figure1_values
  have hrx : res x = 3 := by
    dsimp [res, t', tc']; rw [hα₁_2, sub_self, zero_add]; exact hv.2.2.2.2.2.2.2.2.1
  have hry : res y = 5 := by
    dsimp [res, t', tc']; rw [hα₁_1, ← htc_xy, sub_self, zero_add]; exact hv.2.2.2.2.2.2.2.1
  rcases hdrop_x res hresR with hle | ⟨z, hz, hlt⟩
  · rw [hrx, hry] at hle; norm_num at hle
  · have h1 : 1 ≤ t' z := by dsimp [t']; rw [← hα₁_1]; exact α₁.monotone (ht_le_oth z hz)
    have h2 : 1 ≤ tc' z := by dsimp [tc']; linarith [htc_oth z hz]
    have h3 : 3 ≤ res z := by
      dsimp only [res]
      rw [← hv.2.2.2.2.2.2.2.2.1, opMix_le_iff]
      rcases lt_or_eq_of_le (le_min h1 h2) with hlt' | heq'
      · exact Or.inl (by simpa [min_eq_right (show (1 : ℚ) ≤ 2 by norm_num)] using hlt')
      · exact Or.inr ⟨by simpa [min_eq_right (show (1 : ℚ) ≤ 2 by norm_num)] using heq',
          Or.inl (by norm_num)⟩
    linarith

/-- **Proposition 5.5 (`thm:mix`, `LMCS-Revision.tex:1383–1532`).**
Let `(L, ℚ)` be a first-order expansion of $(\mathbb{Q}; <)$ preserved by `opMix` but not by `opLl`.
Then `relJ` is primitively positively definable in `L`. -/
theorem prop_mix_not_ll_ppDefines_J {L : Language.{u, v}} [L.IsRelational] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hmix : IsStructurePolymorphism L opMix)
    (hnll : ¬IsStructurePolymorphism L opLl) :
    IsPPDefinable L ℚ relJ := by
  classical
  have hex : ∃ (k : ℕ) (r : L.Relations k),
      ¬IsPolymorphism opLl {x : Fin k → ℚ | Structure.RelMap r x} := by
    by_contra hall; push Not at hall
    exact hnll ((isStructurePolymorphism_iff_forall_rel (L := L)).mpr fun {k} r => hall k r)
  obtain ⟨k, r, hr_nll⟩ := hex
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    apply hr_nll; intro ts hts
    have heq : (fun i : Fin 0 => opLl (fun j => ts j i)) = ts 0 := funext fun i => Fin.elim0 i
    rw [heq]; exact hts 0
  let _ : NeZero k := ⟨hk_pos.ne'⟩
  let R : Set (Fin k → ℚ) := {x | Structure.RelMap r x}
  have hR_temp : IsTemporalRelation R := hexp.1.definable_rel r
  have hR_mix : IsPolymorphism opMix R :=
    (isStructurePolymorphism_iff_forall_rel (L := L)).mp hmix r
  obtain ⟨cs, hcs_eq⟩ := (isPolymorphism_opMix_iff_mixClauses R).mp ⟨hR_temp, hR_mix⟩
  have hex_j : ∃ (x y : Fin k) (zs : List (Fin k)),
      (∀ t ∈ R, (t y ≤ t x ∨ ∃ z ∈ zs, t z < t x) ∧ (t x ≤ t y ∨ ∃ z ∈ zs, t z < t y)) ∧
      ¬(∀ t ∈ R, t y < t x ∨ ∃ z ∈ zs, t z < t x) ∧
      ¬(∀ t ∈ R, t x = t y) := by
    by_contra hno
    push Not at hno
    apply hr_nll
    intro ts hts
    change (fun i => opLl (fun j => ts j i)) ∈ R
    rw [hcs_eq]
    intro c hc
    cases c with
    | neGt hx hne hgt =>
      let ll : LlClause k := ⟨some (hx, hgt), false, hne.map (hx, ·)⟩
      have hll_eval : ∀ a, ll.Eval a ↔ (MixClause.neGt hx hne hgt).Eval a := fun a => by
        simp [ll, LlClause.eval_iff, MixClause.eval_neGt_iff, or_comm]
      rw [← hll_eval]
      exact ll.isPolymorphism_opLl ts fun j =>
        (hll_eval (ts j)).mpr (by have hj : ts j ∈ R := hts j; rw [hcs_eq] at hj; exact hj _ hc)
    | jClause x y z0 zRest =>
      have hR_c : ∀ t ∈ R, (t y ≤ t x ∨ ∃ z ∈ z0 :: zRest, t z < t x) ∧
          (t x ≤ t y ∨ ∃ z ∈ z0 :: zRest, t z < t y) := fun t ht => by
        rw [hcs_eq] at ht; exact ht _ hc
      by_cases hrep_x : ∀ t ∈ R, t y < t x ∨ ∃ z ∈ z0 :: zRest, t z < t x
      · have hrep_y := mix_claim1_symm hR_c hrep_x
        let ll1 : LlClause k := ⟨some (x, y :: z0 :: zRest), false, []⟩
        let ll2 : LlClause k := ⟨some (y, x :: z0 :: zRest), false, []⟩
        have h1 := ll1.isPolymorphism_opLl ts fun j => by
          have hj := hrep_x (ts j) (hts j)
          simp only [ll1, LlClause.eval_iff, List.mem_cons, Bool.false_eq_true, false_and, or_false,
            List.not_mem_nil, exists_false]
          rcases hj with hlt | ⟨z, hz, hlt⟩
          · exact ⟨y, Or.inl rfl, hlt⟩
          · exact ⟨z, Or.inr (List.mem_cons.mp hz), hlt⟩
        have h2 := ll2.isPolymorphism_opLl ts fun j => by
          have hj := hrep_y (ts j) (hts j)
          simp only [ll2, LlClause.eval_iff, List.mem_cons, Bool.false_eq_true, false_and, or_false,
            List.not_mem_nil, exists_false]
          rcases hj with hlt | ⟨z, hz, hlt⟩
          · exact ⟨x, Or.inl rfl, hlt⟩
          · exact ⟨z, Or.inr (List.mem_cons.mp hz), hlt⟩
        simp only [ll1, ll2, LlClause.eval_iff, List.mem_cons, Bool.false_eq_true, false_and,
          or_false, List.not_mem_nil, exists_false] at h1 h2
        refine ⟨?_, ?_⟩
        · rcases h1 with ⟨w, rfl | hw, hlt⟩
          · exact Or.inl hlt.le
          · exact Or.inr ⟨w, List.mem_cons.mpr hw, hlt⟩
        · rcases h2 with ⟨w, rfl | hw, hlt⟩
          · exact Or.inl hlt.le
          · exact Or.inr ⟨w, List.mem_cons.mpr hw, hlt⟩
      · push Not at hrep_x
        have hall_eq := hno x y (z0 :: zRest) hR_c hrep_x
        have h0 := hall_eq (ts 0) (hts 0)
        have h1 := hall_eq (ts 1) (hts 1)
        have hxy : opLl (fun j => ts j x) = opLl (fun j => ts j y) :=
          congrArg opLl (funext fun j => by
            fin_cases j
            · exact h0
            · exact h1)
        exact ⟨Or.inl hxy.symm.le, Or.inl hxy.le⟩
  obtain ⟨x, y, zs₀, hzs₀_hold, hzs₀_nrep, hxy_neq⟩ := hex_j
  suffices hprune : ∀ (m : ℕ) (zs : List (Fin k)), zs.length ≤ m → zs.Nodup →
      (∀ t ∈ R, (t y ≤ t x ∨ ∃ z ∈ zs, t z < t x) ∧ (t x ≤ t y ∨ ∃ z ∈ zs, t z < t y)) →
      ¬(∀ t ∈ R, t y < t x ∨ ∃ z ∈ zs, t z < t x) →
      ∃ zs' : List (Fin k), zs'.Nodup ∧ zs' ≠ [] ∧
        (∀ t ∈ R, (t y ≤ t x ∨ ∃ z ∈ zs', t z < t x) ∧ (t x ≤ t y ∨ ∃ z ∈ zs', t z < t y)) ∧
        (∃ tc ∈ R, tc x = tc y ∧ ∀ z ∈ zs', tc x ≤ tc z) ∧
        (∀ z ∈ zs', (∃ tx ∈ R, tx z < tx x ∧ tx x < tx y ∧ ∀ w ∈ zs', w ≠ z → tx x ≤ tx w) ∧
                    (∃ ty ∈ R, ty z < ty y ∧ ty y < ty x ∧ ∀ w ∈ zs', w ≠ z → ty y ≤ ty w)) by
    have hnd_hold : ∀ t ∈ R, (t y ≤ t x ∨ ∃ z ∈ zs₀.dedup, t z < t x) ∧
        (t x ≤ t y ∨ ∃ z ∈ zs₀.dedup, t z < t y) := fun t ht => by
      simpa [List.mem_dedup] using hzs₀_hold t ht
    have hnd_nrep : ¬(∀ t ∈ R, t y < t x ∨ ∃ z ∈ zs₀.dedup, t z < t x) := by
      simpa [List.mem_dedup] using hzs₀_nrep
    obtain ⟨zs, hzs_nd, hzs_ne, hzs_hold, ⟨tc0, htc0R, htc0_xy, htc0_zs⟩, hwit⟩ :=
      hprune zs₀.dedup.length zs₀.dedup le_rfl (List.nodup_dedup _) hnd_hold hnd_nrep
    -- Step 1 (`eq:goal`, Table 4): upgrade `tc0` to `tcStar` with `tcStar x < tcStar z` (`z ∈ zs`)
    have hex_tcStar : ∃ tcStar ∈ R, tcStar x = tcStar y ∧ ∀ z ∈ zs, tcStar x < tcStar z := by
      suffices hup : ∀ (d : ℕ) (tc : Fin k → ℚ),
          tc ∈ R → tc x = tc y → (∀ z ∈ zs, tc x ≤ tc z) →
          (zs.filter fun z => decide (tc x = tc z)).length ≤ d →
          ∃ tcStar ∈ R, tcStar x = tcStar y ∧ ∀ z ∈ zs, tcStar x < tcStar z by
        exact hup (zs.filter fun z => decide (tc0 x = tc0 z)).length tc0
          htc0R htc0_xy htc0_zs le_rfl
      intro d
      induction d with
      | zero =>
        intro tc htcR htc_xy htc_zs hlen0
        refine ⟨tc, htcR, htc_xy, fun z hz => ?_⟩
        refine lt_of_le_of_ne (htc_zs z hz) fun heq => ?_
        have hmem : z ∈ zs.filter (fun w => decide (tc x = tc w)) :=
          List.mem_filter.mpr ⟨hz, decide_eq_true heq⟩
        have hpos : 0 < (zs.filter fun w => decide (tc x = tc w)).length :=
          List.length_pos_of_mem hmem
        omega
      | succ d ih =>
        intro tc htcR htc_xy htc_zs hlen
        by_cases hall : ∀ z ∈ zs, tc x < tc z
        · exact ⟨tc, htcR, htc_xy, hall⟩
        · push Not at hall
          obtain ⟨zi, hzi, hzi_le⟩ := hall
          have hzi_eq : tc x = tc zi := le_antisymm (htc_zs zi hzi) hzi_le
          obtain ⟨⟨tx, htxR, htx_zi, htx_xy, htx_oth⟩, _⟩ := hwit zi hzi
          let tc1 : Fin k → ℚ := fun i => tc i - tc x
          have htc1R : tc1 ∈ R := shift_mem_of_temporal hR_temp htcR (tc x)
          obtain ⟨α₂, hα₂_0, hα₂_1, hα₂_2⟩ := exists_rat_orderIso_three_012 htx_zi htx_xy
          let tx1 : Fin k → ℚ := α₂ ∘ tx
          have htx1R : tx1 ∈ R := hR_temp.map_orderIso α₂ htxR
          let tc' : Fin k → ℚ := fun i => opMix ![tc1 i, tx1 i]
          have htc'R : tc' ∈ R := opMix_apply_mem hR_mix htc1R htx1R
          have hv := opMix_figure1_values
          have htc'x : tc' x = 1 := by
            dsimp [tc', tc1, tx1]; rw [sub_self, hα₂_1]; exact hv.2.2.2.2.1
          have htc'y : tc' y = 1 := by
            dsimp [tc', tc1, tx1]; rw [← htc_xy, sub_self, hα₂_2]; exact hv.2.2.2.2.2.1
          have htc'zi : tc' zi = 2 := by
            dsimp [tc', tc1, tx1]; rw [← hzi_eq, sub_self, hα₂_0]; exact hv.1
          have htc'_le : ∀ w ∈ zs, tc' x ≤ tc' w := by
            intro w hw
            by_cases hwz : w = zi
            · subst hwz; rw [htc'x, htc'zi]; norm_num
            · have h1 : 0 ≤ tc1 w := by dsimp [tc1]; linarith [htc_zs w hw]
              have h2 : 1 ≤ tx1 w := by
                dsimp [tx1]; rw [← hα₂_1]; exact α₂.monotone (htx_oth w hw hwz)
              rw [htc'x]; dsimp only [tc']
              rw [← hv.2.2.2.2.1, opMix_le_iff]
              rcases lt_or_eq_of_le h1 with hpos | hzero
              · exact Or.inl (by
                  rw [min_eq_left (show (0 : ℚ) ≤ 1 by norm_num)]
                  exact lt_min hpos (by linarith))
              · exact Or.inr ⟨by rw [← hzero, min_eq_left (show (0 : ℚ) ≤ 1 by norm_num),
                  min_eq_left (by linarith)],
                  Or.inr (Or.inl ⟨by norm_num, by linarith⟩)⟩
          have htc'_strict : ∀ w ∈ zs, tc x < tc w → tc' x < tc' w := by
            intro w hw hlt
            have hwz : w ≠ zi := fun h => by subst h; linarith
            have h1 : 0 < tc1 w := by dsimp [tc1]; linarith
            have h2 : 1 ≤ tx1 w := by
              dsimp [tx1]; rw [← hα₂_1]; exact α₂.monotone (htx_oth w hw hwz)
            rw [htc'x]; dsimp only [tc']
            rw [← hv.2.2.2.2.1, opMix_lt_iff]
            exact Or.inl (by
              rw [min_eq_left (show (0 : ℚ) ≤ 1 by norm_num)]
              exact lt_min h1 (by linarith))
          have hsub_lt : (zs.filter fun w => decide (tc' x = tc' w)).length <
              (zs.filter fun w => decide (tc x = tc w)).length := by
            have hnd1 : (zs.filter fun w => decide (tc' x = tc' w)).Nodup := hzs_nd.filter _
            have hnd2 : (zs.filter fun w => decide (tc x = tc w)).Nodup := hzs_nd.filter _
            have hss : (zs.filter fun w => decide (tc' x = tc' w)).toFinset ⊂
                (zs.filter fun w => decide (tc x = tc w)).toFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun w hw => ?_, fun heq => ?_⟩
              · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hw ⊢
                refine ⟨hw.1, le_antisymm (htc_zs w hw.1) ?_⟩
                by_contra hlt; push Not at hlt
                exact ne_of_lt (htc'_strict w hw.1 hlt) hw.2
              · have hzi_in : zi ∈ (zs.filter fun w => decide (tc x = tc w)).toFinset := by
                  simp [hzi, hzi_eq]
                rw [← heq] at hzi_in
                simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hzi_in
                rcases hzi_in with ⟨_, hbad⟩
                rw [htc'x, htc'zi] at hbad; norm_num at hbad
            have hcard := Finset.card_lt_card hss
            rwa [List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hnd2] at hcard
          exact ih tc' htc'R (htc'x.trans htc'y.symm) htc'_le (by omega)
    obtain ⟨tcStar, htcStarR, htcStar_xy, htcStar_zs⟩ := hex_tcStar
    -- Step 2 (Table 5): pick `z₁ :: zRest = zs` and construct `txStar`, `tyStar`
    cases hzs_cons : zs with
    | nil => exact absurd hzs_cons hzs_ne
    | cons z₁ zRest =>
      subst hzs_cons
      obtain ⟨⟨tx₁, htx₁R, htx₁_z₁, htx₁_xy, htx₁_oth⟩,
              ⟨ty₁, hty₁R, hty₁_z₁, hty₁_yx, hty₁_oth⟩⟩ := hwit z₁ List.mem_cons_self
      have hz₁_notin : z₁ ∉ zRest := (List.nodup_cons.mp hzs_nd).1
      obtain ⟨α₁, hα₁_0, hα₁_1, hα₁_2⟩ := exists_rat_orderIso_three_012 htx₁_z₁ htx₁_xy
      obtain ⟨α₃, hα₃_0, hα₃_1, hα₃_2⟩ := exists_rat_orderIso_three_012 hty₁_z₁ hty₁_yx
      let tc' : Fin k → ℚ := fun i => tcStar i - tcStar x + 1
      have htc'R : tc' ∈ R := by
        have h := shift_mem_of_temporal hR_temp htcStarR (tcStar x - 1)
        convert h using 1; ext i; ring
      let tx' : Fin k → ℚ := α₁ ∘ tx₁
      let ty' : Fin k → ℚ := α₃ ∘ ty₁
      have htx'R : tx' ∈ R := hR_temp.map_orderIso α₁ htx₁R
      have hty'R : ty' ∈ R := hR_temp.map_orderIso α₃ hty₁R
      let hx : Fin k → ℚ := fun i => opMix ![tx' i, tc' i]
      let hy : Fin k → ℚ := fun i => opMix ![ty' i, tc' i]
      have hhxR : hx ∈ R := opMix_apply_mem hR_mix htx'R htc'R
      have hhyR : hy ∈ R := opMix_apply_mem hR_mix hty'R htc'R
      have hv := opMix_figure1_values
      have htc'x : tc' x = 1 := by dsimp [tc']; ring
      have htc'y : tc' y = 1 := by dsimp [tc']; linarith
      have htc'z : ∀ w ∈ z₁ :: zRest, 1 < tc' w := fun w hw => by
        dsimp [tc']; linarith [htcStar_zs w hw]
      have hhx_x : hx x = 5 := by dsimp [hx, tx']; rw [hα₁_1, htc'x]; exact hv.2.2.2.2.2.2.2.1
      have hhx_y : hx y = 3 := by dsimp [hx, tx']; rw [hα₁_2, htc'y]; exact hv.2.2.2.2.2.2.2.2.1
      have hhx_z₁ : hx z₁ = 1 := by
        dsimp [hx, tx']; rw [hα₁_0, opMix_eq_of_lt (by linarith [htc'z z₁ List.mem_cons_self])]
        simpa using mixAlpha_int 0
      have hhy_x : hy x = 3 := by dsimp [hy, ty']; rw [hα₃_2, htc'x]; exact hv.2.2.2.2.2.2.2.2.1
      have hhy_y : hy y = 5 := by dsimp [hy, ty']; rw [hα₃_1, htc'y]; exact hv.2.2.2.2.2.2.2.1
      have hhy_z₁ : hy z₁ = 1 := by
        dsimp [hy, ty']; rw [hα₃_0, opMix_eq_of_lt (by linarith [htc'z z₁ List.mem_cons_self])]
        simpa using mixAlpha_int 0
      have hop_ge4 : ∀ a b : ℚ, 1 ≤ a → 1 < b → 4 ≤ opMix ![a, b] := fun a b ha hb => by
        rw [← hv.2.2.2.2.2.2.2.2.2.2.1, opMix_le_iff]
        rcases lt_or_eq_of_le ha with hpos | rfl
        · exact Or.inl (by rw [min_eq_left (show (1 : ℚ) ≤ 2 by norm_num)]; exact lt_min hpos hb)
        · exact Or.inr ⟨by rw [min_eq_left hb.le, min_eq_left (show (1 : ℚ) ≤ 2 by norm_num)],
            Or.inr (Or.inl ⟨by norm_num, hb.le⟩)⟩
      have hhx_oth : ∀ w ∈ zRest, 4 ≤ hx w := fun w hw => by
        have hwne : w ≠ z₁ := fun h => hz₁_notin (h ▸ hw)
        have h1 : 1 ≤ tx' w := by
          dsimp [tx']; rw [← hα₁_1]
          exact α₁.monotone (htx₁_oth w (List.mem_cons_of_mem z₁ hw) hwne)
        exact hop_ge4 (tx' w) (tc' w) h1 (htc'z w (List.mem_cons_of_mem z₁ hw))
      have hhy_oth : ∀ w ∈ zRest, 4 ≤ hy w := fun w hw => by
        have hwne : w ≠ z₁ := fun h => hz₁_notin (h ▸ hw)
        have h1 : 1 ≤ ty' w := by
          dsimp [ty']; rw [← hα₃_1]
          exact α₃.monotone (hty₁_oth w (List.mem_cons_of_mem z₁ hw) hwne)
        exact hop_ge4 (ty' w) (tc' w) h1 (htc'z w (List.mem_cons_of_mem z₁ hw))
      obtain ⟨α₄, hα₄⟩ := exists_rat_orderIso_interpolating ![1, 3, 4, 5] ![0, 1, 2, 3]
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
          all_goals norm_num)
        (fun i j hij => by
          fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
          all_goals norm_num)
      have hα₄_0 : α₄ 1 = 0 := hα₄ 0
      have hα₄_1 : α₄ 3 = 1 := hα₄ 1
      have hα₄_2 : α₄ 4 = 2 := hα₄ 2
      have hα₄_3 : α₄ 5 = 3 := hα₄ 3
      let hx' : Fin k → ℚ := α₄ ∘ hx
      let hy' : Fin k → ℚ := α₄ ∘ hy
      have hhx'R : hx' ∈ R := hR_temp.map_orderIso α₄ hhxR
      have hhy'R : hy' ∈ R := hR_temp.map_orderIso α₄ hhyR
      let txStar : Fin k → ℚ := fun i => opMix ![hx' i, hy' i]
      let tyStar : Fin k → ℚ := fun i => opMix ![hy' i, hx' i]
      have htxStarR : txStar ∈ R := opMix_apply_mem hR_mix hhx'R hhy'R
      have htyStarR : tyStar ∈ R := opMix_apply_mem hR_mix hhy'R hhx'R
      have htxStar_z₁ : txStar z₁ = 2 := by
        dsimp [txStar, hx', hy']; rw [hhx_z₁, hhy_z₁, hα₄_0]; exact hv.1
      have htxStar_x : txStar x = 3 := by
        dsimp [txStar, hx', hy']; rw [hhx_x, hhy_x, hα₄_3, hα₄_1]; exact hv.2.2.2.2.2.2.2.2.2.1
      have htxStar_y : txStar y = 4 := by
        dsimp [txStar, hx', hy']; rw [hhx_y, hhy_y, hα₄_1, hα₄_3]; exact hv.2.2.2.2.2.2.2.2.2.2.2.1
      have htyStar_z₁ : tyStar z₁ = 2 := by
        dsimp [tyStar, hx', hy']; rw [hhx_z₁, hhy_z₁, hα₄_0]; exact hv.1
      have htyStar_x : tyStar x = 4 := by
        dsimp [tyStar, hx', hy']; rw [hhx_x, hhy_x, hα₄_3, hα₄_1]; exact hv.2.2.2.2.2.2.2.2.2.2.2.1
      have htyStar_y : tyStar y = 3 := by
        dsimp [tyStar, hx', hy']; rw [hhx_y, hhy_y, hα₄_1, hα₄_3]; exact hv.2.2.2.2.2.2.2.2.2.1
      have hop_ge6 : ∀ a b : ℚ, 2 ≤ a → 2 ≤ b → 6 ≤ opMix ![a, b] := fun a b ha hb => by
        rw [← hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1, opMix_le_iff]
        rcases lt_or_eq_of_le (le_min ha hb) with hlt | heq
        · exact Or.inl (by simpa [min_eq_right (show (2 : ℚ) ≤ 3 by norm_num)] using hlt)
        · exact Or.inr ⟨by simpa [min_eq_right (show (2 : ℚ) ≤ 3 by norm_num)] using heq,
            Or.inl (by norm_num)⟩
      have htxStar_oth : ∀ w ∈ zRest, 6 ≤ txStar w := fun w hw =>
        hop_ge6 (hx' w) (hy' w) (by dsimp [hx']; rw [← hα₄_2]; exact α₄.monotone (hhx_oth w hw))
          (by dsimp [hy']; rw [← hα₄_2]; exact α₄.monotone (hhy_oth w hw))
      have htyStar_oth : ∀ w ∈ zRest, 6 ≤ tyStar w := fun w hw =>
        hop_ge6 (hy' w) (hx' w) (by dsimp [hy']; rw [← hα₄_2]; exact α₄.monotone (hhy_oth w hw))
          (by dsimp [hx']; rw [← hα₄_2]; exact α₄.monotone (hhx_oth w hw))
      -- Step 3 (`LMCS-Revision.tex:1516–1532`): build pp-definition `ψ'` of `relJ`
      obtain ⟨rLt, hrLt⟩ := hexp.2
      have hlt_def : IsPPDefinable L ℚ relLt :=
        ⟨⟨0, [.rel rLt ![Sum.inl 0, Sum.inl 1] ]⟩, by
          ext v; simp only [Set.mem_ofPred_eq, PPFormula.realize_iff, PPAtom.realize_rel,
            List.mem_cons, List.not_mem_nil, or_false, forall_eq, hrLt, mem_relLt_iff]
          exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨_, h⟩ => h⟩⟩
      let W := Fin 3 ⊕ Fin k
      have hR_w : IsPPDefinable L ℚ {w : W → ℚ | Structure.RelMap r (w ∘ Sum.inr)} :=
        IsPPDefinable.rel r Sum.inr
      have hx_eq : IsPPDefinable L ℚ {w : W → ℚ | w (Sum.inl 0) = w (Sum.inr x)} :=
        IsPPDefinable.varEq (Sum.inl 0) (Sum.inr x)
      have hy_eq : IsPPDefinable L ℚ {w : W → ℚ | w (Sum.inl 1) = w (Sum.inr y)} :=
        IsPPDefinable.varEq (Sum.inl 1) (Sum.inr y)
      have hz₁_lt : IsPPDefinable L ℚ {w : W → ℚ | w (Sum.inl 2) < w (Sum.inr z₁)} := by
        have h := hlt_def.preimage_comp ![Sum.inl (2 : Fin 3), Sum.inr z₁]
        convert h using 1; ext w; exact Iff.rfl
      have hoth_def : IsPPDefinable L ℚ
          {w : W → ℚ | ∀ v ∈ zRest,
            w (Sum.inr x) < w (Sum.inr v) ∧ w (Sum.inr y) < w (Sum.inr v)} := by
        refine isPPDefinable_fin_inter zRest
          (fun v => {w : W → ℚ | w (Sum.inr x) < w (Sum.inr v) ∧ w (Sum.inr y) < w (Sum.inr v)})
          fun v _ => ?_
        have h1 : IsPPDefinable L ℚ {w : W → ℚ | w (Sum.inr x) < w (Sum.inr v)} := by
          have h := hlt_def.preimage_comp (W := W) ![Sum.inr x, Sum.inr v]
          convert h using 1; ext w; exact Iff.rfl
        have h2 : IsPPDefinable L ℚ {w : W → ℚ | w (Sum.inr y) < w (Sum.inr v)} := by
          have h := hlt_def.preimage_comp (W := W) ![Sum.inr y, Sum.inr v]
          convert h using 1; ext w; exact Iff.rfl
        exact h1.inter h2
      have hbig := (hR_w.inter (hx_eq.inter (hy_eq.inter (hz₁_lt.inter hoth_def)))).exists_fin
      convert hbig using 1
      ext a
      simp only [mem_relJ_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · have h_eq : a 0 = a 1 →
            ∃ u : Fin k → ℚ, Structure.RelMap r u ∧ a 0 = u x ∧ a 1 = u y ∧ a 2 < u z₁ ∧
              ∀ v ∈ zRest, u x < u v ∧ u y < u v := fun hab => by
          let target : ℚ := max (a 0 + 1) (a 2 + 1)
          obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating
            ![tcStar x, tcStar z₁] ![a 0, target]
            (fun i j hij => by
              fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
              exact htcStar_zs z₁ List.mem_cons_self)
            (fun i j hij => by
              fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
              change a 0 < target
              dsimp [target]; exact lt_of_lt_of_le (by linarith) (le_max_left _ _))
          have hα0 : α (tcStar x) = a 0 := hα 0
          have hα1 : α (tcStar z₁) = target := hα 1
          refine ⟨α ∘ tcStar, hR_temp.map_orderIso α htcStarR, hα0.symm, ?_, ?_, ?_⟩
          · change a 1 = α (tcStar y); rw [← htcStar_xy, hα0, hab]
          · change a 2 < α (tcStar z₁); rw [hα1]
            exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
          · intro v hv
            have hxv := α.strictMono (htcStar_zs v (List.mem_cons_of_mem z₁ hv))
            exact ⟨hxv, by change α (tcStar y) < α (tcStar v); rw [← htcStar_xy]; exact hxv⟩
        rintro (hab | ⟨hca, hcb⟩)
        · exact h_eq hab
        · rcases lt_trichotomy (a 0) (a 1) with hab | hab | hab
          · let mid : ℚ := (a 2 + a 0) / 2
            obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating
              ![txStar z₁, txStar x, txStar y] ![mid, a 0, a 1]
              (fun i j hij => by
                fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
                · change txStar z₁ < txStar x; rw [htxStar_z₁, htxStar_x]; norm_num
                · change txStar z₁ < txStar y; rw [htxStar_z₁, htxStar_y]; norm_num
                · change txStar x < txStar y; rw [htxStar_x, htxStar_y]; norm_num)
              (fun i j hij => by
                fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
                · change mid < a 0; dsimp [mid]; linarith
                · change mid < a 1; dsimp [mid]; linarith
                · exact hab)
            have hα0 : α (txStar z₁) = mid := hα 0
            have hα1 : α (txStar x) = a 0 := hα 1
            have hα2 : α (txStar y) = a 1 := hα 2
            refine ⟨α ∘ txStar, hR_temp.map_orderIso α htxStarR, hα1.symm, hα2.symm, ?_, ?_⟩
            · change a 2 < α (txStar z₁); rw [hα0]; dsimp [mid]; linarith
            · intro v hv
              have hv6 := htxStar_oth v hv
              exact ⟨α.strictMono (by rw [htxStar_x]; linarith),
                     α.strictMono (by rw [htxStar_y]; linarith)⟩
          · exact h_eq hab
          · let mid : ℚ := (a 2 + a 1) / 2
            obtain ⟨α, hα⟩ := exists_rat_orderIso_interpolating
              ![tyStar z₁, tyStar y, tyStar x] ![mid, a 1, a 0]
              (fun i j hij => by
                fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
                · change tyStar z₁ < tyStar y; rw [htyStar_z₁, htyStar_y]; norm_num
                · change tyStar z₁ < tyStar x; rw [htyStar_z₁, htyStar_x]; norm_num
                · change tyStar y < tyStar x; rw [htyStar_y, htyStar_x]; norm_num)
              (fun i j hij => by
                fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
                · change mid < a 1; dsimp [mid]; linarith
                · change mid < a 0; dsimp [mid]; linarith
                · exact hab)
            have hα0 : α (tyStar z₁) = mid := hα 0
            have hα1 : α (tyStar y) = a 1 := hα 1
            have hα2 : α (tyStar x) = a 0 := hα 2
            refine ⟨α ∘ tyStar, hR_temp.map_orderIso α htyStarR, hα2.symm, hα1.symm, ?_, ?_⟩
            · change a 2 < α (tyStar z₁); rw [hα0]; dsimp [mid]; linarith
            · intro v hv
              have hv6 := htyStar_oth v hv
              exact ⟨α.strictMono (by rw [htyStar_x]; linarith),
                     α.strictMono (by rw [htyStar_y]; linarith)⟩
      · rintro ⟨u, huR, hax, hay, haz₁, hoth⟩
        change a 0 = u x at hax
        change a 1 = u y at hay
        change a 2 < u z₁ at haz₁
        obtain ⟨h1, h2⟩ := hzs_hold u huR
        have h1' : u y ≤ u x ∨ u z₁ < u x := by
          rcases h1 with h | ⟨w, hw, hlt⟩
          · exact Or.inl h
          · rcases List.mem_cons.mp hw with rfl | hwr
            · exact Or.inr hlt
            · exact absurd hlt (not_lt_of_gt (hoth w hwr).1)
        have h2' : u x ≤ u y ∨ u z₁ < u y := by
          rcases h2 with h | ⟨w, hw, hlt⟩
          · exact Or.inl h
          · rcases List.mem_cons.mp hw with rfl | hwr
            · exact Or.inr hlt
            · exact absurd hlt (not_lt_of_gt (hoth w hwr).2)
        rcases h1' with hle1 | hlt1 <;> rcases h2' with hle2 | hlt2
        · exact Or.inl (by linarith)
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
  -- Prove `hprune` by induction on `m`
  have hzs_ne_of_hold : ∀ zs : List (Fin k),
      (∀ t ∈ R, (t y ≤ t x ∨ ∃ z ∈ zs, t z < t x) ∧ (t x ≤ t y ∨ ∃ z ∈ zs, t z < t y)) →
      zs ≠ [] := fun zs hhold hnil => by
    subst hnil
    apply hxy_neq; intro t ht
    obtain ⟨h1, h2⟩ := hhold t ht
    have h1' : t y ≤ t x := h1.elim id fun ⟨_, h, _⟩ => nomatch h
    have h2' : t x ≤ t y := h2.elim id fun ⟨_, h, _⟩ => nomatch h
    exact le_antisymm h2' h1'
  intro m
  induction m with
  | zero =>
    intro zs hlen _ hhold _
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) (hzs_ne_of_hold zs hhold)
  | succ m ih =>
    intro zs hlen hnd hhold hnrep
    have hzs_ne : zs ≠ [] := hzs_ne_of_hold zs hhold
    push Not at hnrep
    obtain ⟨tc, htcR, htc_le, htc_zs⟩ := hnrep
    have htc_eq : tc x = tc y := le_antisymm htc_le (by
      rcases (hhold tc htcR).1 with h | ⟨z, hz, hlt⟩
      · exact h
      · exact absurd hlt (not_lt_of_ge (htc_zs z hz)))
    have hclaim2 : ∀ z ∈ zs,
        (∀ t ∈ R, t y ≤ t x ∨ ∃ w ∈ zs.erase z, t w < t x) →
        ∀ t ∈ R, t x ≤ t y ∨ ∃ w ∈ zs.erase z, t w < t y := fun z hz hdx =>
      mix_claim2_symm hR_temp hR_mix
        (fun t ht => by
          rcases (hhold t ht).2 with h | ⟨w, hw, hlt⟩
          · exact Or.inl h
          · by_cases hwz : w = z
            · exact Or.inr (Or.inl (hwz ▸ hlt))
            · exact Or.inr (Or.inr ⟨w, (List.mem_erase_of_ne hwz).mpr hw, hlt⟩))
        ⟨tc, htcR, htc_eq, htc_zs z hz, fun w hw => htc_zs w (List.mem_of_mem_erase hw)⟩
        hdx
    have hclaim2_sym : ∀ z ∈ zs,
        (∀ t ∈ R, t x ≤ t y ∨ ∃ w ∈ zs.erase z, t w < t y) →
        ∀ t ∈ R, t y ≤ t x ∨ ∃ w ∈ zs.erase z, t w < t x := fun z hz hdy =>
      mix_claim2_symm hR_temp hR_mix
        (fun t ht => by
          rcases (hhold t ht).1 with h | ⟨w, hw, hlt⟩
          · exact Or.inl h
          · by_cases hwz : w = z
            · exact Or.inr (Or.inl (hwz ▸ hlt))
            · exact Or.inr (Or.inr ⟨w, (List.mem_erase_of_ne hwz).mpr hw, hlt⟩))
        ⟨tc, htcR, htc_eq.symm, htc_eq ▸ htc_zs z hz,
          fun w hw => htc_eq ▸ htc_zs w (List.mem_of_mem_erase hw)⟩
        hdy
    by_cases hdrop : ∃ z ∈ zs,
        (∀ t ∈ R, t y ≤ t x ∨ ∃ w ∈ zs.erase z, t w < t x) ∨
        (∀ t ∈ R, t x ≤ t y ∨ ∃ w ∈ zs.erase z, t w < t y)
    · have hne_er : ∀ z ∈ zs, ¬(∀ t ∈ R, t y < t x ∨ ∃ w ∈ zs.erase z, t w < t x) := by
        intro z _ hall
        rcases hall tc htcR with hlt | ⟨w, hw, hlt⟩
        · linarith
        · exact not_lt_of_ge (htc_zs w (List.mem_of_mem_erase hw)) hlt
      obtain ⟨z, hz, hdx | hdy⟩ := hdrop
      · exact ih (zs.erase z) (by rw [List.length_erase_of_mem hz]; omega)
          (hnd.erase z) (fun t ht => ⟨hdx t ht, hclaim2 z hz hdx t ht⟩) (hne_er z hz)
      · exact ih (zs.erase z) (by rw [List.length_erase_of_mem hz]; omega)
          (hnd.erase z) (fun t ht => ⟨hclaim2_sym z hz hdy t ht, hdy t ht⟩) (hne_er z hz)
    · push Not at hdrop
      refine ⟨zs, hnd, hzs_ne, hhold, ⟨tc, htcR, htc_eq, htc_zs⟩, fun z hz => ?_⟩
      obtain ⟨⟨tx, htxR, htx_xy, htx_oth⟩, ⟨ty, htyR, hty_yx, hty_oth⟩⟩ := hdrop z hz
      have htx_z : tx z < tx x := by
        rcases (hhold tx htxR).1 with h | ⟨w, hw, hlt⟩
        · linarith
        · by_cases hwz : w = z
          · rwa [← hwz]
          · exact absurd hlt (not_lt_of_ge (htx_oth w ((List.mem_erase_of_ne hwz).mpr hw)))
      have hty_z : ty z < ty y := by
        rcases (hhold ty htyR).2 with h | ⟨w, hw, hlt⟩
        · linarith
        · by_cases hwz : w = z
          · rwa [← hwz]
          · exact absurd hlt (not_lt_of_ge (hty_oth w ((List.mem_erase_of_ne hwz).mpr hw)))
      exact ⟨⟨tx, htxR, htx_z, htx_xy, fun w hw h => htx_oth w ((List.mem_erase_of_ne h).mpr hw)⟩,
        ⟨ty, htyR, hty_z, hty_yx, fun w hw h => hty_oth w ((List.mem_erase_of_ne h).mpr hw)⟩⟩

/-- **Proposition 5.6 (`thm:mi`, `LMCS-Revision.tex:1542–1549`).**
Let `(L, ℚ)` be a countable-signature first-order expansion of $(\mathbb{Q}; <)$ preserved by
`opMi` but not by `opLl`. Then `relJ` is primitively positively definable in `L`. -/
theorem prop_mi_not_ll_ppDefines_J {L : Language.{u, v}} [L.IsRelational]
    [Countable (Σ l, L.Relations l)] [L.Structure ℚ]
    (hexp : IsFOExpansionOfRatLt L)
    (hmi : IsStructurePolymorphism L opMi)
    (hnll : ¬IsStructurePolymorphism L opLl) :
    IsPPDefinable L ℚ relJ := by
  let _ : IsTemporalStructure L := hexp.1
  by_cases hle : IsPPDefinable L ℚ relLe
  · exact (prop_mi_plus_le_ppDefines_J L hle hmi hnll).2
  · have hmix := isStructurePolymorphism_opMix_of_opMi_not_ppDef_le hexp hmi hle
    exact prop_mix_not_ll_ppDefines_J hexp hmix hnll

end Section5Mi

end Papers.arxiv_2012_05682
