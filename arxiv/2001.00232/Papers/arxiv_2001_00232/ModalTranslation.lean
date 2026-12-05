module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chrysafis Hartonas, "A Characterization
   Result for Non-Distributive Logics", arXiv:2001.00232v1, https://arxiv.org/abs/2001.00232.
   Original paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Basic
public import Papers.arxiv_2001_00232.Defs
public import Papers.arxiv_2001_00232.LatticeExpansions

/-!
# Sorted Modal Logic, 2KB/2KDB Validity, and Full-and-Faithful Modal Translation

Formalizes Section 3 (`main.tex`, lines 287–448) of Chrysafis
Hartonas, *A Characterization Result for Non-Distributive Logics* (`arXiv:2001.00232v1`):
Section 3.1 (modal extension identities, `2KB`/`2KDB` validity, Eq. (4)),
Section 3.2 (Table 3: `transBullet`, `transCirc`), Theorem 3.2
(`SortedModel.toNLEModel`, `properties_of_trans`, valid on arbitrary
and hence section-stable frames), and Corollary 3.3 / Remark 3.4
(`ModalFormula.IsStableModal`, `IsCoStableModal`, `modal_characterization_one`,
`modal_characterization_partial`).
-/

public section

namespace Papers.arxiv_2001_00232

universe u

/-! ### Serial Polarities, Modal Extension Identities, and `2KB`/`2KDB` Validity -/

namespace Polarity

/-- Seriality condition (Eq. (4)) on a polarity `(A, I, B)`. -/
def IsSerial (P : Polarity.{u}) : Prop :=
  (∀ a : P.A, ∃ b : P.B, P.inc a b) ∧ (∀ b : P.B, ∃ a : P.A, P.inc a b)

lemma isSerial_def (P : Polarity.{u}) : P.IsSerial =
    ((∀ a : P.A, ∃ b : P.B, P.inc a b) ∧ (∀ b : P.B, ∃ a : P.A, P.inc a b)) := by rfl

@[simp, grind =] lemma isSerial_iff {P : Polarity.{u}} : P.IsSerial ↔
    (∀ a : P.A, ∃ b : P.B, P.inc a b) ∧ (∀ b : P.B, ∃ a : P.A, P.inc a b) := by rfl

end Polarity

namespace SortedModel

variable {τ : SimilarityType} (M : SortedModel.{u} τ)

@[simp] lemma interpOne_var (i : ℕ) : M.interpOne (.var .one i) = M.valOne i := by
  ext a; simp only [mem_interpOne, sat_var_one]
@[simp] lemma interpPartial_var (i : ℕ) : M.interpPartial (.var .partial_ i) = M.valPartial i := by
  ext b; simp only [mem_interpPartial, sat_var_partial]
@[simp] lemma interpOne_neg (α : ModalFormula τ .one) : M.interpOne (.neg α) = (M.interpOne α)ᶜ :=
  Set.ext fun _ ↦ by simp only [mem_interpOne, sat_neg, Set.mem_compl_iff]
@[simp] lemma interpPartial_neg (β : ModalFormula τ .partial_) :
    M.interpPartial (.neg β) = (M.interpPartial β)ᶜ :=
  Set.ext fun _ ↦ by simp only [mem_interpPartial, sat_neg, Set.mem_compl_iff]
@[simp] lemma interpOne_and (α η : ModalFormula τ .one) :
    M.interpOne (α.and η) = M.interpOne α ∩ M.interpOne η :=
  Set.ext fun _ ↦ by simp only [mem_interpOne, sat_and, Set.mem_inter_iff]
@[simp] lemma interpPartial_and (β δ : ModalFormula τ .partial_) :
    M.interpPartial (β.and δ) = M.interpPartial β ∩ M.interpPartial δ :=
  Set.ext fun _ ↦ by simp only [mem_interpPartial, sat_and, Set.mem_inter_iff]
@[simp] lemma interpOne_or (α η : ModalFormula τ .one) :
    M.interpOne (α.or η) = M.interpOne α ∪ M.interpOne η :=
  Set.ext fun _ ↦ by simp only [mem_interpOne, sat_or, Set.mem_union]
@[simp] lemma interpPartial_or (β δ : ModalFormula τ .partial_) :
    M.interpPartial (β.or δ) = M.interpPartial β ∪ M.interpPartial δ :=
  Set.ext fun _ ↦ by simp only [mem_interpPartial, sat_or, Set.mem_union]
@[simp] lemma interpOne_top : M.interpOne (.top .one) = Set.univ :=
  Set.ext fun _ ↦ by simp only [mem_interpOne, sat_top, Set.mem_univ]
@[simp] lemma interpPartial_top : M.interpPartial (.top .partial_) = Set.univ :=
  Set.ext fun _ ↦ by simp only [mem_interpPartial, sat_top, Set.mem_univ]
@[simp] lemma interpOne_bot : M.interpOne (.bot .one) = ∅ :=
  Set.ext fun _ ↦ by simp only [mem_interpOne, sat_bot, Set.mem_empty_iff_false]
@[simp] lemma interpPartial_bot : M.interpPartial (.bot .partial_) = ∅ :=
  Set.ext fun _ ↦ by simp only [mem_interpPartial, sat_bot, Set.mem_empty_iff_false]
@[simp] lemma interpOne_box (β : ModalFormula τ .partial_) :
    M.interpOne (.box β) = M.frame.toPolarity.bboxI (M.interpPartial β) :=
  Set.ext fun _ ↦ by simp only [mem_interpOne, sat_box_one, Polarity.mem_bboxI, mem_interpPartial]
@[simp] lemma interpPartial_box (α : ModalFormula τ .one) :
    M.interpPartial (.box α) = M.frame.toPolarity.boxI (M.interpOne α) := by
  ext b; simp only [mem_interpPartial, sat_box_partial, Polarity.mem_boxI, mem_interpOne]
@[simp] lemma interpOne_diaI (β : ModalFormula τ .partial_) :
    M.interpOne (.diaI β) = M.frame.toPolarity.bdiaI (M.interpPartial β) :=
  Set.ext fun _ ↦ by
    simp only [mem_interpOne, sat_diaI_one, Polarity.mem_bdiaI, mem_interpPartial]
    exact exists_congr fun _ ↦ and_comm
@[simp] lemma interpPartial_diaI (α : ModalFormula τ .one) :
    M.interpPartial (.diaI α) = M.frame.toPolarity.diaI (M.interpOne α) :=
  Set.ext fun _ ↦ by
    simp only [mem_interpPartial, sat_diaI_partial, Polarity.mem_diaI, mem_interpOne]
    exact exists_congr fun _ ↦ and_comm
@[simp] lemma interpSort_dia (idx : Fin τ.numOps)
    (args : ∀ j : Fin (τ.dist idx).arity, ModalFormula τ ((τ.dist idx).argSort j)) :
    M.interpSort (.dia idx args) = M.frame.imageOp idx (fun j ↦ M.interpSort (args j)) :=
  Set.ext fun _ ↦ by simp only [mem_interpSort, sat_dia, SortedFrame.mem_imageOp]

/-- Validity of the sort-`1` B-axiom `α → ⊞ ◇ α` (`2KB`). -/
theorem sat_B_axiom_one (a : M.frame.A) (α : ModalFormula τ .one) :
    M.Sat (s := .one) a (.imp α (.box (.diaI α))) := by
  simp only [sat_imp, sat_box_one, sat_diaI_partial]; exact fun ha b hab ↦ ⟨a, hab, ha⟩

/-- Validity of the sort-`∂` B-axiom `β → □ ◆ β` (`2KB`). -/
theorem sat_B_axiom_partial (b : M.frame.B) (β : ModalFormula τ .partial_) :
    M.Sat (s := .partial_) b (.imp β (.box (.diaI β))) := by
  simp only [sat_imp, sat_box_partial, sat_diaI_one]; exact fun hb a hab ↦ ⟨b, hab, hb⟩

/-- Validity of the sort-`1` K-axiom `⊞(β → δ) → (⊞ β → ⊞ δ)` (`2KB`). -/
theorem sat_K_axiom_one (a : M.frame.A) (β δ : ModalFormula τ .partial_) :
    M.Sat (s := .one) a (.imp (.box (.imp β δ)) (.imp (.box β) (.box δ))) := by
  simp only [sat_imp, sat_box_one]; exact fun h₁ h₂ b hab ↦ h₁ b hab (h₂ b hab)

/-- Validity of the sort-`∂` K-axiom `□(α → η) → (□ α → □ η)` (`2KB`). -/
theorem sat_K_axiom_partial (b : M.frame.B) (α η : ModalFormula τ .one) :
    M.Sat (s := .partial_) b (.imp (.box (.imp α η)) (.imp (.box α) (.box η))) := by
  simp only [sat_imp, sat_box_partial]; exact fun h₁ h₂ a hab ↦ h₁ a hab (h₂ a hab)

/-- Normality of polyadic sorted diamonds with respect to falsity `⊥`. -/
theorem sat_dia_bot (idx : Fin τ.numOps) (m : Fin (τ.dist idx).arity)
    (args : ∀ j : Fin (τ.dist idx).arity, ModalFormula τ ((τ.dist idx).argSort j))
    (x : M.frame.toPolarity.carrier (τ.dist idx).outSort) :
    ¬ M.Sat x (.dia idx (Function.update args m (.bot _))) := by
  rw [sat_dia]; rintro ⟨ws, _, hws⟩
  have hm := hws m; simp only [Function.update_self, sat_bot] at hm

/-- Normality of polyadic sorted diamonds with respect to binary disjunction `∨`. -/
theorem sat_dia_or (idx : Fin τ.numOps) (m : Fin (τ.dist idx).arity)
    (args : ∀ j : Fin (τ.dist idx).arity, ModalFormula τ ((τ.dist idx).argSort j))
    (φ ψ : ModalFormula τ ((τ.dist idx).argSort m))
    (x : M.frame.toPolarity.carrier (τ.dist idx).outSort) :
    M.Sat x (.dia idx (Function.update args m (φ.or ψ))) ↔
      M.Sat x (.dia idx (Function.update args m φ)) ∨
        M.Sat x (.dia idx (Function.update args m ψ)) := by
  have upd : ∀ {ws : ∀ j : Fin (τ.dist idx).arity, M.frame.carrier ((τ.dist idx).argSort j)}
      {θ₁ θ₂ : ModalFormula τ ((τ.dist idx).argSort m)},
      (∀ j, M.Sat (ws j) (Function.update args m θ₁ j)) → M.Sat (ws m) θ₂ →
      ∀ j, M.Sat (ws j) (Function.update args m θ₂ j) := fun hws hθ j ↦ by
    by_cases hjm : j = m
    · subst hjm; simpa only [Function.update_self] using hθ
    · have hj := hws j; simpa only [Function.update_of_ne hjm] using hj
  simp only [sat_dia]
  refine ⟨fun ⟨ws, hr, hws⟩ ↦ ?_, ?_⟩
  · have hm : M.Sat (ws m) (φ.or ψ) := by simpa only [Function.update_self] using hws m
    exact ((sat_or ..).mp hm).imp (fun h ↦ ⟨ws, hr, upd hws h⟩) (fun h ↦ ⟨ws, hr, upd hws h⟩)
  · rintro (⟨ws, hr, hws⟩ | ⟨ws, hr, hws⟩)
    · have hm : M.Sat (ws m) φ := by simpa only [Function.update_self] using hws m
      exact ⟨ws, hr, upd hws ((sat_or ..).mpr (.inl hm))⟩
    · have hm : M.Sat (ws m) ψ := by simpa only [Function.update_self] using hws m
      exact ⟨ws, hr, upd hws ((sat_or ..).mpr (.inr hm))⟩

/-- Validity of the sort-`1` D-axiom `⊞ β → ◆ β` on serial polarity frames (`2KDB`). -/
theorem sat_D_axiom_one (hser : M.frame.toPolarity.IsSerial)
    (a : M.frame.A) (β : ModalFormula τ .partial_) :
    M.Sat (s := .one) a (.imp (.box β) (.diaI β)) := by
  simp only [sat_imp, sat_box_one, sat_diaI_one]
  intro h; rcases hser.1 a with ⟨b, hab⟩; exact ⟨b, hab, h b hab⟩

/-- Validity of the sort-`∂` D-axiom `□ α → ◇ α` on serial polarity frames (`2KDB`). -/
theorem sat_D_axiom_partial (hser : M.frame.toPolarity.IsSerial)
    (b : M.frame.B) (α : ModalFormula τ .one) :
    M.Sat (s := .partial_) b (.imp (.box α) (.diaI α)) := by
  simp only [sat_imp, sat_box_partial, sat_diaI_partial]
  intro h; rcases hser.2 b with ⟨a, hab⟩; exact ⟨a, hab, h a hab⟩

end SortedModel

/-! ### Semantic Equivalence API and Boxed-Formula Stability -/

namespace ModalFormula

variable {τ : SimilarityType}

lemma semEquiv_iff_interpSort_eq {s : Sort2} {φ ψ : ModalFormula τ s} :
    SemEquiv.{u} φ ψ ↔ ∀ M : SortedModel.{u} τ, M.interpSort φ = M.interpSort ψ := by
  rw [semEquiv_iff]
  refine ⟨fun h M ↦ Set.ext fun x ↦ by simp only [SortedModel.mem_interpSort]; exact h M x,
    fun h M x ↦ ?_⟩
  have hx : (x ∈ M.interpSort φ) = (x ∈ M.interpSort ψ) := congrArg (fun S ↦ x ∈ S) (h M)
  simpa only [SortedModel.mem_interpSort, eq_iff_iff] using hx
lemma semEquiv_iff_interpOne_eq {α η : ModalFormula τ .one} :
    SemEquiv.{u} α η ↔ ∀ M : SortedModel.{u} τ, M.interpOne α = M.interpOne η := by
  simpa only [SortedModel.interpSort_one] using semEquiv_iff_interpSort_eq (φ := α) (ψ := η)
lemma semEquiv_iff_interpPartial_eq {β δ : ModalFormula τ .partial_} :
    SemEquiv.{u} β δ ↔ ∀ M : SortedModel.{u} τ, M.interpPartial β = M.interpPartial δ := by
  simpa only [SortedModel.interpSort_partial] using semEquiv_iff_interpSort_eq (φ := β) (ψ := δ)
lemma SemEquiv.refl {s : Sort2} (φ : ModalFormula τ s) : SemEquiv.{u} φ φ :=
  semEquiv_iff.mpr fun _ _ ↦ Iff.rfl
lemma SemEquiv.symm {s : Sort2} {φ ψ : ModalFormula τ s} (h : SemEquiv.{u} φ ψ) :
    SemEquiv.{u} ψ φ := semEquiv_iff.mpr fun M x ↦ (semEquiv_iff.mp h M x).symm
lemma SemEquiv.trans {s : Sort2} {φ ψ χ : ModalFormula τ s}
    (h₁ : SemEquiv.{u} φ ψ) (h₂ : SemEquiv.{u} ψ χ) : SemEquiv.{u} φ χ :=
  semEquiv_iff.mpr fun M x ↦ (semEquiv_iff.mp h₁ M x).trans (semEquiv_iff.mp h₂ M x)
lemma SemEquiv.neg {s : Sort2} {φ ψ : ModalFormula τ s} (h : SemEquiv.{u} φ ψ) :
    SemEquiv.{u} (.neg φ) (.neg ψ) :=
  semEquiv_iff.mpr fun M x ↦ by
    simp only [SortedModel.sat_neg]; exact not_congr (semEquiv_iff.mp h M x)
lemma SemEquiv.imp {s : Sort2} {φ₁ ψ₁ φ₂ ψ₂ : ModalFormula τ s}
    (h₁ : SemEquiv.{u} φ₁ ψ₁) (h₂ : SemEquiv.{u} φ₂ ψ₂) :
    SemEquiv.{u} (.imp φ₁ φ₂) (.imp ψ₁ ψ₂) :=
  semEquiv_iff.mpr fun M x ↦ by
    simp only [SortedModel.sat_imp]
    exact imp_congr (semEquiv_iff.mp h₁ M x) (semEquiv_iff.mp h₂ M x)
lemma SemEquiv.and {s : Sort2} {φ₁ ψ₁ φ₂ ψ₂ : ModalFormula τ s}
    (h₁ : SemEquiv.{u} φ₁ ψ₁) (h₂ : SemEquiv.{u} φ₂ ψ₂) :
    SemEquiv.{u} (φ₁.and φ₂) (ψ₁.and ψ₂) :=
  semEquiv_iff.mpr fun M x ↦ by
    simp only [SortedModel.sat_and]
    exact and_congr (semEquiv_iff.mp h₁ M x) (semEquiv_iff.mp h₂ M x)
lemma SemEquiv.or {s : Sort2} {φ₁ ψ₁ φ₂ ψ₂ : ModalFormula τ s}
    (h₁ : SemEquiv.{u} φ₁ ψ₁) (h₂ : SemEquiv.{u} φ₂ ψ₂) :
    SemEquiv.{u} (φ₁.or φ₂) (ψ₁.or ψ₂) :=
  semEquiv_iff.mpr fun M x ↦ by
    simp only [SortedModel.sat_or]
    exact or_congr (semEquiv_iff.mp h₁ M x) (semEquiv_iff.mp h₂ M x)
lemma SemEquiv.box {s : Sort2} {φ ψ : ModalFormula τ s.dual} (h : SemEquiv.{u} φ ψ) :
    SemEquiv.{u} (.box (s := s) φ) (.box (s := s) ψ) := by
  cases s <;> (rw [semEquiv_iff] at h ⊢; intro M x)
  · simp only [SortedModel.sat_box_one]; exact forall₂_congr fun b _ ↦ h M b
  · simp only [SortedModel.sat_box_partial]; exact forall₂_congr fun a _ ↦ h M a
lemma SemEquiv.diaI {s : Sort2} {φ ψ : ModalFormula τ s.dual} (h : SemEquiv.{u} φ ψ) :
    SemEquiv.{u} (.diaI (s := s) φ) (.diaI (s := s) ψ) := by
  cases s <;> (rw [semEquiv_iff] at h ⊢; intro M x)
  · simp only [SortedModel.sat_diaI_one]; exact exists_congr fun b ↦ and_congr_right fun _ ↦ h M b
  · simp only [SortedModel.sat_diaI_partial]
    exact exists_congr fun a ↦ and_congr_right fun _ ↦ h M a
lemma SemEquiv.dia {idx : Fin τ.numOps}
    {args₁ args₂ : ∀ j : Fin (τ.dist idx).arity, ModalFormula τ ((τ.dist idx).argSort j)}
    (h : ∀ j, SemEquiv.{u} (args₁ j) (args₂ j)) :
    SemEquiv.{u} (.dia idx args₁) (.dia idx args₂) :=
  semEquiv_iff.mpr fun M x ↦ by
    simp only [SortedModel.sat_dia]
    exact exists_congr fun ws ↦ and_congr_right fun _ ↦
      forall_congr' fun j ↦ semEquiv_iff.mp (h j) M (ws j)
lemma semEquiv_neg_neg {s : Sort2} (φ : ModalFormula τ s) : SemEquiv.{u} (.neg (.neg φ)) φ :=
  semEquiv_iff.mpr fun M x ↦ by simp only [SortedModel.sat_neg, not_not]

/-- Every sort-`1` boxed formula is stable: `⊞ β ≡ ⊞ ◇ ⊞ β`. -/
theorem semEquiv_box_diaI_box_one (β : ModalFormula τ .partial_) :
    SemEquiv.{u} (.box (s := .one) β) (.box (.diaI (.box β))) :=
  semEquiv_iff_interpOne_eq.mpr fun M ↦ by
    simp only [SortedModel.interpOne_box, SortedModel.interpPartial_diaI, Polarity.bboxI_diaI_bboxI]

/-- Every sort-`∂` boxed formula is co-stable: `□ α ≡ □ ◆ □ α`. -/
theorem semEquiv_box_diaI_box_partial (α : ModalFormula τ .one) :
    SemEquiv.{u} (.box (s := .partial_) α) (.box (.diaI (.box α))) :=
  semEquiv_iff_interpPartial_eq.mpr fun M ↦ by
    simp only [SortedModel.interpPartial_box, SortedModel.interpOne_diaI, Polarity.boxI_bdiaI_boxI]

end ModalFormula

/-! ### Modal Translation `T^•_π` and Co-Translation `T^∘_π` (Table 3) -/

private def opPair {τ : SimilarityType} :
    {s : Sort2} → ModalFormula τ s → ModalFormula τ .one × ModalFormula τ .partial_
  | .one, d => let t1 : ModalFormula τ .one := .box (.diaI d); (t1, .box (.neg t1))
  | .partial_, d => let t2 : ModalFormula τ .partial_ := .box (.diaI d); (.box (.neg t2), t2)

private lemma opPair_eq_one {τ : SimilarityType} {s : Sort2} (h : s = .one) (d : ModalFormula τ s) :
    (opPair d).1 = .box (.diaI (h ▸ d : ModalFormula τ .one)) ∧
      (opPair d).2 = .box (.neg (opPair d).1) := by subst h; exact ⟨rfl, rfl⟩

private lemma opPair_eq_partial {τ : SimilarityType} {s : Sort2} (h : s = .partial_)
    (d : ModalFormula τ s) :
    (opPair d).2 = .box (.diaI (h ▸ d : ModalFormula τ .partial_)) ∧
      (opPair d).1 = .box (.neg (opPair d).2) := by subst h; exact ⟨rfl, rfl⟩

private def transPair {τ : SimilarityType}
    (enum : ℕ → ModalFormula τ .partial_) (π : Equiv.Perm ℕ) :
    NLEFormula τ → ModalFormula τ .one × ModalFormula τ .partial_
  | .var i => (.box (enum (π i)), .box (.diaI (.neg (enum (π i)))))
  | .top => (.top .one, .box (.bot .one))
  | .bot => (.box (.bot .partial_), .top .partial_)
  | .and φ ψ =>
    let pφ := transPair enum π φ; let pψ := transPair enum π ψ
    (pφ.1.and pψ.1, .box ((ModalFormula.diaI pφ.2).or (ModalFormula.diaI pψ.2)))
  | .or φ ψ =>
    let pφ := transPair enum π φ; let pψ := transPair enum π ψ
    (.box ((ModalFormula.diaI pφ.1).or (ModalFormula.diaI pψ.1)), pφ.2.and pψ.2)
  | .op idx args =>
    opPair (ModalFormula.dia idx fun j ↦
      match (τ.dist idx).argSort j with
      | .one => (transPair enum π (args j)).1
      | .partial_ => (transPair enum π (args j)).2)

section Translation

variable {τ : SimilarityType} (enum : ℕ → ModalFormula τ .partial_) (π : Equiv.Perm ℕ)

/-- Modal translation `T^•_π : Λ_τ → L₁` (Table 3). -/
def transBullet (φ : NLEFormula τ) : ModalFormula τ .one := (transPair enum π φ).1

/-- Modal co-translation `T^∘_π : Λ_τ → L_∂` (Table 3). -/
def transCirc (φ : NLEFormula τ) : ModalFormula τ .partial_ := (transPair enum π φ).2

/-- Sort-indexed modal translation: `T^•_π` at sort `1` and `T^∘_π` at sort `∂`. -/
def transSort : (s : Sort2) → NLEFormula τ → ModalFormula τ s
  | .one, φ => transBullet enum π φ
  | .partial_, φ => transCirc enum π φ

@[simp] lemma transSort_one (φ : NLEFormula τ) :
    transSort enum π .one φ = transBullet enum π φ := by rfl
@[simp] lemma transSort_partial (φ : NLEFormula τ) :
    transSort enum π .partial_ φ = transCirc enum π φ := by rfl
@[simp] lemma transBullet_var (i : ℕ) : transBullet enum π (.var i) = .box (enum (π i)) := by rfl
@[simp] lemma transCirc_var (i : ℕ) :
    transCirc enum π (.var i) = .box (.diaI (.neg (enum (π i)))) := by rfl
@[simp] lemma transBullet_top : transBullet enum π .top = .top .one := by rfl
@[simp] lemma transCirc_top : transCirc enum π .top = .box (.bot .one) := by rfl
@[simp] lemma transBullet_bot : transBullet enum π .bot = .box (.bot .partial_) := by rfl
@[simp] lemma transCirc_bot : transCirc enum π .bot = .top .partial_ := by rfl
@[simp] lemma transBullet_and (φ ψ : NLEFormula τ) :
    transBullet enum π (.and φ ψ) = (transBullet enum π φ).and (transBullet enum π ψ) := by rfl
@[simp] lemma transCirc_and (φ ψ : NLEFormula τ) :
    transCirc enum π (.and φ ψ) = .box ((ModalFormula.diaI (transCirc enum π φ)).or
      (ModalFormula.diaI (transCirc enum π ψ))) := by rfl
@[simp] lemma transBullet_or (φ ψ : NLEFormula τ) :
    transBullet enum π (.or φ ψ) = .box ((ModalFormula.diaI (transBullet enum π φ)).or
      (ModalFormula.diaI (transBullet enum π ψ))) := by rfl
@[simp] lemma transCirc_or (φ ψ : NLEFormula τ) :
    transCirc enum π (.or φ ψ) = (transCirc enum π φ).and (transCirc enum π ψ) := by rfl

private lemma transPair_op_args_eq (idx : Fin τ.numOps)
    (args : Fin (τ.dist idx).arity → NLEFormula τ) :
    (fun j : Fin (τ.dist idx).arity ↦
      match (τ.dist idx).argSort j with
      | .one => (transPair enum π (args j)).1
      | .partial_ => (transPair enum π (args j)).2) =
    fun j ↦ transSort enum π ((τ.dist idx).argSort j) (args j) := by
  funext j; cases (τ.dist idx).argSort j <;> rfl

@[simp] lemma transBullet_op_one (idx : Fin τ.numOps) (h : (τ.dist idx).outSort = .one)
    (args : Fin (τ.dist idx).arity → NLEFormula τ) :
    transBullet enum π (.op idx args) = .box (.diaI (h ▸ ModalFormula.dia idx
      (fun j ↦ transSort enum π ((τ.dist idx).argSort j) (args j)) : ModalFormula τ .one)) := by
  change (opPair (ModalFormula.dia idx _)).1 = _
  rw [(opPair_eq_one h _).1, transPair_op_args_eq]
@[simp] lemma transCirc_op_one (idx : Fin τ.numOps) (h : (τ.dist idx).outSort = .one)
    (args : Fin (τ.dist idx).arity → NLEFormula τ) :
    transCirc enum π (.op idx args) = .box (.neg (transBullet enum π (.op idx args))) :=
  (opPair_eq_one h _).2
@[simp] lemma transCirc_op_partial (idx : Fin τ.numOps) (h : (τ.dist idx).outSort = .partial_)
    (args : Fin (τ.dist idx).arity → NLEFormula τ) :
    transCirc enum π (.op idx args) = .box (.diaI (h ▸ ModalFormula.dia idx
      (fun j ↦ transSort enum π ((τ.dist idx).argSort j) (args j)) :
        ModalFormula τ .partial_)) := by
  change (opPair (ModalFormula.dia idx _)).2 = _
  rw [(opPair_eq_partial h _).1, transPair_op_args_eq]
@[simp] lemma transBullet_op_partial (idx : Fin τ.numOps) (h : (τ.dist idx).outSort = .partial_)
    (args : Fin (τ.dist idx).arity → NLEFormula τ) :
    transBullet enum π (.op idx args) = .box (.neg (transCirc enum π (.op idx args))) :=
  (opPair_eq_partial h _).2

/-! ### Theorem 3.2: Properties of the Modal Translation -/

/-- The Galois-stable NLE model `𝔑_π` on `M.frame` induced by `M`, `enum`, and `π`, with variable
valuation `V_π(p_i) = ⊞ (|enum (π i)|)_M` (Theorem 3.2). -/
abbrev SortedModel.toNLEModel (M : SortedModel.{u} τ) : NLEModel.{u} τ where
  frame := M.frame
  val i := M.frame.toPolarity.bboxI (M.interpPartial (enum (π i)))
  val_stable _ := M.frame.toPolarity.isStable_bboxI _

private lemma interpOne_cast {M : SortedModel.{u} τ} {s : Sort2} (h : s = .one)
    (d : ModalFormula τ s) : M.interpOne (h ▸ d : ModalFormula τ .one) =
      (h ▸ M.interpSort d : Set (M.frame.carrier .one)) := by
  subst h; exact (M.interpSort_one d).symm

private lemma interpPartial_cast {M : SortedModel.{u} τ} {s : Sort2} (h : s = .partial_)
    (d : ModalFormula τ s) : M.interpPartial (h ▸ d : ModalFormula τ .partial_) =
      (h ▸ M.interpSort d : Set (M.frame.carrier .partial_)) := by
  subst h; exact (M.interpSort_partial d).symm

private lemma properties_of_trans_core (M : SortedModel.{u} τ) (φ : NLEFormula τ) :
    (M.toNLEModel enum π).interp φ = M.interpOne (transBullet enum π φ) ∧
      (M.toNLEModel enum π).coInterp φ = M.interpPartial (transCirc enum π φ) := by
  induction φ with
  | var i =>
    refine ⟨by simp only [NLEModel.interp_var, transBullet_var, SortedModel.interpOne_box], ?_⟩
    rw [NLEModel.coInterp_eq_rightPolar_interp, NLEModel.interp_var,
      M.frame.toPolarity.rightPolar_eq_boxI_compl, M.frame.toPolarity.compl_bboxI_eq_bdiaI_compl]
    simp only [transCirc_var, SortedModel.interpPartial_box, SortedModel.interpOne_diaI,
      SortedModel.interpPartial_neg]
  | top =>
    exact ⟨by simp only [NLEModel.interp_top, transBullet_top, SortedModel.interpOne_top],
      by simp only [NLEModel.coInterp_top, transCirc_top, SortedModel.interpPartial_box,
        SortedModel.interpOne_bot]⟩
  | bot =>
    exact ⟨by simp only [NLEModel.interp_bot, transBullet_bot, SortedModel.interpOne_box,
        SortedModel.interpPartial_bot],
      by simp only [NLEModel.coInterp_bot, transCirc_bot, SortedModel.interpPartial_top]⟩
  | and φ ψ ihφ ihψ =>
    refine ⟨by simp only [NLEModel.interp_and, transBullet_and, SortedModel.interpOne_and, ihφ.1,
      ihψ.1], ?_⟩
    have hc : ∀ χ : NLEFormula τ, ((M.toNLEModel enum π).interp χ)ᶜ =
        M.frame.toPolarity.bdiaI ((M.toNLEModel enum π).coInterp χ) := fun χ ↦ by
      rw [NLEModel.interp_eq_leftPolar_coInterp, M.frame.toPolarity.leftPolar_eq_bboxI_compl,
        M.frame.toPolarity.compl_bboxI_eq_bdiaI_compl, compl_compl]
    rw [NLEModel.coInterp_and, Set.compl_inter, hc φ, hc ψ, ihφ.2, ihψ.2]
    simp only [transCirc_and, SortedModel.interpPartial_box, SortedModel.interpOne_or,
      SortedModel.interpOne_diaI]
  | or φ ψ ihφ ihψ =>
    refine ⟨?_, by simp only [NLEModel.coInterp_or, transCirc_or, SortedModel.interpPartial_and,
      ihφ.2, ihψ.2]⟩
    have hc : ∀ χ : NLEFormula τ, ((M.toNLEModel enum π).coInterp χ)ᶜ =
        M.frame.toPolarity.diaI ((M.toNLEModel enum π).interp χ) := fun χ ↦ by
      rw [NLEModel.coInterp_eq_rightPolar_interp, M.frame.toPolarity.rightPolar_eq_boxI_compl,
        M.frame.toPolarity.compl_boxI_eq_diaI_compl, compl_compl]
    rw [NLEModel.interp_or, Set.compl_inter, hc φ, hc ψ, ihφ.1, ihψ.1]
    simp only [transBullet_or, SortedModel.interpOne_box, SortedModel.interpPartial_or,
      SortedModel.interpPartial_diaI]
  | op idx args ih =>
    have hargs : (fun j ↦ (M.toNLEModel enum π).interpSort (args j)) =
        fun j ↦ M.interpSort (transSort enum π ((τ.dist idx).argSort j) (args j)) := by
      funext j; cases (τ.dist idx).argSort j
      · simpa only [NLEModel.interpSort_one, transSort_one, SortedModel.interpSort_one]
          using (ih j).1
      · simpa only [NLEModel.interpSort_partial, transSort_partial, SortedModel.interpSort_partial]
          using (ih j).2
    have himg : M.frame.imageOp idx (fun j ↦ (M.toNLEModel enum π).interpSort (args j)) =
        M.interpSort (.dia idx fun j ↦ transSort enum π ((τ.dist idx).argSort j) (args j)) := by
      rw [SortedModel.interpSort_dia, hargs]
    cases hout : (τ.dist idx).outSort with
    | one =>
      have h1 : (M.toNLEModel enum π).interp (.op idx args) =
          M.interpOne (transBullet enum π (.op idx args)) := by
        rw [NLEModel.interp_op_one _ idx hout args, himg, ← interpOne_cast hout,
          transBullet_op_one enum π idx hout args]
        simp only [SortedModel.interpOne_box, SortedModel.interpPartial_diaI]
      refine ⟨h1, ?_⟩
      rw [NLEModel.coInterp_eq_rightPolar_interp, M.frame.toPolarity.rightPolar_eq_boxI_compl, h1,
        transCirc_op_one enum π idx hout args]
      simp only [SortedModel.interpPartial_box, SortedModel.interpOne_neg]
    | partial_ =>
      have h2 : (M.toNLEModel enum π).coInterp (.op idx args) =
          M.interpPartial (transCirc enum π (.op idx args)) := by
        rw [NLEModel.coInterp_op_partial _ idx hout args, himg, ← interpPartial_cast hout,
          transCirc_op_partial enum π idx hout args]
        simp only [SortedModel.interpPartial_box, SortedModel.interpOne_diaI]
      refine ⟨?_, h2⟩
      rw [NLEModel.interp_eq_leftPolar_coInterp, M.frame.toPolarity.leftPolar_eq_bboxI_compl, h2,
        transBullet_op_partial enum π idx hout args]
      simp only [SortedModel.interpOne_box, SortedModel.interpPartial_neg]

/-- Theorem 3.2, Claim 1: sort-`1` interpretation identities. -/
theorem properties_of_trans_one (M : SortedModel.{u} τ) (φ : NLEFormula τ) :
    (M.toNLEModel enum π).interp φ = M.interpOne (transBullet enum π φ) ∧
      (M.toNLEModel enum π).interp φ = M.interpOne (.box (.neg (transCirc enum π φ))) ∧
      (M.toNLEModel enum π).interp φ = M.interpOne (.box (.diaI (transBullet enum π φ))) := by
  have ⟨h1, h2⟩ := properties_of_trans_core enum π M φ
  refine ⟨h1, ?_, ?_⟩
  · rw [NLEModel.interp_eq_leftPolar_coInterp, M.frame.toPolarity.leftPolar_eq_bboxI_compl, h2]
    simp only [SortedModel.interpOne_box, SortedModel.interpPartial_neg]
  · rw [← Polarity.isStable_iff.mp ((M.toNLEModel enum π).isStable_interp φ),
      M.frame.toPolarity.leftPolar_rightPolar_eq_bboxI_diaI, h1]
    simp only [SortedModel.interpOne_box, SortedModel.interpPartial_diaI]

/-- Theorem 3.2, Claim 2: sort-`∂` co-interpretation identities. -/
theorem properties_of_trans_partial (M : SortedModel.{u} τ) (φ : NLEFormula τ) :
    (M.toNLEModel enum π).coInterp φ = M.interpPartial (transCirc enum π φ) ∧
      (M.toNLEModel enum π).coInterp φ = M.interpPartial (.box (.neg (transBullet enum π φ))) ∧
      (M.toNLEModel enum π).coInterp φ = M.interpPartial (.box (.diaI (transCirc enum π φ))) := by
  have ⟨h1, h2⟩ := properties_of_trans_core enum π M φ
  refine ⟨h2, ?_, ?_⟩
  · rw [NLEModel.coInterp_eq_rightPolar_interp, M.frame.toPolarity.rightPolar_eq_boxI_compl, h1]
    simp only [SortedModel.interpPartial_box, SortedModel.interpOne_neg]
  · rw [← Polarity.isCoStable_iff.mp ((M.toNLEModel enum π).isCoStable_coInterp φ),
      M.frame.toPolarity.rightPolar_leftPolar_eq_boxI_bdiaI, h2]
    simp only [SortedModel.interpPartial_box, SortedModel.interpOne_diaI]

/-- Theorem 3.2, Claim 3: full abstraction for consequence. -/
theorem properties_of_trans_conseq (M : SortedModel.{u} τ) (φ ψ : NLEFormula τ) :
    ((M.toNLEModel enum π).interp φ ⊆ (M.toNLEModel enum π).interp ψ ↔
        M.interpOne (transBullet enum π φ) ⊆ M.interpOne (transBullet enum π ψ)) ∧
      (M.interpOne (transBullet enum π φ) ⊆ M.interpOne (transBullet enum π ψ) ↔
        M.interpPartial (transCirc enum π ψ) ⊆ M.interpPartial (transCirc enum π φ)) := by
  have ⟨h1φ, h2φ⟩ := properties_of_trans_core enum π M φ
  have ⟨h1ψ, h2ψ⟩ := properties_of_trans_core enum π M ψ
  rw [← h1φ, ← h1ψ, ← h2φ, ← h2ψ]
  refine ⟨Iff.rfl, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · rw [NLEModel.coInterp_eq_rightPolar_interp, NLEModel.coInterp_eq_rightPolar_interp]
    exact M.frame.toPolarity.rightPolar_anti h
  · rw [NLEModel.interp_eq_leftPolar_coInterp, NLEModel.interp_eq_leftPolar_coInterp]
    exact M.frame.toPolarity.leftPolar_anti h

/-- Combined Theorem 3.2: Claims 1, 2, and 3. -/
theorem properties_of_trans (M : SortedModel.{u} τ) (φ ψ : NLEFormula τ) :
    ((M.toNLEModel enum π).interp φ = M.interpOne (transBullet enum π φ) ∧
      (M.toNLEModel enum π).interp φ = M.interpOne (.box (.neg (transCirc enum π φ))) ∧
      (M.toNLEModel enum π).interp φ = M.interpOne (.box (.diaI (transBullet enum π φ)))) ∧
    ((M.toNLEModel enum π).coInterp φ = M.interpPartial (transCirc enum π φ) ∧
      (M.toNLEModel enum π).coInterp φ = M.interpPartial (.box (.neg (transBullet enum π φ))) ∧
      (M.toNLEModel enum π).coInterp φ = M.interpPartial (.box (.diaI (transCirc enum π φ)))) ∧
    (((M.toNLEModel enum π).interp φ ⊆ (M.toNLEModel enum π).interp ψ ↔
        M.interpOne (transBullet enum π φ) ⊆ M.interpOne (transBullet enum π ψ)) ∧
      (M.interpOne (transBullet enum π φ) ⊆ M.interpOne (transBullet enum π ψ) ↔
        M.interpPartial (transCirc enum π ψ) ⊆ M.interpPartial (transCirc enum π φ))) :=
  ⟨properties_of_trans_one enum π M φ, properties_of_trans_partial enum π M φ,
    properties_of_trans_conseq enum π M φ ψ⟩

end Translation

/-! ### Corollary 3.3 and Remark 3.4: Modal Characterization of (Co)Stable Fragments -/

namespace ModalFormula

/-- A sort-`1` modal formula `α` is *stable* (Remark 3.4) if `α ≡ ⊞ ◇ α`. -/
def IsStableModal {τ : SimilarityType} (α : ModalFormula τ .one) : Prop :=
  SemEquiv.{u} α (.box (.diaI α))
lemma isStableModal_def {τ : SimilarityType} (α : ModalFormula τ .one) :
    IsStableModal.{u} α = SemEquiv.{u} α (.box (.diaI α)) := by rfl
@[simp] lemma isStableModal_iff {τ : SimilarityType} {α : ModalFormula τ .one} :
    IsStableModal.{u} α ↔ SemEquiv.{u} α (.box (.diaI α)) := by rfl

/-- A sort-`∂` modal formula `β` is *co-stable* (Remark 3.4) if `β ≡ □ ◆ β`. -/
def IsCoStableModal {τ : SimilarityType} (β : ModalFormula τ .partial_) : Prop :=
  SemEquiv.{u} β (.box (.diaI β))
lemma isCoStableModal_def {τ : SimilarityType} (β : ModalFormula τ .partial_) :
    IsCoStableModal.{u} β = SemEquiv.{u} β (.box (.diaI β)) := by rfl
@[simp] lemma isCoStableModal_iff {τ : SimilarityType} {β : ModalFormula τ .partial_} :
    IsCoStableModal.{u} β ↔ SemEquiv.{u} β (.box (.diaI β)) := by rfl

end ModalFormula

/-- Every translated formula `T^•_π(φ)` lies in the stable fragment (Remark 3.4). -/
theorem isStableModal_transBullet {τ : SimilarityType}
    (enum : ℕ → ModalFormula τ .partial_) (π : Equiv.Perm ℕ) (φ : NLEFormula τ) :
    ModalFormula.IsStableModal.{u} (transBullet enum π φ) :=
  ModalFormula.semEquiv_iff_interpOne_eq.mpr fun M ↦
    let ⟨h1, _, h3⟩ := properties_of_trans_one enum π M φ; h1.symm.trans h3

/-- Every co-translated formula `T^∘_π(φ)` lies in the co-stable fragment (Remark 3.4). -/
theorem isCoStableModal_transCirc {τ : SimilarityType}
    (enum : ℕ → ModalFormula τ .partial_) (π : Equiv.Perm ℕ) (φ : NLEFormula τ) :
    ModalFormula.IsCoStableModal.{u} (transCirc enum π φ) :=
  ModalFormula.semEquiv_iff_interpPartial_eq.mpr fun M ↦
    let ⟨h1, _, h3⟩ := properties_of_trans_partial enum π M φ; h1.symm.trans h3

/-- Corollary 3.3, sort `1`: `α` is equivalent to `T^•_π(φ)` for
some `π, φ` iff `α ≡ ⊞ β` for some `β` iff `α` is stable (`α ≡ ⊞ ◇ α`). -/
theorem modal_characterization_one {τ : SimilarityType} {enum : ℕ → ModalFormula τ .partial_}
    (henum : Function.Surjective enum) (α : ModalFormula τ .one) :
    ((∃ (π : Equiv.Perm ℕ) (φ : NLEFormula τ),
        ModalFormula.SemEquiv.{u} α (transBullet enum π φ)) ↔
      (∃ β : ModalFormula τ .partial_, ModalFormula.SemEquiv.{u} α (.box β))) ∧
    ((∃ β : ModalFormula τ .partial_, ModalFormula.SemEquiv.{u} α (.box β)) ↔
      ModalFormula.IsStableModal.{u} α) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨π, φ, h⟩
    exact ⟨.diaI (transBullet enum π φ),
      h.trans (ModalFormula.isStableModal_iff.mp (isStableModal_transBullet enum π φ))⟩
  · rintro ⟨β, h⟩; rcases henum β with ⟨k, hk⟩
    refine ⟨1, .var k, ?_⟩; simpa only [transBullet_var, Equiv.Perm.one_apply, hk] using h
  · rintro ⟨β, h⟩
    exact ModalFormula.isStableModal_iff.mpr
      ((h.trans (ModalFormula.semEquiv_box_diaI_box_one β)).trans (h.symm.diaI.box))
  · intro h; exact ⟨.diaI α, ModalFormula.isStableModal_iff.mp h⟩

/-- Corollary 3.3, sort `∂`: `β` is equivalent to `T^∘_π(φ)` for
some `π, φ` iff `β ≡ □ α` for some `α` iff `β` is co-stable (`β ≡ □ ◆ β`). -/
theorem modal_characterization_partial {τ : SimilarityType} {enum : ℕ → ModalFormula τ .partial_}
    (henum : Function.Surjective enum) (β : ModalFormula τ .partial_) :
    ((∃ (π : Equiv.Perm ℕ) (φ : NLEFormula τ),
        ModalFormula.SemEquiv.{u} β (transCirc enum π φ)) ↔
      (∃ α : ModalFormula τ .one, ModalFormula.SemEquiv.{u} β (.box α))) ∧
    ((∃ α : ModalFormula τ .one, ModalFormula.SemEquiv.{u} β (.box α)) ↔
      ModalFormula.IsCoStableModal.{u} β) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨π, φ, h⟩
    exact ⟨.diaI (transCirc enum π φ),
      h.trans (ModalFormula.isCoStableModal_iff.mp (isCoStableModal_transCirc enum π φ))⟩
  · rintro ⟨α, h⟩; rcases henum (.neg (.box α)) with ⟨k, hk⟩
    refine ⟨1, .var k, ?_⟩
    have hstep : ModalFormula.SemEquiv.{u} (.box (s := .partial_) α)
        (transCirc enum 1 (.var k)) := by
      rw [transCirc_var, Equiv.Perm.one_apply, hk]
      exact (ModalFormula.semEquiv_box_diaI_box_partial α).trans
        (ModalFormula.SemEquiv.box (s := .partial_)
          (ModalFormula.SemEquiv.diaI (s := .one)
            (ModalFormula.semEquiv_neg_neg (.box (s := .partial_) α)).symm))
    exact h.trans hstep
  · rintro ⟨α, h⟩
    exact ModalFormula.isCoStableModal_iff.mpr
      ((h.trans (ModalFormula.semEquiv_box_diaI_box_partial α)).trans (h.symm.diaI.box))
  · intro h; exact ⟨.diaI β, ModalFormula.isCoStableModal_iff.mp h⟩

/-- Direct form of Corollary 3.3 at sort `1`: `α` is equivalent to some `T^•_π(φ)` iff stable. -/
theorem modal_characterization_one_iff_isStableModal {τ : SimilarityType}
    {enum : ℕ → ModalFormula τ .partial_} (henum : Function.Surjective enum)
    (α : ModalFormula τ .one) :
    (∃ (π : Equiv.Perm ℕ) (φ : NLEFormula τ),
        ModalFormula.SemEquiv.{u} α (transBullet enum π φ)) ↔
      ModalFormula.IsStableModal.{u} α :=
  (modal_characterization_one henum α).1.trans (modal_characterization_one henum α).2

/-- Direct form of Corollary 3.3 at sort `∂`: `β` is equivalent to some `T^∘_π(φ)` iff co-stable. -/
theorem modal_characterization_partial_iff_isCoStableModal {τ : SimilarityType}
    {enum : ℕ → ModalFormula τ .partial_} (henum : Function.Surjective enum)
    (β : ModalFormula τ .partial_) :
    (∃ (π : Equiv.Perm ℕ) (φ : NLEFormula τ),
        ModalFormula.SemEquiv.{u} β (transCirc enum π φ)) ↔
      ModalFormula.IsCoStableModal.{u} β :=
  (modal_characterization_partial henum β).1.trans (modal_characterization_partial henum β).2

end Papers.arxiv_2001_00232
