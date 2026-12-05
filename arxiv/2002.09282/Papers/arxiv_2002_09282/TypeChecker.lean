module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Chen, "Homotopy Type Theory in
   Isabelle", arXiv:2002.09282, https://arxiv.org/abs/2002.09282. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09282.ObjectLogic

/-!
# Bidirectional Type Checking and Conversion

Formalizes Section 4 (`sec:typechecking`, `main.tex:295-313`) of Joshua Chen,
*Homotopy Type Theory in Isabelle* (`arXiv:2002.09282`): syntax-directed bidirectional type
checking and inference on rigid terms with weak-head normalization and the conversion rule
`⋀ a A A'. a : A ⟹ A ≡ A' ⟹ a : A'` (`main.tex:308`).

## Main definitions

* `Papers.arxiv_2002_09282.HeadSym`, `Term.headSym`: unique head symbols of rigid object-logic
  terms (`main.tex:302-303`).
* `Papers.arxiv_2002_09282.whnf`, `convCheck`: executable weak-head normalization and
  structural definitional-equality checker (`main.tex:307-310`).
* `Papers.arxiv_2002_09282.typeInfer`, `typeCheck`: executable bidirectional type inference
  and checking algorithm (`main.tex:297-313`).

## Main results

* `isRigid_imp_headSym_isSome`: every rigid term has a unique head symbol (`main.tex:302-303`).
* `whnf_conv`, `convCheck_sound`: soundness of normalization and conversion checking with respect
  to `Conv`.
* `typeInfer_sound`, `typeCheck_sound`: unconditional soundness of bidirectional type inference
  and checking with respect to `Derives` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2002_09282

/-! ### Unique Head Symbols for Rigid Terms (`main.tex:302-303`) -/

/-- Head constant symbols of the Isabelle/HoTT object logic (`main.tex:302-303`). -/
inductive HeadSym : Type where
  /-- Universe former `U`. -/
  | univ : HeadSym
  /-- Dependent product former `Pi`. -/
  | pi : HeadSym
  /-- Lambda abstraction `lam`. -/
  | lam : HeadSym
  /-- Function application `app`. -/
  | app : HeadSym
  /-- Dependent sum former `Sig`. -/
  | sig : HeadSym
  /-- Dependent pair constructor `pair`. -/
  | pair : HeadSym
  /-- Dependent sum eliminator `SigInd`. -/
  | sigInd : HeadSym
  /-- Identity type former `Id`. -/
  | idTy : HeadSym
  /-- Reflexivity constructor `refl`. -/
  | refl : HeadSym
  /-- Path induction eliminator `IdInd`. -/
  | idInd : HeadSym
  deriving DecidableEq, Repr

/-- Unique head symbol of a term (returns `none` on variables and schematic metavariables,
`main.tex:302-303`). -/
@[expose] public def Term.headSym : Term → Option HeadSym
  | .univ _ => some .univ
  | .pi _ _ => some .pi
  | .lam _ _ => some .lam
  | .app _ _ => some .app
  | .sig _ _ => some .sig
  | .pair _ _ => some .pair
  | .sigInd _ _ _ _ _ => some .sigInd
  | .idTy _ _ _ => some .idTy
  | .refl _ _ => some .refl
  | .idInd _ _ _ _ _ _ => some .idInd
  | _ => none

/-- Every rigid term (`Term.isRigid t = true`) carries a unique head symbol (`main.tex:302-303`). -/
theorem isRigid_imp_headSym_isSome {t : Term} (hr : t.isRigid = true) :
    t.headSym.isSome = true := by
  cases t <;> simp [Term.headSym] at hr ⊢

/-! ### Computable Local Closure and Fresh Variable Allocation -/

/-- Executable Boolean decision procedure for `Term.lcAt k t`. -/
@[expose] public def lcAtBool (k : ℕ) : Term → Bool
  | .bvar n => decide (n < k)
  | .fvar _ => true
  | .metaVar _ => true
  | .univ _ => true
  | .pi A B => lcAtBool k A && lcAtBool (k + 1) B
  | .lam A b => lcAtBool k A && lcAtBool (k + 1) b
  | .app f a => lcAtBool k f && lcAtBool k a
  | .sig A B => lcAtBool k A && lcAtBool (k + 1) B
  | .pair a b => lcAtBool k a && lcAtBool k b
  | .sigInd A B C f p =>
      lcAtBool k A && lcAtBool (k + 1) B && lcAtBool (k + 1) C &&
        lcAtBool (k + 2) f && lcAtBool k p
  | .idTy A a b => lcAtBool k A && lcAtBool k a && lcAtBool k b
  | .refl A a => lcAtBool k A && lcAtBool k a
  | .idInd A C d a b p =>
      lcAtBool k A && lcAtBool (k + 3) C && lcAtBool (k + 1) d &&
        lcAtBool k a && lcAtBool k b && lcAtBool k p

/-- `lcAtBool k t = true` holds if and only if `Term.lcAt k t` holds. -/
theorem lcAtBool_eq_true_iff (k : ℕ) (t : Term) : lcAtBool k t = true ↔ Term.lcAt k t := by
  induction t generalizing k with
  | bvar n => simp [lcAtBool]
  | fvar _ | metaVar _ | univ _ => simp [lcAtBool]
  | pi A B ihA ihB => simp [lcAtBool, ihA, ihB]
  | lam A b ihA ihb => simp [lcAtBool, ihA, ihb]
  | app f a ihf iha => simp [lcAtBool, ihf, iha]
  | sig A B ihA ihB => simp [lcAtBool, ihA, ihB]
  | pair a b iha ihb => simp [lcAtBool, iha, ihb]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      simp [lcAtBool, ihA, ihB, ihC, ihf, ihp, and_assoc]
  | idTy A a b ihA iha ihb => simp [lcAtBool, ihA, iha, ihb, and_assoc]
  | refl A a ihA iha => simp [lcAtBool, ihA, iha]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      simp [lcAtBool, ihA, ihC, ihd, iha, ihb, ihp, and_assoc]

/-- Strict upper bound on all free variable names occurring in a term. -/
@[expose] public def maxFreeVar : Term → ℕ
  | .bvar _ => 0
  | .fvar x => x + 1
  | .metaVar _ => 0
  | .univ _ => 0
  | .pi A B => Nat.max (maxFreeVar A) (maxFreeVar B)
  | .lam A b => Nat.max (maxFreeVar A) (maxFreeVar b)
  | .app f a => Nat.max (maxFreeVar f) (maxFreeVar a)
  | .sig A B => Nat.max (maxFreeVar A) (maxFreeVar B)
  | .pair a b => Nat.max (maxFreeVar a) (maxFreeVar b)
  | .sigInd A B C f p =>
      Nat.max (maxFreeVar A) (Nat.max (maxFreeVar B)
        (Nat.max (maxFreeVar C) (Nat.max (maxFreeVar f) (maxFreeVar p))))
  | .idTy A a b => Nat.max (maxFreeVar A) (Nat.max (maxFreeVar a) (maxFreeVar b))
  | .refl A a => Nat.max (maxFreeVar A) (maxFreeVar a)
  | .idInd A C d a b p =>
      Nat.max (maxFreeVar A) (Nat.max (maxFreeVar C) (Nat.max (maxFreeVar d)
        (Nat.max (maxFreeVar a) (Nat.max (maxFreeVar b) (maxFreeVar p)))))

/-- Strict upper bound on all free variable names declared or occurring in a context. -/
@[expose] public def ctxMaxVar : Ctx → ℕ
  | [] => 0
  | (x, A) :: Γ => Nat.max (x + 1) (Nat.max (maxFreeVar A) (ctxMaxVar Γ))

/-- Every variable `y ≥ maxFreeVar t` is fresh in `t`. -/
theorem not_mem_freeVars_of_maxFreeVar_le {t : Term} {y : ℕ} (hy : maxFreeVar t ≤ y) :
    y ∉ t.freeVars := by
  induction t with
  | bvar _ | metaVar _ | univ _ => simp
  | fvar x =>
      simp only [maxFreeVar] at hy
      have hne : y ≠ x := by omega
      simp [hne]
  | pi A B ihA ihB | lam A B ihA ihB | app A B ihA ihB | sig A B ihA ihB
  | pair A B ihA ihB | refl A B ihA ihB =>
      simp only [maxFreeVar, Nat.max_le] at hy
      simp [ihA hy.1, ihB hy.2]
  | sigInd A B C f p ihA ihB ihC ihf ihp =>
      simp only [maxFreeVar, Nat.max_le] at hy
      simp [ihA hy.1, ihB hy.2.1, ihC hy.2.2.1, ihf hy.2.2.2.1, ihp hy.2.2.2.2]
  | idTy A a b ihA iha ihb =>
      simp only [maxFreeVar, Nat.max_le] at hy
      simp [ihA hy.1, iha hy.2.1, ihb hy.2.2]
  | idInd A C d a b p ihA ihC ihd iha ihb ihp =>
      simp only [maxFreeVar, Nat.max_le] at hy
      simp [ihA hy.1, ihC hy.2.1, ihd hy.2.2.1, iha hy.2.2.2.1, ihb hy.2.2.2.2.1,
        ihp hy.2.2.2.2.2]

/-- Every variable `y ≥ ctxMaxVar Γ` is fresh in `ctxFreeVars Γ`. -/
theorem not_mem_ctxFreeVars_of_ctxMaxVar_le {Γ : Ctx} {y : ℕ} (hy : ctxMaxVar Γ ≤ y) :
    y ∉ ctxFreeVars Γ := by
  induction Γ with
  | nil => simp
  | cons p Γ ih =>
      rcases p with ⟨x, A⟩
      simp only [ctxMaxVar, Nat.max_le] at hy
      simp only [ctxFreeVars_cons, Finset.mem_insert, Finset.mem_union, not_or]
      exact ⟨by omega, not_mem_freeVars_of_maxFreeVar_le hy.2.1, ih hy.2.2⟩

/-! ### Weak-Head Normalization and Conversion Checking (`main.tex:307-310`) -/

/-- Fuel-bounded weak-head normalization reducing capture-free locally closed
`Π`, `Σ`, and `Id` `β`-redexes. -/
@[expose] public def whnf : ℕ → Term → Term
  | 0, t => t
  | n + 1, .app f a =>
      match whnf n f with
      | .lam A b =>
          if lcAtBool 1 b && lcAtBool 0 a then whnf n (Term.open0 a b) else .app (.lam A b) a
      | f' => .app f' a
  | n + 1, .sigInd A B C f p =>
      match whnf n p with
      | .pair a b =>
          if lcAtBool 2 f && lcAtBool 0 a && lcAtBool 0 b then whnf n (Term.open2 a b f)
          else .sigInd A B C f (.pair a b)
      | p' => .sigInd A B C f p'
  | n + 1, .idInd A C d x y p =>
      match whnf n p with
      | .refl A' z =>
          if A' == A && x == y && z == x && lcAtBool 1 d && lcAtBool 0 z then
            whnf n (Term.open0 x d)
          else .idInd A C d x y (.refl A' z)
      | p' => .idInd A C d x y p'
  | _ + 1, t => t

/-- Weak-head normalization preserves judgmental equality `Conv`. -/
theorem whnf_conv (n : ℕ) (t : Term) : Conv t (whnf n t) := by
  induction n generalizing t with
  | zero => exact .refl t
  | succ n ih =>
      cases t with
      | bvar _ | fvar _ | metaVar _ | univ _ | pi _ _ | lam _ _ | sig _ _ | pair _ _
      | idTy _ _ _ | refl _ _ =>
          exact .refl _
      | app f a =>
          dsimp [whnf]
          have hf := ih f
          cases hwf : whnf n f with
          | lam A b =>
              rw [hwf] at hf
              by_cases hcond : (lcAtBool 1 b && lcAtBool 0 a) = true
              · simp only [hcond, ↓reduceIte]
                simp only [Bool.and_eq_true, lcAtBool_eq_true_iff] at hcond
                exact .trans (.congApp hf (.refl a))
                  (.trans (.betaPi A b a hcond.1 hcond.2) (ih _))
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                exact .congApp hf (.refl a)
          | _ =>
              rw [hwf] at hf
              exact .congApp hf (.refl a)
      | sigInd A B C f p =>
          dsimp [whnf]
          have hp := ih p
          cases hwp : whnf n p with
          | pair a b =>
              rw [hwp] at hp
              by_cases hcond : (lcAtBool 2 f && lcAtBool 0 a && lcAtBool 0 b) = true
              · simp only [hcond, ↓reduceIte]
                simp only [Bool.and_eq_true, lcAtBool_eq_true_iff] at hcond
                exact .trans (.congSigInd (.refl A) (.refl B) (.refl C) (.refl f) hp)
                  (.trans (.betaSig A B C f a b hcond.1.1 hcond.1.2 hcond.2) (ih _))
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                exact .congSigInd (.refl A) (.refl B) (.refl C) (.refl f) hp
          | _ =>
              rw [hwp] at hp
              exact .congSigInd (.refl A) (.refl B) (.refl C) (.refl f) hp
      | idInd A C d x y p =>
          dsimp [whnf]
          have hp := ih p
          cases hwp : whnf n p with
          | refl A' z =>
              rw [hwp] at hp
              by_cases hcond : (A' == A && x == y && z == x && lcAtBool 1 d && lcAtBool 0 z) = true
              · simp only [hcond, ↓reduceIte]
                simp only [Bool.and_eq_true, beq_iff_eq, lcAtBool_eq_true_iff] at hcond
                rcases hcond with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hd⟩, hz⟩
                exact .trans (.congIdInd (.refl A') (.refl C) (.refl d) (.refl z) (.refl z) hp)
                  (.trans (.betaId A' C d z hd hz) (ih _))
              · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
                exact .congIdInd (.refl A) (.refl C) (.refl d) (.refl x) (.refl y) hp
          | _ =>
              rw [hwp] at hp
              exact .congIdInd (.refl A) (.refl C) (.refl d) (.refl x) (.refl y) hp

/-- Executable conversion checker combining weak-head normalization and structural recursion
(`main.tex:307-310`). -/
@[expose] public def convCheck : ℕ → Term → Term → Bool
  | 0, a, b => a == b
  | n + 1, a, b =>
      let a' := whnf (n + 1) a
      let b' := whnf (n + 1) b
      if a' == b' then true
      else
        match a', b' with
        | .pi A₁ B₁, .pi A₂ B₂ => convCheck n A₁ A₂ && convCheck n B₁ B₂
        | .lam A₁ b₁, .lam A₂ b₂ => convCheck n A₁ A₂ && convCheck n b₁ b₂
        | .app f₁ a₁, .app f₂ a₂ => convCheck n f₁ f₂ && convCheck n a₁ a₂
        | .sig A₁ B₁, .sig A₂ B₂ => convCheck n A₁ A₂ && convCheck n B₁ B₂
        | .pair a₁ b₁, .pair a₂ b₂ => convCheck n a₁ a₂ && convCheck n b₁ b₂
        | .sigInd A₁ B₁ C₁ f₁ p₁, .sigInd A₂ B₂ C₂ f₂ p₂ =>
            convCheck n A₁ A₂ && convCheck n B₁ B₂ && convCheck n C₁ C₂ &&
              convCheck n f₁ f₂ && convCheck n p₁ p₂
        | .idTy A₁ x₁ y₁, .idTy A₂ x₂ y₂ =>
            convCheck n A₁ A₂ && convCheck n x₁ x₂ && convCheck n y₁ y₂
        | .refl A₁ a₁, .refl A₂ a₂ => convCheck n A₁ A₂ && convCheck n a₁ a₂
        | .idInd A₁ C₁ d₁ x₁ y₁ p₁, .idInd A₂ C₂ d₂ x₂ y₂ p₂ =>
            convCheck n A₁ A₂ && convCheck n C₁ C₂ && convCheck n d₁ d₂ &&
              convCheck n x₁ x₂ && convCheck n y₁ y₂ && convCheck n p₁ p₂
        | _, _ => false

/-- Soundness of `convCheck`: returning `true` implies `Conv a b`. -/
theorem convCheck_sound : ∀ {n : ℕ} {a b : Term}, convCheck n a b = true → Conv a b
  | 0, a, b, h => by
      have hab : a = b := beq_iff_eq.mp h
      subst hab; exact .refl a
  | n + 1, a, b, h => by
      dsimp only [convCheck] at h
      have ha : Conv a (whnf (n + 1) a) := whnf_conv (n + 1) a
      have hb : Conv (whnf (n + 1) b) b := .symm (whnf_conv (n + 1) b)
      by_cases heq : (whnf (n + 1) a == whnf (n + 1) b) = true
      · have hEq : whnf (n + 1) a = whnf (n + 1) b := beq_iff_eq.mp heq
        exact .trans ha (hEq ▸ hb)
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
        refine .trans ha (.trans ?_ hb)
        generalize whnf (n + 1) a = a' at h ⊢
        generalize whnf (n + 1) b = b' at h ⊢
        cases a' <;> cases b' <;> simp only [Bool.and_eq_true, Bool.false_eq_true] at h
        case pi.pi => exact .congPi (convCheck_sound h.1) (convCheck_sound h.2)
        case lam.lam => exact .congLam (convCheck_sound h.1) (convCheck_sound h.2)
        case app.app => exact .congApp (convCheck_sound h.1) (convCheck_sound h.2)
        case sig.sig => exact .congSig (convCheck_sound h.1) (convCheck_sound h.2)
        case pair.pair => exact .congPair (convCheck_sound h.1) (convCheck_sound h.2)
        case sigInd.sigInd =>
          exact .congSigInd (convCheck_sound h.1.1.1.1) (convCheck_sound h.1.1.1.2)
            (convCheck_sound h.1.1.2) (convCheck_sound h.1.2) (convCheck_sound h.2)
        case idTy.idTy =>
          exact .congIdTy (convCheck_sound h.1.1) (convCheck_sound h.1.2) (convCheck_sound h.2)
        case refl.refl => exact .congRefl (convCheck_sound h.1) (convCheck_sound h.2)
        case idInd.idInd =>
          exact .congIdInd (convCheck_sound h.1.1.1.1.1) (convCheck_sound h.1.1.1.1.2)
            (convCheck_sound h.1.1.1.2) (convCheck_sound h.1.1.2) (convCheck_sound h.1.2)
            (convCheck_sound h.2)

/-! ### Single-Fresh-Variable Admissibility Helpers -/

private theorem not_mem_ctxFreeVars_imp' {Γ : Ctx} {x : ℕ} (hx : x ∉ ctxFreeVars Γ) :
    ∀ p ∈ Γ, p.1 ≠ x ∧ x ∉ p.2.freeVars := by
  induction Γ with
  | nil => intro p hp; exact absurd hp (List.not_mem_nil)
  | cons q qs ih =>
      rcases q with ⟨y, A⟩
      simp only [ctxFreeVars_cons, Finset.mem_insert, Finset.mem_union, not_or] at hx
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨Ne.symm hx.1, hx.2.1⟩
      · exact ih hx.2.2 p hp

private theorem derives_rename_1 {Γ : Ctx} {x y : ℕ} {A t T : Term}
    (hxΓ : x ∉ ctxFreeVars Γ) (hxA : x ∉ A.freeVars) (hxt : x ∉ t.freeVars) (hxT : x ∉ T.freeVars)
    (hyx : y ≠ x) (hlcA : Term.LocallyClosed A)
    (hd : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) t) (Term.open0 (.fvar x) T)) :
    Derives ((y, A) :: Γ) (Term.open0 (.fvar y) t) (Term.open0 (.fvar y) T) := by
  have hvar : Derives ((y, A) :: Γ) (.fvar y) A := ⟨.var (List.mem_cons_self ..) hlcA⟩
  have hweak : Derives ((x, A) :: (y, A) :: Γ) (Term.open0 (.fvar x) t) (Term.open0 (.fvar x) T) :=
    hd.mono fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
  have hΓ' : ∀ p ∈ (y, A) :: Γ, p.1 ≠ x ∧ x ∉ p.2.freeVars := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨hyx, hxA⟩
    · exact not_mem_ctxFreeVars_imp' hxΓ p hp
  have hsub := Derives.subst_head hxA hΓ' hvar hweak
  rwa [Term.substFVar_openBVar_var (by trivial) hxt,
    Term.substFVar_openBVar_var (by trivial) hxT] at hsub

private theorem derives_family_cofinite {Γ : Ctx} {x : ℕ} {A B : Term} {i : Lvl}
    (hxΓ : x ∉ ctxFreeVars Γ) (hxA : x ∉ A.freeVars) (hxB : x ∉ B.freeVars)
    (hlcA : Term.LocallyClosed A)
    (hB : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) B) (.univ i)) :
    ∀ y, y ∉ ({x} : Finset ℕ) →
      Derives ((y, A) :: Γ) (Term.open0 (.fvar y) B) (.univ i) := by
  intro y hy
  have hne : y ≠ x := by simpa using hy
  have h := derives_rename_1 hxΓ hxA hxB (by simp) hne hlcA (T := .univ i) hB
  simpa using h

/-- Single-fresh-variable `Π`-formation rule. -/
theorem Derives.piForm_fresh {Γ : Ctx} {x : ℕ} {A B : Term} {i : Lvl}
    (hxΓ : x ∉ ctxFreeVars Γ) (hxA : x ∉ A.freeVars) (hxB : x ∉ B.freeVars)
    (hA : Derives Γ A (.univ i))
    (hB : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) B) (.univ i)) :
    Derives Γ (.pi A B) (.univ i) := by
  obtain ⟨dA⟩ := hA
  exact ⟨.piForm {x} dA fun y hy ↦
    Classical.choice (derives_family_cofinite hxΓ hxA hxB dA.lc.1 hB y hy)⟩

/-- Single-fresh-variable `Π`-introduction rule. -/
theorem Derives.piIntro_fresh {Γ : Ctx} {x : ℕ} {A b B : Term} {i : Lvl}
    (hxΓ : x ∉ ctxFreeVars Γ) (hxA : x ∉ A.freeVars) (hxb : x ∉ b.freeVars) (hxB : x ∉ B.freeVars)
    (hA : Derives Γ A (.univ i))
    (hb : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) b) (Term.open0 (.fvar x) B)) :
    Derives Γ (.lam A b) (.pi A B) := by
  obtain ⟨dA⟩ := hA
  have hlcA := dA.lc.1
  have hb' : ∀ y, y ∉ ({x} : Finset ℕ) →
      Derives ((y, A) :: Γ) (Term.open0 (.fvar y) b) (Term.open0 (.fvar y) B) := by
    intro y hy
    have hne : y ≠ x := by simpa using hy
    exact derives_rename_1 hxΓ hxA hxb hxB hne hlcA hb
  exact ⟨.piIntro {x} dA fun y hy ↦ Classical.choice (hb' y hy)⟩

/-- Single-fresh-variable `Σ`-formation rule. -/
theorem Derives.sigForm_fresh {Γ : Ctx} {x : ℕ} {A B : Term} {i : Lvl}
    (hxΓ : x ∉ ctxFreeVars Γ) (hxA : x ∉ A.freeVars) (hxB : x ∉ B.freeVars)
    (hA : Derives Γ A (.univ i))
    (hB : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) B) (.univ i)) :
    Derives Γ (.sig A B) (.univ i) := by
  obtain ⟨dA⟩ := hA
  exact ⟨.sigForm {x} dA fun y hy ↦
    Classical.choice (derives_family_cofinite hxΓ hxA hxB dA.lc.1 hB y hy)⟩

/-- Single-fresh-variable `Σ`-introduction rule. -/
theorem Derives.sigIntro_fresh {Γ : Ctx} {x : ℕ} {A B a b : Term} {i : Lvl}
    (hxΓ : x ∉ ctxFreeVars Γ) (hxA : x ∉ A.freeVars) (hxB : x ∉ B.freeVars)
    (hA : Derives Γ A (.univ i))
    (hB : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) B) (.univ i))
    (ha : Derives Γ a A) (hb : Derives Γ b (Term.open0 a B)) :
    Derives Γ (.pair a b) (.sig A B) := by
  obtain ⟨dA⟩ := hA
  obtain ⟨da⟩ := ha
  obtain ⟨db⟩ := hb
  exact ⟨.sigIntro {x} dA
    (fun y hy ↦ Classical.choice (derives_family_cofinite hxΓ hxA hxB dA.lc.1 hB y hy)) da db⟩

/-! ### Executable Bidirectional Type Inference and Checking (`main.tex:295-313`) -/

/-- Look up the first typing assignment for free variable `x` in context `Γ`. -/
@[expose] public def lookupCtx (x : ℕ) : Ctx → Option Term
  | [] => none
  | (y, A) :: Γ => if y == x then some A else lookupCtx x Γ

/-- Successful context lookup witnesses membership `(x, A) ∈ Γ`. -/
theorem mem_of_lookupCtx {x : ℕ} {Γ : Ctx} {A : Term} (h : lookupCtx x Γ = some A) :
    (x, A) ∈ Γ := by
  induction Γ with
  | nil => simp [lookupCtx] at h
  | cons p Γ ih =>
      rcases p with ⟨y, B⟩
      dsimp [lookupCtx] at h
      by_cases hyx : y = x
      · subst hyx
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact List.mem_cons_self ..
      · simp only [beq_iff_eq, hyx, ↓reduceIte] at h
        exact List.mem_cons_of_mem _ (ih h)

-- Mutual fuel-indexed bidirectional type inference (`typeInfer`) and checking (`typeCheck`)
-- implementing Isabelle/HoTT's syntax-directed checker with conversion (`main.tex:297-313`).
mutual
  /-- Infer the type of a rigid term or context variable `t` in context `Γ`. -/
  @[expose] public def typeInfer : ℕ → Ctx → Term → Option Term
    | 0, _, _ => none
    | _ + 1, Γ, .fvar x =>
        match lookupCtx x Γ with
        | some A => if lcAtBool 0 A then some A else none
        | none => none
    | _ + 1, _, .univ i => some (.univ (.succ i))
    | n + 1, Γ, .pi A B =>
        match typeInfer n Γ A with
        | some tA =>
            match whnf n tA with
            | .univ i =>
                let x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar B))
                match typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) B) with
                | some tB =>
                    match whnf n tB with
                    | .univ j => some (.univ (Lvl.max i j))
                    | _ => none
                | none => none
            | _ => none
        | none => none
    | n + 1, Γ, .lam A b =>
        match typeInfer n Γ A with
        | some tA =>
            match whnf n tA with
            | .univ _ =>
                let x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar b))
                match typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) b) with
                | some B_x => some (.pi A (Term.close0 x B_x))
                | none => none
            | _ => none
        | none => none
    | n + 1, Γ, .app f a =>
        match typeInfer n Γ f with
        | some tf =>
            match whnf n tf with
            | .pi A B =>
                match typeInfer n Γ A with
                | some tA =>
                    match whnf n tA with
                    | .univ _ =>
                        let x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar B))
                        match typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) B) with
                        | some tB =>
                            match whnf n tB with
                            | .univ _ =>
                                if typeCheck n Γ a A then some (Term.open0 a B) else none
                            | _ => none
                        | none => none
                    | _ => none
                | none => none
            | _ => none
        | none => none
    | n + 1, Γ, .sig A B =>
        match typeInfer n Γ A with
        | some tA =>
            match whnf n tA with
            | .univ i =>
                let x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar B))
                match typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) B) with
                | some tB =>
                    match whnf n tB with
                    | .univ j => some (.univ (Lvl.max i j))
                    | _ => none
                | none => none
            | _ => none
        | none => none
    | n + 1, Γ, .idTy A a b =>
        match typeInfer n Γ A with
        | some tA =>
            match whnf n tA with
            | .univ i =>
                if typeCheck n Γ a A && typeCheck n Γ b A then some (.univ i) else none
            | _ => none
        | none => none
    | n + 1, Γ, .refl A a =>
        match typeInfer n Γ A with
        | some tA =>
            match whnf n tA with
            | .univ _ =>
                if typeCheck n Γ a A then some (.idTy A a a) else none
            | _ => none
        | none => none
    | _ + 1, _, _ => none

  /-- Check whether term `t` has type `T` in context `Γ`, applying the conversion rule and
  universe cumulativity (`main.tex:199, 307-309`). -/
  @[expose] public def typeCheck : ℕ → Ctx → Term → Term → Bool
    | 0, _, _, _ => false
    | n + 1, Γ, .pair a b, T =>
        match whnf n T with
        | .sig A B =>
            match typeInfer n Γ A with
            | some tA =>
                match whnf n tA with
                | .univ _ =>
                    let x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar B))
                    match typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) B) with
                    | some tB =>
                        match whnf n tB with
                        | .univ _ =>
                            typeCheck n Γ a A && typeCheck n Γ b (Term.open0 a B) &&
                              match typeInfer n Γ (Term.open0 a B) with
                              | some tBa =>
                                  match whnf n tBa with
                                  | .univ _ => true
                                  | _ => false
                              | none => false
                        | _ => false
                    | none => false
                | _ => false
            | none => false
        | _ => false
    | n + 1, Γ, t, T =>
        match typeInfer n Γ t with
        | some T' =>
            if convCheck n T' T then true
            else
              match whnf n T', whnf n T with
              | .univ i, .univ j => decide (Lvl.lt i j)
              | _, _ => false
        | none => false
end

private theorem derives_univ_of_whnf {Γ : Ctx} {A tA : Term} {i : Lvl} {n : ℕ}
    (hA : Derives Γ A tA) (hw : whnf n tA = .univ i) : Derives Γ A (.univ i) := by
  obtain ⟨dA⟩ := hA
  have hconv : Conv tA (.univ i) := hw ▸ whnf_conv n tA
  exact ⟨.conv dA hconv (.univ Γ i)⟩

/-- Mutual soundness theorem for `typeInfer` and `typeCheck` (`main.tex:297-313`):
every accepted bidirectional inference/check judgment is genuinely derivable in
`IsabelleHoTTSystem`. -/
theorem typeInfer_typeCheck_sound (n : ℕ) :
    (∀ Γ t T, typeInfer n Γ t = some T → Derives Γ t T) ∧
    (∀ Γ t T i, typeCheck n Γ t T = true → Derives Γ T (.univ i) → Derives Γ t T) := by
  induction n with
  | zero =>
      exact ⟨fun _ _ _ h ↦ by simp [typeInfer] at h,
        fun _ _ _ _ h _ ↦ by simp [typeCheck] at h⟩
  | succ n ih =>
      rcases ih with ⟨ihInf, ihChk⟩
      have hFallback : ∀ (Γ : Ctx) (t T : Term) (i : Lvl),
          (match typeInfer n Γ t with
            | some T' =>
                if convCheck n T' T then true
                else
                  match whnf n T', whnf n T with
                  | .univ i₁, .univ i₂ => decide (Lvl.lt i₁ i₂)
                  | _, _ => false
            | none => false) = true →
          Derives Γ T (.univ i) → Derives Γ t T := by
        intro Γ t T i h hT
        cases hinf : typeInfer n Γ t with
        | none => simp [hinf] at h
        | some T' =>
            simp only [hinf] at h
            by_cases hcc : convCheck n T' T = true
            · obtain ⟨dt⟩ := ihInf Γ t T' hinf
              obtain ⟨dT⟩ := hT
              exact ⟨.conv dt (convCheck_sound hcc) dT⟩
            · simp only [hcc, Bool.false_eq_true, ↓reduceIte] at h
              cases hw1 : whnf n T' with
              | univ i₁ =>
                  simp only [hw1] at h
                  cases hw2 : whnf n T with
                  | univ i₂ =>
                      simp only [hw2] at h
                      have hlt : Lvl.lt i₁ i₂ := of_decide_eq_true h
                      obtain ⟨dt1⟩ := derives_univ_of_whnf (ihInf Γ t T' hinf) hw1
                      obtain ⟨dT⟩ := hT
                      have hconv2 : Conv (.univ i₂) T := .symm (hw2 ▸ whnf_conv n T)
                      exact ⟨.conv (.cumul hlt dt1) hconv2 dT⟩
                  | _ => simp [hw2] at h
              | _ => simp [hw1] at h
      refine ⟨?_, ?_⟩
      · intro Γ t T h
        cases t with
        | bvar _ | metaVar _ | pair _ _ | sigInd _ _ _ _ _ | idInd _ _ _ _ _ _ =>
            simp [typeInfer] at h
        | fvar x =>
            dsimp only [typeInfer] at h
            cases hlu : lookupCtx x Γ with
            | none => simp [hlu] at h
            | some A =>
                simp only [hlu] at h
                by_cases hlc : lcAtBool 0 A = true
                · simp only [hlc, ↓reduceIte, Option.some.injEq] at h
                  subst h
                  exact ⟨.var (mem_of_lookupCtx hlu) ((lcAtBool_eq_true_iff 0 A).mp hlc)⟩
                · simp [hlc] at h
        | univ i =>
            simp only [typeInfer, Option.some.injEq] at h
            subst h
            exact ⟨.univ Γ i⟩
        | pi A B =>
            dsimp only [typeInfer] at h
            cases hA : typeInfer n Γ A with
            | none => simp [hA] at h
            | some tA =>
                simp only [hA] at h
                cases hwA : whnf n tA with
                | univ i =>
                    simp only [hwA] at h
                    set x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar B))
                    cases hB : typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) B) with
                    | none => simp [hB] at h
                    | some tB =>
                        simp only [hB] at h
                        cases hwB : whnf n tB with
                        | univ j =>
                            simp only [hwB, Option.some.injEq] at h
                            subst h
                            have dA0 := derives_univ_of_whnf (ihInf Γ A tA hA) hwA
                            have dB0 := derives_univ_of_whnf (ihInf _ _ tB hB) hwB
                            obtain ⟨dA1⟩ := dA0
                            obtain ⟨dB1⟩ := dB0
                            have dA2 : Derives Γ A (.univ (Lvl.max i j)) :=
                              ⟨dA1.cumulOfEqOrLt (Lvl.left_eq_or_lt_max i j)⟩
                            have dB2 : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) B)
                                (.univ (Lvl.max i j)) :=
                              ⟨dB1.cumulOfEqOrLt (Lvl.right_eq_or_lt_max i j)⟩
                            have hxΓ : x ∉ ctxFreeVars Γ :=
                              not_mem_ctxFreeVars_of_ctxMaxVar_le (Nat.le_max_left _ _)
                            have hxA : x ∉ A.freeVars :=
                              not_mem_freeVars_of_maxFreeVar_le
                                ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
                            have hxB : x ∉ B.freeVars :=
                              not_mem_freeVars_of_maxFreeVar_le
                                ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
                            exact Derives.piForm_fresh hxΓ hxA hxB dA2 dB2
                        | _ => simp [hwB] at h
                | _ => simp [hwA] at h
        | lam A b =>
            dsimp only [typeInfer] at h
            cases hA : typeInfer n Γ A with
            | none => simp [hA] at h
            | some tA =>
                simp only [hA] at h
                cases hwA : whnf n tA with
                | univ i =>
                    simp only [hwA] at h
                    set x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar b))
                    cases hb : typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) b) with
                    | none => simp [hb] at h
                    | some Bx =>
                        simp only [hb, Option.some.injEq] at h
                        subst h
                        have dA := derives_univ_of_whnf (ihInf Γ A tA hA) hwA
                        have db := ihInf ((x, A) :: Γ) (Term.open0 (.fvar x) b) Bx hb
                        have hlcBx : Term.LocallyClosed Bx := db.lc.2
                        have hxΓ : x ∉ ctxFreeVars Γ :=
                          not_mem_ctxFreeVars_of_ctxMaxVar_le (Nat.le_max_left _ _)
                        have hxA : x ∉ A.freeVars :=
                          not_mem_freeVars_of_maxFreeVar_le
                            ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
                        have hxb : x ∉ b.freeVars :=
                          not_mem_freeVars_of_maxFreeVar_le
                            ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
                        have hxClose : x ∉ (Term.close0 x Bx).freeVars :=
                          Term.not_mem_freeVars_closeFVar 0 x Bx
                        have db' : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) b)
                            (Term.open0 (.fvar x) (Term.close0 x Bx)) := by
                          simpa only [Term.openBVar_closeFVar_self hlcBx] using db
                        exact Derives.piIntro_fresh hxΓ hxA hxb hxClose dA db'
                | _ => simp [hwA] at h
        | app f a =>
            dsimp only [typeInfer] at h
            cases hf : typeInfer n Γ f with
            | none => simp [hf] at h
            | some tf =>
                simp only [hf] at h
                cases hwf : whnf n tf with
                | pi A B =>
                    simp only [hwf] at h
                    cases hA : typeInfer n Γ A with
                    | none => simp [hA] at h
                    | some tA =>
                        simp only [hA] at h
                        cases hwA : whnf n tA with
                        | univ i =>
                            simp only [hwA] at h
                            set x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar B))
                            cases hB : typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) B) with
                            | none => simp [hB] at h
                            | some tB =>
                                simp only [hB] at h
                                cases hwB : whnf n tB with
                                | univ j =>
                                    simp only [hwB] at h
                                    by_cases hca : typeCheck n Γ a A = true
                                    · simp only [hca, ↓reduceIte, Option.some.injEq] at h
                                      subst h
                                      have dA0 := derives_univ_of_whnf (ihInf Γ A tA hA) hwA
                                      have dB0 := derives_univ_of_whnf (ihInf _ _ tB hB) hwB
                                      obtain ⟨dA1⟩ := dA0
                                      obtain ⟨dB1⟩ := dB0
                                      have dA2 : Derives Γ A (.univ (Lvl.max i j)) :=
                                        ⟨dA1.cumulOfEqOrLt (Lvl.left_eq_or_lt_max i j)⟩
                                      have dB2 : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) B)
                                          (.univ (Lvl.max i j)) :=
                                        ⟨dB1.cumulOfEqOrLt (Lvl.right_eq_or_lt_max i j)⟩
                                      have hxΓ : x ∉ ctxFreeVars Γ :=
                                        not_mem_ctxFreeVars_of_ctxMaxVar_le (Nat.le_max_left _ _)
                                      have hxA : x ∉ A.freeVars :=
                                        not_mem_freeVars_of_maxFreeVar_le
                                          ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
                                      have hxB : x ∉ B.freeVars :=
                                        not_mem_freeVars_of_maxFreeVar_le
                                          ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
                                      obtain ⟨dPi⟩ := Derives.piForm_fresh hxΓ hxA hxB dA2 dB2
                                      obtain ⟨df0⟩ := ihInf Γ f tf hf
                                      obtain ⟨da⟩ := ihChk Γ a A (Lvl.max i j) hca dA2
                                      have hconv : Conv tf (.pi A B) := hwf ▸ whnf_conv n tf
                                      exact ⟨.piElim (.conv df0 hconv dPi) da⟩
                                    · simp [hca] at h
                                | _ => simp [hwB] at h
                        | _ => simp [hwA] at h
                | _ => simp [hwf] at h
        | sig A B =>
            dsimp only [typeInfer] at h
            cases hA : typeInfer n Γ A with
            | none => simp [hA] at h
            | some tA =>
                simp only [hA] at h
                cases hwA : whnf n tA with
                | univ i =>
                    simp only [hwA] at h
                    set x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar B))
                    cases hB : typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) B) with
                    | none => simp [hB] at h
                    | some tB =>
                        simp only [hB] at h
                        cases hwB : whnf n tB with
                        | univ j =>
                            simp only [hwB, Option.some.injEq] at h
                            subst h
                            have dA0 := derives_univ_of_whnf (ihInf Γ A tA hA) hwA
                            have dB0 := derives_univ_of_whnf (ihInf _ _ tB hB) hwB
                            obtain ⟨dA1⟩ := dA0
                            obtain ⟨dB1⟩ := dB0
                            have dA2 : Derives Γ A (.univ (Lvl.max i j)) :=
                              ⟨dA1.cumulOfEqOrLt (Lvl.left_eq_or_lt_max i j)⟩
                            have dB2 : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) B)
                                (.univ (Lvl.max i j)) :=
                              ⟨dB1.cumulOfEqOrLt (Lvl.right_eq_or_lt_max i j)⟩
                            have hxΓ : x ∉ ctxFreeVars Γ :=
                              not_mem_ctxFreeVars_of_ctxMaxVar_le (Nat.le_max_left _ _)
                            have hxA : x ∉ A.freeVars :=
                              not_mem_freeVars_of_maxFreeVar_le
                                ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
                            have hxB : x ∉ B.freeVars :=
                              not_mem_freeVars_of_maxFreeVar_le
                                ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
                            exact Derives.sigForm_fresh hxΓ hxA hxB dA2 dB2
                        | _ => simp [hwB] at h
                | _ => simp [hwA] at h
        | idTy A a b =>
            dsimp only [typeInfer] at h
            cases hA : typeInfer n Γ A with
            | none => simp [hA] at h
            | some tA =>
                simp only [hA] at h
                cases hwA : whnf n tA with
                | univ i =>
                    simp only [hwA] at h
                    by_cases hcab : (typeCheck n Γ a A && typeCheck n Γ b A) = true
                    · simp only [hcab, ↓reduceIte, Option.some.injEq] at h
                      subst h
                      simp only [Bool.and_eq_true] at hcab
                      have dA := derives_univ_of_whnf (ihInf Γ A tA hA) hwA
                      obtain ⟨dA'⟩ := dA
                      obtain ⟨da⟩ := ihChk Γ a A i hcab.1 ⟨dA'⟩
                      obtain ⟨db⟩ := ihChk Γ b A i hcab.2 ⟨dA'⟩
                      exact ⟨.idForm dA' da db⟩
                    · simp [hcab] at h
                | _ => simp [hwA] at h
        | refl A a =>
            dsimp only [typeInfer] at h
            cases hA : typeInfer n Γ A with
            | none => simp [hA] at h
            | some tA =>
                simp only [hA] at h
                cases hwA : whnf n tA with
                | univ i =>
                    simp only [hwA] at h
                    by_cases hca : typeCheck n Γ a A = true
                    · simp only [hca, ↓reduceIte, Option.some.injEq] at h
                      subst h
                      have dA := derives_univ_of_whnf (ihInf Γ A tA hA) hwA
                      obtain ⟨dA'⟩ := dA
                      obtain ⟨da⟩ := ihChk Γ a A i hca ⟨dA'⟩
                      exact ⟨.idIntro dA' da⟩
                    · simp [hca] at h
                | _ => simp [hwA] at h
      · intro Γ t T i h hT
        cases t with
        | pair a b =>
            dsimp only [typeCheck] at h
            cases hwT : whnf n T with
            | sig A B =>
                simp only [hwT] at h
                cases hA : typeInfer n Γ A with
                | none => simp [hA] at h
                | some tA =>
                    simp only [hA] at h
                    cases hwA : whnf n tA with
                    | univ iA =>
                        simp only [hwA] at h
                        set x := Nat.max (ctxMaxVar Γ) (Nat.max (maxFreeVar A) (maxFreeVar B))
                        cases hB : typeInfer n ((x, A) :: Γ) (Term.open0 (.fvar x) B) with
                        | none => simp [hB] at h
                        | some tB =>
                            simp only [hB] at h
                            cases hwB : whnf n tB with
                            | univ jB =>
                                simp only [hwB, Bool.and_eq_true] at h
                                rcases h with ⟨⟨hca, hcb⟩, hBa⟩
                                cases hBinf : typeInfer n Γ (Term.open0 a B) with
                                | none => simp [hBinf] at hBa
                                | some tBa =>
                                    simp only [hBinf] at hBa
                                    cases hwBa : whnf n tBa with
                                    | univ kB =>
                                        have dA0 := derives_univ_of_whnf (ihInf Γ A tA hA) hwA
                                        have dB0 := derives_univ_of_whnf (ihInf _ _ tB hB) hwB
                                        have dBa := derives_univ_of_whnf (ihInf _ _ tBa hBinf) hwBa
                                        obtain ⟨dA1⟩ := dA0
                                        obtain ⟨dB1⟩ := dB0
                                        have dA2 : Derives Γ A (.univ (Lvl.max iA jB)) :=
                                          ⟨dA1.cumulOfEqOrLt (Lvl.left_eq_or_lt_max iA jB)⟩
                                        have dB2 : Derives ((x, A) :: Γ) (Term.open0 (.fvar x) B)
                                            (.univ (Lvl.max iA jB)) :=
                                          ⟨dB1.cumulOfEqOrLt (Lvl.right_eq_or_lt_max iA jB)⟩
                                        have hxΓ : x ∉ ctxFreeVars Γ :=
                                          not_mem_ctxFreeVars_of_ctxMaxVar_le (Nat.le_max_left _ _)
                                        have hxA : x ∉ A.freeVars :=
                                          not_mem_freeVars_of_maxFreeVar_le
                                            ((Nat.le_max_left _ _).trans (Nat.le_max_right _ _))
                                        have hxB : x ∉ B.freeVars :=
                                          not_mem_freeVars_of_maxFreeVar_le
                                            ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
                                        have da := ihChk Γ a A (Lvl.max iA jB) hca dA2
                                        have db := ihChk Γ b (Term.open0 a B) kB hcb dBa
                                        obtain ⟨dpair⟩ :=
                                          Derives.sigIntro_fresh hxΓ hxA hxB dA2 dB2 da db
                                        obtain ⟨dT⟩ := hT
                                        have hconv : Conv (.sig A B) T :=
                                          .symm (hwT ▸ whnf_conv n T)
                                        exact ⟨.conv dpair hconv dT⟩
                                    | _ => simp [hwBa] at hBa
                            | _ => simp [hwB] at h
                    | _ => simp [hwA] at h
            | _ => simp [hwT] at h
        | bvar _ | fvar _ | metaVar _ | univ _ | pi _ _ | lam _ _ | app _ _
        | sig _ _ | sigInd _ _ _ _ _ | idTy _ _ _ | refl _ _ | idInd _ _ _ _ _ _ =>
            exact hFallback Γ _ T i h hT

/-- Soundness of bidirectional type inference (`main.tex:301-310`). -/
theorem typeInfer_sound {n : ℕ} {Γ : Ctx} {t T : Term} (h : typeInfer n Γ t = some T) :
    Derives Γ t T :=
  (typeInfer_typeCheck_sound n).1 Γ t T h

/-- Soundness of bidirectional type checking with conversion (`main.tex:307-310`). -/
theorem typeCheck_sound {n : ℕ} {Γ : Ctx} {t T : Term} {i : Lvl}
    (h : typeCheck n Γ t T = true) (hT : Derives Γ T (.univ i)) : Derives Γ t T :=
  (typeInfer_typeCheck_sound n).2 Γ t T i h hT

/-- Executable verification: bidirectional type checking accepts the polymorphic identity
function `λ (A : U 0) (x : A). x` at type `Π (A : U 0) (x : A). A`. -/
theorem typeCheck_polyId_eq_true :
    typeCheck 10 []
      (.lam (.univ .zero) (.lam (.bvar 0) (.bvar 0)))
      (.pi (.univ .zero) (.pi (.bvar 0) (.bvar 1))) = true := by
  simp [typeCheck, typeInfer, lookupCtx, lcAtBool, whnf, convCheck, maxFreeVar, ctxMaxVar]

/-- Executable verification: bidirectional type checking accepts `λ (A : U 0) (x : A). refl A x`
at type `Π (A : U 0) (x : A). Id A x x`. -/
theorem typeCheck_polyRefl_eq_true :
    typeCheck 12 []
      (.lam (.univ .zero) (.lam (.bvar 0) (.refl (.bvar 1) (.bvar 0))))
      (.pi (.univ .zero) (.pi (.bvar 0) (.idTy (.bvar 1) (.bvar 0) (.bvar 0)))) = true := by
  simp [typeCheck, typeInfer, lookupCtx, lcAtBool, whnf, convCheck, maxFreeVar, ctxMaxVar]

/-- Executable verification: bidirectional checking mode verifies a dependent pair
`⟨U 0, λ (x : U 0). x⟩` against `Σ (A : U 1). Π (x : A). A` using universe cumulativity. -/
theorem typeCheck_depPair_eq_true :
    typeCheck 12 []
      (.pair (.univ .zero) (.lam (.univ .zero) (.bvar 0)))
      (.sig (.univ (.succ .zero)) (.pi (.bvar 0) (.bvar 1))) = true := by
  simp [typeCheck, typeInfer, lookupCtx, lcAtBool, whnf, convCheck, maxFreeVar, ctxMaxVar]

end Papers.arxiv_2002_09282
