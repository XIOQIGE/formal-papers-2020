module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom de Jong, Martín Hötzel Escardó, "Domain
   Theory in Constructive and Predicative Univalent Foundations", arXiv:2008.01422 (v4),
   https://arxiv.org/abs/2008.01422. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2008_01422.Foundations
public import Papers.arxiv_2008_01422.Basic
public import Papers.arxiv_2008_01422.Lifting
public import Papers.arxiv_2008_01422.Bilimit

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Scott's `D_∞` Model via Self-Exponentiation

This module formalizes Section 5.2 of Tom de Jong and Martín Hötzel Escardó, *Domain Theory in
Constructive and Predicative Univalent Foundations* (`arXiv:2008.01422v4`):

- The directed preorder `natDirectedPreorder` on `ℕ`.
- The general Scott self-exponentiation tower `scottTowerObj D₀` (`D_{n+1} = D_n^{D_n}`),
  pointedness `scottTowerPointed`, step embedding-projection pairs `scottStepEP`, transition
  embedding-projection pairs `scottTowerEP`, directed e-p system `scottSystem`, and bilimit
  `scottDInfty` starting from any pointed `D₀ : DCPO.{0, 1, 1}` without `TypePropExt`.
- Strictness of the step and transition projections (`scottStepProj_isStrict`,
  `scottTowerProj_isStrict`) and pointedness of `D_∞` (`scottDInfty_isPointed`).
- The cocone `epsPrime` / mediator `epsPrimeInfty : D_∞ → D_∞^{D_∞}`, cone `piPrime` / mediator
  `piPrimeInfty : D_∞^{D_∞} → D_∞`, their directed-supremum characterizations
  (`epsPrimeInfty_eq_sup`, `piPrimeInfty_eq_sup`), and proof that they are mutually inverse,
  yielding the isomorphism `scottDInfty_iso_selfExp : D_∞ ≃ D_∞^{D_∞}`.
- Nontriviality of `D_∞` whenever `D₀` is nontrivial (`scottDInfty_nontrivial`).
- Specialization to the paper's base dcpo `D₀ = ℒ_{U_0}(1_{U_0})` (`scottModel`) under
  `TypePropExt.{0}`, together with the unconditional constructive witness `propScottModel`
  built from `propDCPO` without `TypePropExt`.

All theorems and lemmas in this module are proved constructively under standard Lean axioms
without `Classical.choice` (`@[constructive_zf]`).

## Main declarations

* `natDirectedPreorder`: the directed preorder `(ℕ, ≤)` with `PLift`-valued order.
* `scottTowerObj`, `scottTowerPointed`, `scottStepEP`, `scottTowerEP`, `scottSystem`,
  `scottDInfty`: the self-exponentiation tower and its bilimit `D_∞`.
* `scottStepProj_isStrict`, `scottTowerProj_isStrict`, `scottDInfty_isPointed`: strictness of
  projections and pointedness of `D_∞`.
* `epsPrime`, `epsPrimeInfty`, `piPrime`, `piPrimeInfty`, `epsPrimeInfty_eq_sup`,
  `piPrimeInfty_eq_sup`, `piPrimeInfty_epsPrimeInfty`, `epsPrimeInfty_piPrimeInfty`,
  `scottDInfty_iso_selfExp`: the self-exponential isomorphism `D_∞ ≃ D_∞^{D_∞}`.
* `scottDInfty_nontrivial`: nontriviality of `D_∞` from any non-bottom element of `D₀`.
* `scottModel`, `scottModel_isPointed`, `scottModel_iso_selfExp`, `scottModel_nontrivial`:
  Scott's model built from `ℒ_{U_0}(1_{U_0})`.
* `propScottModel`, `propScottModel_isPointed`, `propScottModel_iso_selfExp`,
  `propScottModel_nontrivial`: unconditional intended-domain witness built from `propDCPO`.

## Source correspondence

`arxiv.tex` (`arXiv:2008.01422v4`):
- Section 5.2 (lines 1047–1103):
  `natDirectedPreorder`, `scottTowerObj`, `scottTowerPointed`, `scottStepEP`, `scottShiftEP`,
  `scottTowerEP`, `scottSystem`, `scottDInfty`.
- Section 5.2 (Lemma 38, lines 1105–1114): `scottStepProj_isStrict`,
  `scottTowerProj_isStrict`.
- Section 5.2 (Theorem 39, lines 1117–1182):
  `scottDInfty_isPointed`, `epsPrime`, `epsPrimeInfty`, `piPrime`, `piPrimeInfty`,
  `epsPrimeInfty_eq_sup`, `piPrimeInfty_eq_sup`, `piPrimeInfty_epsPrimeInfty`,
  `epsPrimeInfty_piPrimeInfty`, `scottDInfty_iso_selfExp`.
- Section 5.2 (Remark, lines 1184–1194): `scottDInfty_nontrivial`, `scottModel`,
  `scottModel_nontrivial`.

## Formalization notes

Minor typographical slips in the proof prose of Theorem 39 at `arxiv.tex` lines 1145, 1151, and 1162
omit the exponent on `D_∞^{D_∞}` or swap domain and codomain arrows for `π'_n`; the definitions
in items (i)–(ii) uniquely determine the well-typed maps formalized here.
-/

public section

namespace Papers.arxiv_2008_01422

universe u u' u'' v t t' t''

/-! ### Directed preorder on `ℕ` and exponential functoriality helpers -/

/-- The natural numbers as a directed preorder in universe `0` with `PLift`-valued order. -/
@[expose] def natDirectedPreorder : DirectedPreorder.{0, 0} where
  carrier := ℕ
  le n m := PLift (n ≤ m)
  le_isProp _ _ := ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩
  le_refl n := ⟨Nat.le_refl n⟩
  le_trans h₁ h₂ := ⟨Nat.le_trans h₁.down h₂.down⟩
  inhabited := Trunc.mk 0
  dir i j := Trunc.mk ⟨max i j, ⟨Nat.le_max_left i j⟩, ⟨Nat.le_max_right i j⟩⟩

/-- Every monotone `ℕ`-indexed sequence in a `U_0`-dcpo is directed. -/
private def isDirected_scottNatMono {D : DCPO.{0, u, t}} {α : ℕ → D.carrier}
    (hmono : ∀ {n m : ℕ}, n ≤ m → D.le (α n) (α m)) :
    IsDirected (P := D.toPoset) α where
  inhabited := Trunc.mk 0
  dir n m := Trunc.mk ⟨max n m, hmono (Nat.le_max_left n m), hmono (Nat.le_max_right n m)⟩

/-- Shifting a monotone `ℕ`-indexed sequence by one preserves its supremum. -/
@[constructive_zf]
private theorem scottNat_sup_shift {D : DCPO.{0, u, t}} {α : ℕ → D.carrier}
    (hmono : ∀ {n m : ℕ}, n ≤ m → D.le (α n) (α m))
    (h₁ : IsDirected (P := D.toPoset) α)
    (h₂ : IsDirected (P := D.toPoset) (fun n : ℕ ↦ α (n + 1))) :
    D.sup α h₁ = D.sup (fun n : ℕ ↦ α (n + 1)) h₂ :=
  D.le_antisymm
    (D.sup_le α h₁ fun n ↦
      D.le_trans (hmono (Nat.le_succ n)) (D.le_sup (fun k : ℕ ↦ α (k + 1)) h₂ n))
    (D.sup_le (fun n : ℕ ↦ α (n + 1)) h₂ fun n ↦ D.le_sup α h₁ (n + 1))

/-- The constant-function embedding `D → D^D` sending `x` to the constant map `fun _ ↦ x`. -/
def scottConstHom (D : DCPO.{v, u, t}) : ContinuousHom D (expDCPO D D) where
  toFun x := ContinuousHom.const D x
  continuous :=
    ⟨fun α h ↦
      { isUB := ⟨fun i ↦ ⟨fun x ↦ by
          change D.le ((ContinuousHom.const D (α i)).toFun x)
            ((ContinuousHom.const D (D.sup α h)).toFun x)
          rw [ContinuousHom.const_apply, ContinuousHom.const_apply]
          exact D.le_sup α h i⟩⟩
        least := fun g hg ↦ ⟨fun x ↦ by
          rw [ContinuousHom.const_apply]
          exact D.sup_le α h fun i ↦ by
            have hi : D.le ((ContinuousHom.const D (α i)).toFun x) (g.toFun x) :=
              (hg.ub i).le_at x
            rwa [ContinuousHom.const_apply] at hi⟩ }⟩

/-- Evaluation formula for `scottConstHom`. -/
@[simp, constructive_zf]
theorem scottConstHom_apply (D : DCPO.{v, u, t}) (x y : D.carrier) :
    ((scottConstHom D).toFun x).toFun y = x := by
  exact ContinuousHom.const_apply D x y

/-- Pointwise evaluation map `E^D → E` at a fixed point `x : D`. -/
def scottEvalHom {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} (x : D.carrier) :
    ContinuousHom (expDCPO D E) E where
  toFun f := f.toFun x
  continuous := ⟨fun α h ↦ E.isSup_sup (fun i ↦ (α i).toFun x) (isDirected_expEval α h x)⟩

/-- Evaluation formula for `scottEvalHom`. -/
@[simp, constructive_zf]
theorem scottEvalHom_apply {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} (x : D.carrier)
    (f : (expDCPO D E).carrier) : (scottEvalHom (E := E) x).toFun f = f.toFun x := by
  rfl

/-- Functorial action `f ↦ b ∘ f ∘ a` between exponential dcpos `E^D → F^{D'}`. -/
def scottExpMap {D : DCPO.{v, u, t}} {D' : DCPO.{v, u', t'}}
    {E : DCPO.{v, u'', t''}} {F : DCPO.{v, u', t'}}
    (b : ContinuousHom E F) (a : ContinuousHom D' D) :
    ContinuousHom (expDCPO D E) (expDCPO D' F) where
  toFun f := b.comp (f.comp a)
  continuous :=
    ⟨fun α h ↦
      { isUB := ⟨fun i ↦ ⟨fun x ↦ by
          let f_i : ContinuousHom D E := α i
          let f_sup : ContinuousHom D E := (expDCPO D E).sup α h
          change F.le ((b.comp (f_i.comp a)).toFun x) ((b.comp (f_sup.comp a)).toFun x)
          rw [ContinuousHom.comp_apply, ContinuousHom.comp_apply,
            ContinuousHom.comp_apply, ContinuousHom.comp_apply]
          change F.le (b.toFun ((α i).toFun (a.toFun x)))
            (b.toFun (((expDCPO D E).sup α h).toFun (a.toFun x)))
          rw [expDCPO_sup_apply]
          exact (b.continuous.preservesSup (fun j ↦ (α j).toFun (a.toFun x))
            (isDirected_expEval α h (a.toFun x))).isUB.ub i⟩⟩
        least := fun g hg ↦ ⟨fun x ↦ by
          let f_sup : ContinuousHom D E := (expDCPO D E).sup α h
          change F.le ((b.comp (f_sup.comp a)).toFun x) (g.toFun x)
          rw [ContinuousHom.comp_apply, ContinuousHom.comp_apply]
          change F.le (b.toFun (((expDCPO D E).sup α h).toFun (a.toFun x))) (g.toFun x)
          rw [expDCPO_sup_apply]
          exact (b.continuous.preservesSup (fun j ↦ (α j).toFun (a.toFun x))
            (isDirected_expEval α h (a.toFun x))).least (g.toFun x)
            ⟨fun i ↦ by
              let f_i : ContinuousHom D E := α i
              have hi : F.le ((b.comp (f_i.comp a)).toFun x) (g.toFun x) := (hg.ub i).le_at x
              rwa [ContinuousHom.comp_apply, ContinuousHom.comp_apply] at hi⟩⟩ }⟩

/-- Evaluation formula for `scottExpMap`. -/
@[simp, constructive_zf]
theorem scottExpMap_apply {D : DCPO.{v, u, t}} {D' : DCPO.{v, u', t'}}
    {E : DCPO.{v, u'', t''}} {F : DCPO.{v, u', t'}}
    (b : ContinuousHom E F) (a : ContinuousHom D' D)
    (f : (expDCPO D E).carrier) (x : D'.carrier) :
    ((scottExpMap b a).toFun f).toFun x = b.toFun (f.toFun (a.toFun x)) := by
  let f' : ContinuousHom D E := f
  change (b.comp (f'.comp a)).toFun x = b.toFun (f'.toFun (a.toFun x))
  rw [ContinuousHom.comp_apply, ContinuousHom.comp_apply]

/-- Self-exponential lifting of an embedding-projection pair `D ◁ E` to `D^D ◁ E^E`. -/
def scottSelfExp {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} (p : EPPair D E) :
    EPPair (expDCPO D D) (expDCPO E E) where
  emb := scottExpMap p.emb p.proj
  proj := scottExpMap p.proj p.emb
  section_eq f := ContinuousHom.ext fun x ↦ by
    rw [scottExpMap_apply, scottExpMap_apply, p.section_eq, p.section_eq]
  defl := ⟨fun g ↦ ⟨fun y ↦ by
    rw [scottExpMap_apply, scottExpMap_apply]
    exact E.le_trans (p.defl.defl (g.toFun (p.emb.toFun (p.proj.toFun y))))
      (g.mono.mono (p.defl.defl y))⟩⟩

/-- Evaluation formula for the embedding component of `scottSelfExp`. -/
@[simp, constructive_zf]
theorem scottSelfExp_emb_apply {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} (p : EPPair D E)
    (f : (expDCPO D D).carrier) (y : E.carrier) :
    ((scottSelfExp p).emb.toFun f).toFun y = p.emb.toFun (f.toFun (p.proj.toFun y)) := by
  exact scottExpMap_apply p.emb p.proj f y

/-- Evaluation formula for the projection component of `scottSelfExp`. -/
@[simp, constructive_zf]
theorem scottSelfExp_proj_apply {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} (p : EPPair D E)
    (g : (expDCPO E E).carrier) (x : D.carrier) :
    ((scottSelfExp p).proj.toFun g).toFun x = p.proj.toFun (g.toFun (p.emb.toFun x)) := by
  exact scottExpMap_apply p.proj p.emb g x

/-- `scottSelfExp` preserves identity e-p pairs. -/
@[constructive_zf]
theorem scottSelfExp_id (D : DCPO.{v, u, t}) :
    scottSelfExp (EPPair.id D) = EPPair.id (expDCPO D D) :=
  EPPair.ext
    (fun f ↦ ContinuousHom.ext fun x ↦ by
      rw [scottSelfExp_emb_apply, EPPair.id_emb_apply, EPPair.id_proj_apply, EPPair.id_emb_apply])
    (fun g ↦ ContinuousHom.ext fun x ↦ by
      rw [scottSelfExp_proj_apply, EPPair.id_proj_apply, EPPair.id_emb_apply,
        EPPair.id_proj_apply])

/-- `scottSelfExp` preserves composition of e-p pairs. -/
@[constructive_zf]
theorem scottSelfExp_comp {D : DCPO.{v, u, t}} {E : DCPO.{v, u', t'}} {F : DCPO.{v, u'', t''}}
    (p₂ : EPPair E F) (p₁ : EPPair D E) :
    scottSelfExp (p₂.comp p₁) = (scottSelfExp p₂).comp (scottSelfExp p₁) :=
  EPPair.ext
    (fun f ↦ ContinuousHom.ext fun z ↦ by
      rw [scottSelfExp_emb_apply, EPPair.comp_emb_apply, EPPair.comp_proj_apply,
        EPPair.comp_emb_apply, scottSelfExp_emb_apply, scottSelfExp_emb_apply])
    (fun g ↦ ContinuousHom.ext fun x ↦ by
      rw [scottSelfExp_proj_apply, EPPair.comp_proj_apply, EPPair.comp_emb_apply,
        EPPair.comp_proj_apply, scottSelfExp_proj_apply, scottSelfExp_proj_apply])

/-! ### General Scott self-exponentiation tower and bilimit `D_∞` -/

/-- Inductive tower of dcpos `D_0 = D₀`, `D_{n+1} = D_n^{D_n}` in `DCPO.{0, 1, 1}`. -/
@[expose] def scottTowerObj (D₀ : DCPO.{0, 1, 1}) : ℕ → DCPO.{0, 1, 1}
  | 0 => D₀
  | n + 1 => expDCPO (scottTowerObj D₀ n) (scottTowerObj D₀ n)

/-- Base object of `scottTowerObj`. -/
@[constructive_zf]
theorem scottTowerObj_zero (D₀ : DCPO.{0, 1, 1}) : scottTowerObj D₀ 0 = D₀ := by
  rfl

/-- Successor object of `scottTowerObj`. -/
@[constructive_zf]
theorem scottTowerObj_succ (D₀ : DCPO.{0, 1, 1}) (n : ℕ) :
    scottTowerObj D₀ (n + 1) = expDCPO (scottTowerObj D₀ n) (scottTowerObj D₀ n) := by
  rfl

/-- Pointedness of every stage `scottTowerObj D₀ n` inherited from `D₀`. -/
@[expose] def scottTowerPointed (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    ∀ n : ℕ, IsPointed (scottTowerObj D₀ n)
  | 0 => h₀
  | n + 1 => expDCPO_isPointed (scottTowerObj D₀ n) (scottTowerPointed D₀ h₀ n)

/-- Least element of stage `0` of the Scott tower. -/
@[simp, constructive_zf]
theorem scottTowerPointed_zero_bot (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    (scottTowerPointed D₀ h₀ 0).bot = h₀.bot := by
  rfl

/-- Evaluation of the least element at stage `n + 1` of the Scott tower. -/
@[simp, constructive_zf]
theorem scottTowerPointed_succ_bot_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (x : (scottTowerObj D₀ n).carrier) :
    ((scottTowerPointed D₀ h₀ (n + 1)).bot).toFun x = (scottTowerPointed D₀ h₀ n).bot := by
  exact ContinuousHom.const_apply (scottTowerObj D₀ n) (scottTowerPointed D₀ h₀ n).bot x

/-- Step embedding-projection pair `(ε_n, π_n) : D_n ◁ D_{n+1}` in Scott's tower. -/
def scottStepEP (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    ∀ n : ℕ, EPPair (scottTowerObj D₀ n) (scottTowerObj D₀ (n + 1))
  | 0 =>
    { emb := scottConstHom D₀
      proj := scottEvalHom h₀.bot
      section_eq := fun x ↦ scottConstHom_apply D₀ x h₀.bot
      defl := ⟨fun f ↦ ⟨fun y ↦ by
        have h1 : ((scottConstHom D₀).toFun (f.toFun h₀.bot)).toFun y = f.toFun h₀.bot :=
          scottConstHom_apply D₀ (f.toFun h₀.bot) y
        exact h1.symm ▸ f.mono.mono (h₀.bot_le y)⟩⟩ }
  | n + 1 => scottSelfExp (scottStepEP D₀ h₀ n)

/-- Evaluation formula for the base step embedding `ε_0`. -/
@[simp, constructive_zf]
theorem scottStepEP_zero_emb_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (x y : D₀.carrier) : ((scottStepEP D₀ h₀ 0).emb.toFun x).toFun y = x := by
  exact scottConstHom_apply D₀ x y

/-- Evaluation formula for the base step projection `π_0`. -/
@[simp, constructive_zf]
theorem scottStepEP_zero_proj_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (f : (scottTowerObj D₀ 1).carrier) : (scottStepEP D₀ h₀ 0).proj.toFun f = f.toFun h₀.bot := by
  rfl

/-- Evaluation formula for the successor step embedding `ε_{n+1}`. -/
@[simp, constructive_zf]
theorem scottStepEP_succ_emb_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (f : (scottTowerObj D₀ (n + 1)).carrier) (y : (scottTowerObj D₀ (n + 1)).carrier) :
    ((scottStepEP D₀ h₀ (n + 1)).emb.toFun f).toFun y =
      (scottStepEP D₀ h₀ n).emb.toFun (f.toFun ((scottStepEP D₀ h₀ n).proj.toFun y)) := by
  exact scottSelfExp_emb_apply (scottStepEP D₀ h₀ n) f y

/-- Evaluation formula for the successor step projection `π_{n+1}`. -/
@[simp, constructive_zf]
theorem scottStepEP_succ_proj_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (g : (scottTowerObj D₀ (n + 2)).carrier) (x : (scottTowerObj D₀ n).carrier) :
    ((scottStepEP D₀ h₀ (n + 1)).proj.toFun g).toFun x =
      (scottStepEP D₀ h₀ n).proj.toFun (g.toFun ((scottStepEP D₀ h₀ n).emb.toFun x)) := by
  exact scottSelfExp_proj_apply (scottStepEP D₀ h₀ n) g x

/-- Iterated step e-p pair `D_n ◁ D_{n + k}` defined by induction on the step count `k`. -/
def scottShiftEP (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ) :
    ∀ k : ℕ, EPPair (scottTowerObj D₀ n) (scottTowerObj D₀ (n + k))
  | 0 => EPPair.id (scottTowerObj D₀ n)
  | k + 1 => (scottStepEP D₀ h₀ (n + k)).comp (scottShiftEP D₀ h₀ n k)

/-- Transition e-p pair `(ε_{n, m}, π_{n, m}) : D_n ◁ D_m` for `n ≤ m`. -/
def scottTowerEP (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) {n m : ℕ} (h : n ≤ m) :
    EPPair (scottTowerObj D₀ n) (scottTowerObj D₀ m) :=
  (Nat.add_sub_of_le h) ▸ scottShiftEP D₀ h₀ n (m - n)

/-- Transport simplification helper for `scottShiftEP`. -/
@[constructive_zf]
private theorem scottShiftEP_cast_eq (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) {n k r : ℕ}
    (hr : r = k) (hadd : n + r = n + k) :
    (hadd ▸ scottShiftEP D₀ h₀ n r :
      EPPair (scottTowerObj D₀ n) (scottTowerObj D₀ (n + k))) =
      scottShiftEP D₀ h₀ n k := by
  subst hr
  rfl

/-- Evaluation of `scottTowerEP` on an additive upper index `n + k`. -/
@[constructive_zf]
theorem scottTowerEP_add (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n k : ℕ) (h : n ≤ n + k) :
    scottTowerEP D₀ h₀ h = scottShiftEP D₀ h₀ n k :=
  scottShiftEP_cast_eq D₀ h₀ (Nat.add_sub_cancel_left n k) (Nat.add_sub_of_le h)

/-- Reflexive transition e-p pairs in Scott's tower are the identity. -/
@[constructive_zf]
theorem scottTowerEP_refl (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ) (h : n ≤ n) :
    scottTowerEP D₀ h₀ h = EPPair.id (scottTowerObj D₀ n) :=
  scottTowerEP_add D₀ h₀ n 0 h

/-- Single-step transition e-p pairs agree with `scottStepEP`. -/
@[constructive_zf]
theorem scottTowerEP_succ (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ) (h : n ≤ n + 1) :
    scottTowerEP D₀ h₀ h = scottStepEP D₀ h₀ n := by
  rw [scottTowerEP_add D₀ h₀ n 1 h]
  refine EPPair.ext (fun x ↦ ?_) (fun y ↦ ?_)
  · change ((scottStepEP D₀ h₀ n).comp (EPPair.id (scottTowerObj D₀ n))).emb.toFun x = _
    rw [EPPair.comp_emb_apply, EPPair.id_emb_apply]
  · change ((scottStepEP D₀ h₀ n).comp (EPPair.id (scottTowerObj D₀ n))).proj.toFun y = _
    rw [EPPair.comp_proj_apply, EPPair.id_proj_apply]

/-- Right-step recursion for transition e-p pairs: `ε_{n, m+1} = ε_m ∘ ε_{n, m}`. -/
@[constructive_zf]
theorem scottTowerEP_step_right (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) {n m : ℕ}
    (h : n ≤ m) (h' : n ≤ m + 1) :
    scottTowerEP D₀ h₀ h' = (scottStepEP D₀ h₀ m).comp (scottTowerEP D₀ h₀ h) := by
  have hm : n + (m - n) = m := Nat.add_sub_of_le h
  generalize m - n = k at hm
  subst hm
  rw [scottTowerEP_add D₀ h₀ n k h, scottTowerEP_add D₀ h₀ n (k + 1) h']
  rfl

/-- Associativity of composition for e-p pairs. -/
@[constructive_zf]
private theorem epPair_comp_assoc {D₁ D₂ D₃ D₄ : DCPO.{0, 1, 1}}
    (p₃ : EPPair D₃ D₄) (p₂ : EPPair D₂ D₃) (p₁ : EPPair D₁ D₂) :
    (p₃.comp p₂).comp p₁ = p₃.comp (p₂.comp p₁) :=
  EPPair.ext
    (fun x ↦ by simp only [EPPair.comp_emb_apply])
    (fun z ↦ by simp only [EPPair.comp_proj_apply])

/-- Transitivity (functoriality) of transition e-p pairs in Scott's tower. -/
@[constructive_zf]
theorem scottTowerEP_trans (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) {n m l : ℕ}
    (h₁ : n ≤ m) (h₂ : m ≤ l) (h₃ : n ≤ l) :
    scottTowerEP D₀ h₀ h₃ = (scottTowerEP D₀ h₀ h₂).comp (scottTowerEP D₀ h₀ h₁) := by
  have hl : m + (l - m) = l := Nat.add_sub_of_le h₂
  generalize l - m = k at hl
  subst hl
  induction k with
  | zero =>
    rw [scottTowerEP_refl D₀ h₀ m h₂]
    refine EPPair.ext (fun x ↦ ?_) (fun y ↦ ?_)
    · rw [EPPair.comp_emb_apply, EPPair.id_emb_apply]
    · rw [EPPair.comp_proj_apply, EPPair.id_proj_apply]
  | succ k ih =>
    have h₂' : m ≤ m + k := Nat.le_add_right m k
    have h₃' : n ≤ m + k := Nat.le_trans h₁ h₂'
    rw [scottTowerEP_step_right D₀ h₀ h₃' h₃,
      scottTowerEP_step_right D₀ h₀ h₂' h₂,
      ih h₂' h₃', epPair_comp_assoc]

/-- Transition e-p pairs at shifted indices `n + 1 ≤ m + 1` equal `scottSelfExp` of those at
`n ≤ m`. -/
@[constructive_zf]
theorem scottTowerEP_succ_succ (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) {n m : ℕ}
    (h : n ≤ m) (h' : n + 1 ≤ m + 1) :
    scottTowerEP D₀ h₀ h' = scottSelfExp (scottTowerEP D₀ h₀ h) := by
  have hm : n + (m - n) = m := Nat.add_sub_of_le h
  generalize m - n = k at hm
  subst hm
  induction k with
  | zero =>
    rw [scottTowerEP_refl D₀ h₀ n h, scottTowerEP_refl D₀ h₀ (n + 1) h', scottSelfExp_id]
    rfl
  | succ k ih =>
    have hk : n ≤ n + k := Nat.le_add_right n k
    have hk' : n + 1 ≤ n + k + 1 := Nat.succ_le_succ hk
    rw [scottTowerEP_step_right D₀ h₀ hk' h',
      scottTowerEP_step_right D₀ h₀ hk h,
      scottSelfExp_comp, ih hk hk']
    rfl

/-- The directed embedding-projection system for Scott's self-exponentiation tower. -/
@[expose] def scottSystem (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    DirectedEPSystem.{0, 1, 1, 0} where
  idx := natDirectedPreorder
  obj := scottTowerObj D₀
  ep h := scottTowerEP D₀ h₀ h.down
  ep_refl_emb (n : ℕ) x := by
    change (scottTowerEP D₀ h₀ (Nat.le_refl n)).emb.toFun x = x
    rw [scottTowerEP_refl, EPPair.id_emb_apply]
  ep_refl_proj (n : ℕ) x := by
    change (scottTowerEP D₀ h₀ (Nat.le_refl n)).proj.toFun x = x
    rw [scottTowerEP_refl, EPPair.id_proj_apply]
  ep_trans_emb {i j k : ℕ} h₁ h₂ x := by
    change (scottTowerEP D₀ h₀ (Nat.le_trans h₁.down h₂.down)).emb.toFun x =
      (scottTowerEP D₀ h₀ h₂.down).emb.toFun ((scottTowerEP D₀ h₀ h₁.down).emb.toFun x)
    rw [scottTowerEP_trans D₀ h₀ h₁.down h₂.down (Nat.le_trans h₁.down h₂.down),
      EPPair.comp_emb_apply]
  ep_trans_proj {i j k : ℕ} h₁ h₂ x := by
    change (scottTowerEP D₀ h₀ (Nat.le_trans h₁.down h₂.down)).proj.toFun x =
      (scottTowerEP D₀ h₀ h₁.down).proj.toFun ((scottTowerEP D₀ h₀ h₂.down).proj.toFun x)
    rw [scottTowerEP_trans D₀ h₀ h₁.down h₂.down (Nat.le_trans h₁.down h₂.down),
      EPPair.comp_proj_apply]

/-- Scott's bilimit dcpo `D_∞` built from a pointed base dcpo `D₀ : DCPO.{0, 1, 1}`. -/
@[expose] def scottDInfty (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) : DCPO.{0, 1, 1} :=
  dInftyDCPO (scottSystem D₀ h₀)

/-! ### Strictness of projections and pointedness of `D_∞` -/

/-- Every step projection `π_n : D_{n+1} → D_n` is strict. -/
@[constructive_zf]
theorem scottStepProj_isStrict (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ) :
    IsStrict (scottTowerPointed D₀ h₀ (n + 1)) (scottTowerPointed D₀ h₀ n)
      (scottStepEP D₀ h₀ n).proj := by
  induction n with
  | zero =>
    rw [isStrict_iff, scottStepEP_zero_proj_apply]
    exact ContinuousHom.const_apply D₀ h₀.bot h₀.bot
  | succ n ih =>
    rw [isStrict_iff] at ih ⊢
    refine ContinuousHom.ext fun x ↦ ?_
    rw [scottStepEP_succ_proj_apply, scottTowerPointed_succ_bot_apply,
      scottTowerPointed_succ_bot_apply, ih]

/-- Every transition projection `π_{n, m} : D_m → D_n` (`n ≤ m`) is strict. -/
@[constructive_zf]
theorem scottTowerProj_isStrict (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) {n m : ℕ} (h : n ≤ m) :
    IsStrict (scottTowerPointed D₀ h₀ m) (scottTowerPointed D₀ h₀ n)
      (scottTowerEP D₀ h₀ h).proj := by
  have hm : n + (m - n) = m := Nat.add_sub_of_le h
  generalize m - n = k at hm
  subst hm
  induction k with
  | zero =>
    rw [isStrict_iff, scottTowerEP_refl, EPPair.id_proj_apply]
    rfl
  | succ k ih =>
    have hk : n ≤ n + k := Nat.le_add_right n k
    rw [isStrict_iff]
    calc
      (scottTowerEP D₀ h₀ h).proj.toFun (scottTowerPointed D₀ h₀ (n + (k + 1))).bot
        = ((scottStepEP D₀ h₀ (n + k)).comp (scottTowerEP D₀ h₀ hk)).proj.toFun
            (scottTowerPointed D₀ h₀ (n + k + 1)).bot :=
          congrFun (congrArg (fun p ↦ p.proj.toFun) (scottTowerEP_step_right D₀ h₀ hk h)) _
      _ = (scottTowerEP D₀ h₀ hk).proj.toFun
            ((scottStepEP D₀ h₀ (n + k)).proj.toFun
              (scottTowerPointed D₀ h₀ (n + k + 1)).bot) :=
          EPPair.comp_proj_apply _ _ _
      _ = (scottTowerEP D₀ h₀ hk).proj.toFun (scottTowerPointed D₀ h₀ (n + k)).bot :=
          congrArg (scottTowerEP D₀ h₀ hk).proj.toFun
            ((isStrict_iff _ _ _).mp (scottStepProj_isStrict D₀ h₀ (n + k)))
      _ = (scottTowerPointed D₀ h₀ n).bot :=
          (isStrict_iff _ _ _).mp (ih hk)

/-- `scottDInfty D₀ h₀` is pointed, with coordinatewise least element `n ↦ ⊥_{D_n}`. -/
@[expose] def scottDInfty_isPointed (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    IsPointed (scottDInfty D₀ h₀) :=
  dInftyDCPO_isPointed (scottSystem D₀ h₀) (scottTowerPointed D₀ h₀)
    (fun h ↦ scottTowerProj_isStrict D₀ h₀ h.down)

/-- Coordinate formula for the least element of `scottDInfty D₀ h₀`. -/
@[simp, constructive_zf]
theorem scottDInfty_isPointed_bot_coord (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ) :
    ((scottDInfty_isPointed D₀ h₀).bot).coord n = (scottTowerPointed D₀ h₀ n).bot := by
  rfl

/-! ### Self-exponential isomorphism `D_∞ ≃ D_∞^{D_∞}` -/

/-- Helper unfolding `(epInfty (scottSystem D₀ h₀) n).emb` on elements. -/
@[constructive_zf]
private theorem scott_epInfty_emb_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (x : (scottTowerObj D₀ n).carrier) :
    (epInfty (scottSystem D₀ h₀) n).emb.toFun x =
      (epsInfty (scottSystem D₀ h₀) n).toFun x :=
  congrFun (congrArg ContinuousHom.toFun (epInfty_emb (scottSystem D₀ h₀) n)) x

/-- Helper unfolding `(epInfty (scottSystem D₀ h₀) n).proj` on elements. -/
@[constructive_zf]
private theorem scott_epInfty_proj_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (σ : (scottDInfty D₀ h₀).carrier) :
    (epInfty (scottSystem D₀ h₀) n).proj.toFun σ = σ.coord n :=
  (congrFun (congrArg ContinuousHom.toFun (epInfty_proj (scottSystem D₀ h₀) n)) σ).trans
    (piInfty_apply (scottSystem D₀ h₀) n σ)

/-- One-step compatibility `π_n (σ_{n+1}) = σ_n` for elements of `scottDInfty`. -/
@[constructive_zf]
private theorem scott_pi_comm_step (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (σ : (scottDInfty D₀ h₀).carrier) :
    (scottStepEP D₀ h₀ n).proj.toFun (σ.coord (n + 1)) = σ.coord n :=
  (congrFun (congrArg (fun p ↦ p.proj.toFun)
      (scottTowerEP_succ D₀ h₀ n (Nat.le_succ n)).symm) (σ.coord (n + 1))).trans
    (σ.compat ⟨Nat.le_succ n⟩)

/-- One-step embedding commutation `ε_{n+1, ∞} (ε_n x) = ε_{n, ∞} x` in `scottDInfty`. -/
@[constructive_zf]
private theorem scott_eps_comm_step (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (x : (scottTowerObj D₀ n).carrier) :
    (epsInfty (scottSystem D₀ h₀) (n + 1)).toFun ((scottStepEP D₀ h₀ n).emb.toFun x) =
      (epsInfty (scottSystem D₀ h₀) n).toFun x :=
  (congrArg (epsInfty (scottSystem D₀ h₀) (n + 1)).toFun
      (congrFun (congrArg (fun p ↦ p.emb.toFun)
        (scottTowerEP_succ D₀ h₀ n (Nat.le_succ n)).symm) x)).trans
    (eps_comm_infty (scottSystem D₀ h₀) ⟨Nat.le_succ n⟩ x)

/-- Cocone maps `ε'_n : D_n → D_∞^{D_∞}` into the self-exponential of `D_∞`. -/
def epsPrime (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    ∀ n : ℕ, ContinuousHom (scottTowerObj D₀ n)
      (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀))
  | 0 => (scottSelfExp (epInfty (scottSystem D₀ h₀) (0 : ℕ))).emb.comp (scottStepEP D₀ h₀ 0).emb
  | n + 1 => (scottSelfExp (epInfty (scottSystem D₀ h₀) n)).emb

/-- Defining composite formula for `epsPrime` at `0`. -/
@[constructive_zf]
theorem epsPrime_zero (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    epsPrime D₀ h₀ 0 = (epsPrime D₀ h₀ 1).comp (scottStepEP D₀ h₀ 0).emb := by
  rfl

/-- Evaluation formula for `epsPrime` at `n + 1`. -/
@[simp, constructive_zf]
theorem epsPrime_succ_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (f : (scottTowerObj D₀ (n + 1)).carrier) (τ : (scottDInfty D₀ h₀).carrier) :
    ((epsPrime D₀ h₀ (n + 1)).toFun f).toFun τ =
      (epsInfty (scottSystem D₀ h₀) n).toFun
        (f.toFun ((piInfty (scottSystem D₀ h₀) n).toFun τ)) :=
  (scottSelfExp_emb_apply (epInfty (scottSystem D₀ h₀) n) f τ).trans
    ((scott_epInfty_emb_apply D₀ h₀ n _).trans
      (congrArg (epsInfty (scottSystem D₀ h₀) n).toFun
        (congrArg f.toFun ((scott_epInfty_proj_apply D₀ h₀ n τ).trans
          (piInfty_apply (scottSystem D₀ h₀) n τ).symm))))

/-- Evaluation formula for `epsPrime` at `0`. -/
@[simp, constructive_zf]
theorem epsPrime_zero_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (x : D₀.carrier) (τ : (scottDInfty D₀ h₀).carrier) :
    ((epsPrime D₀ h₀ 0).toFun x).toFun τ = (epsInfty (scottSystem D₀ h₀) (0 : ℕ)).toFun x :=
  (congrFun (congrArg ContinuousHom.toFun
      (ContinuousHom.comp_apply (epsPrime D₀ h₀ 1) (scottStepEP D₀ h₀ 0).emb x)) τ).trans
    ((epsPrime_succ_apply D₀ h₀ 0 ((scottStepEP D₀ h₀ 0).emb.toFun x) τ).trans
      (congrArg (epsInfty (scottSystem D₀ h₀) (0 : ℕ)).toFun
        (scottStepEP_zero_emb_apply D₀ h₀ x _)))

/-- One-step cocone commutation `ε'_{n+1} ∘ ε_n = ε'_n`. -/
@[constructive_zf]
theorem epsPrime_comm_step (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (x : (scottTowerObj D₀ n).carrier) :
    (epsPrime D₀ h₀ (n + 1)).toFun ((scottStepEP D₀ h₀ n).emb.toFun x) =
      (epsPrime D₀ h₀ n).toFun x := by
  cases n with
  | zero =>
    exact (ContinuousHom.comp_apply (epsPrime D₀ h₀ 1) (scottStepEP D₀ h₀ 0).emb x).symm
  | succ n =>
    refine ContinuousHom.ext fun τ ↦ ?_
    exact (epsPrime_succ_apply D₀ h₀ (n + 1) ((scottStepEP D₀ h₀ (n + 1)).emb.toFun x) τ).trans
      ((congrArg (epsInfty (scottSystem D₀ h₀) (n + 1)).toFun
          ((congrArg ((scottStepEP D₀ h₀ (n + 1)).emb.toFun x).toFun
              (piInfty_apply (scottSystem D₀ h₀) (n + 1) τ)).trans
            (scottStepEP_succ_emb_apply D₀ h₀ n x (τ.coord (n + 1))))).trans
        ((scott_eps_comm_step D₀ h₀ n _).trans
          ((congrArg (epsInfty (scottSystem D₀ h₀) n).toFun
              (congrArg x.toFun
                ((scott_pi_comm_step D₀ h₀ n τ).trans
                  (piInfty_apply (scottSystem D₀ h₀) n τ).symm))).trans
            (epsPrime_succ_apply D₀ h₀ n x τ).symm)))

/-- Full cocone commutation `ε'_m ∘ ε_{n, m} = ε'_n` for `n ≤ m`. -/
@[constructive_zf]
theorem epsPrime_comm (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) {n m : ℕ}
    (h : natDirectedPreorder.le n m) (x : (scottTowerObj D₀ n).carrier) :
    (epsPrime D₀ h₀ m).toFun (((scottSystem D₀ h₀).ep h).emb.toFun x) =
      (epsPrime D₀ h₀ n).toFun x := by
  rcases h with ⟨h⟩
  have hm : n + (m - n) = m := Nat.add_sub_of_le h
  generalize m - n = k at hm
  subst hm
  induction k with
  | zero =>
    change (epsPrime D₀ h₀ n).toFun ((scottTowerEP D₀ h₀ h).emb.toFun x) = _
    rw [scottTowerEP_refl, EPPair.id_emb_apply]
  | succ k ih =>
    have hk : n ≤ n + k := Nat.le_add_right n k
    change (epsPrime D₀ h₀ (n + k + 1)).toFun ((scottTowerEP D₀ h₀ h).emb.toFun x) = _
    rw [scottTowerEP_step_right D₀ h₀ hk h, EPPair.comp_emb_apply,
      epsPrime_comm_step D₀ h₀ (n + k)]
    exact ih hk

/-- Mediating continuous map `ε'_∞ : D_∞ → D_∞^{D_∞}` induced by the colimit property of `D_∞`. -/
def epsPrimeInfty (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    ContinuousHom (scottDInfty D₀ h₀) (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)) :=
  colimitMediator (scottSystem D₀ h₀) (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀))
    (epsPrime D₀ h₀) (fun h x ↦ epsPrime_comm D₀ h₀ h x)

/-- Cone maps `π'_n : D_∞^{D_∞} → D_n` from the self-exponential of `D_∞`. -/
def piPrime (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    ∀ n : ℕ, ContinuousHom (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀))
      (scottTowerObj D₀ n)
  | 0 => (scottStepEP D₀ h₀ 0).proj.comp (scottSelfExp (epInfty (scottSystem D₀ h₀) (0 : ℕ))).proj
  | n + 1 => (scottSelfExp (epInfty (scottSystem D₀ h₀) n)).proj

/-- Defining composite formula for `piPrime` at `0`. -/
@[constructive_zf]
theorem piPrime_zero (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    piPrime D₀ h₀ 0 = (scottStepEP D₀ h₀ 0).proj.comp (piPrime D₀ h₀ 1) := by
  rfl

/-- Evaluation formula for `piPrime` at `n + 1`. -/
@[simp, constructive_zf]
theorem piPrime_succ_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (f : (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).carrier)
    (x : (scottTowerObj D₀ n).carrier) :
    ((piPrime D₀ h₀ (n + 1)).toFun f).toFun x =
      (piInfty (scottSystem D₀ h₀) n).toFun
        (f.toFun ((epsInfty (scottSystem D₀ h₀) n).toFun x)) :=
  (scottSelfExp_proj_apply (epInfty (scottSystem D₀ h₀) n) f x).trans
    ((scott_epInfty_proj_apply D₀ h₀ n _).trans
      ((piInfty_apply (scottSystem D₀ h₀) n _).symm.trans
        (congrArg (piInfty (scottSystem D₀ h₀) n).toFun
          (congrArg f.toFun (scott_epInfty_emb_apply D₀ h₀ n x)))))

/-- Evaluation formula for `piPrime` at `0`. -/
@[simp, constructive_zf]
theorem piPrime_zero_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (f : (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).carrier) :
    (piPrime D₀ h₀ 0).toFun f =
      (piInfty (scottSystem D₀ h₀) (0 : ℕ)).toFun
        (f.toFun ((epsInfty (scottSystem D₀ h₀) (0 : ℕ)).toFun h₀.bot)) :=
  (ContinuousHom.comp_apply (scottStepEP D₀ h₀ 0).proj (piPrime D₀ h₀ 1) f).trans
    ((scottStepEP_zero_proj_apply D₀ h₀ ((piPrime D₀ h₀ 1).toFun f)).trans
      (piPrime_succ_apply D₀ h₀ 0 f h₀.bot))

/-- One-step cone commutation `π_n ∘ π'_{n+1} = π'_n`. -/
@[constructive_zf]
theorem piPrime_comm_step (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) (n : ℕ)
    (f : (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).carrier) :
    (scottStepEP D₀ h₀ n).proj.toFun ((piPrime D₀ h₀ (n + 1)).toFun f) =
      (piPrime D₀ h₀ n).toFun f := by
  cases n with
  | zero =>
    exact (ContinuousHom.comp_apply (scottStepEP D₀ h₀ 0).proj (piPrime D₀ h₀ 1) f).symm
  | succ n =>
    refine ContinuousHom.ext fun x ↦ ?_
    exact (scottStepEP_succ_proj_apply D₀ h₀ n ((piPrime D₀ h₀ (n + 2)).toFun f) x).trans
      ((congrArg (scottStepEP D₀ h₀ n).proj.toFun
          ((piPrime_succ_apply D₀ h₀ (n + 1) f ((scottStepEP D₀ h₀ n).emb.toFun x)).trans
            (piInfty_apply (scottSystem D₀ h₀) (n + 1) _))).trans
        ((scott_pi_comm_step D₀ h₀ n _).trans
          ((congrArg (fun σ : (scottDInfty D₀ h₀).carrier ↦ σ.coord n)
              (congrArg f.toFun (scott_eps_comm_step D₀ h₀ n x))).trans
            ((piInfty_apply (scottSystem D₀ h₀) n _).symm.trans
              (piPrime_succ_apply D₀ h₀ n f x).symm))))

/-- Full cone commutation `π_{n, m} ∘ π'_m = π'_n` for `n ≤ m`. -/
@[constructive_zf]
theorem piPrime_comm (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) {n m : ℕ}
    (h : natDirectedPreorder.le n m)
    (f : (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).carrier) :
    ((scottSystem D₀ h₀).ep h).proj.toFun ((piPrime D₀ h₀ m).toFun f) =
      (piPrime D₀ h₀ n).toFun f := by
  rcases h with ⟨h⟩
  have hm : n + (m - n) = m := Nat.add_sub_of_le h
  generalize m - n = k at hm
  subst hm
  induction k with
  | zero =>
    change (scottTowerEP D₀ h₀ h).proj.toFun ((piPrime D₀ h₀ n).toFun f) = _
    rw [scottTowerEP_refl, EPPair.id_proj_apply]
  | succ k ih =>
    have hk : n ≤ n + k := Nat.le_add_right n k
    change (scottTowerEP D₀ h₀ h).proj.toFun ((piPrime D₀ h₀ (n + k + 1)).toFun f) = _
    rw [scottTowerEP_step_right D₀ h₀ hk h, EPPair.comp_proj_apply,
      piPrime_comm_step D₀ h₀ (n + k)]
    exact ih hk

/-- Mediating continuous map `π'_∞ : D_∞^{D_∞} → D_∞` induced by the limit property of `D_∞`. -/
def piPrimeInfty (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    ContinuousHom (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)) (scottDInfty D₀ h₀) :=
  limitMediator (scottSystem D₀ h₀) (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀))
    (piPrime D₀ h₀) (fun h f ↦ piPrime_comm D₀ h₀ h f)

/-- Coordinate formula for `piPrimeInfty`. -/
@[simp, constructive_zf]
theorem piPrimeInfty_coord (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (f : (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).carrier) (n : ℕ) :
    ((piPrimeInfty D₀ h₀).toFun f).coord n = (piPrime D₀ h₀ n).toFun f :=
  limitMediator_coord (scottSystem D₀ h₀) (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀))
    (piPrime D₀ h₀) (fun h g ↦ piPrime_comm D₀ h₀ h g) f n

/-- Monotonicity of the cocone sequence `n ↦ ε'_n(σ_n)` in `D_∞^{D_∞}`. -/
private def epsPrime_coord_mono (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (σ : (scottDInfty D₀ h₀).carrier) {n m : ℕ} (h : n ≤ m) :
    (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).le
      ((epsPrime D₀ h₀ n).toFun (σ.coord n))
      ((epsPrime D₀ h₀ m).toFun (σ.coord m)) :=
  cocone_coord_mono (scottSystem D₀ h₀) (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀))
    (epsPrime D₀ h₀) (fun h' x ↦ epsPrime_comm D₀ h₀ h' x) σ ⟨h⟩

/-- Directedness of the shifted cocone sequence `n ↦ ε'_{n+1}(σ_{n+1})` in `D_∞^{D_∞}`. -/
def isDirected_epsPrime_succ (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (σ : (scottDInfty D₀ h₀).carrier) :
    IsDirected (P := (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).toPoset)
      (fun n : ℕ ↦ (epsPrime D₀ h₀ (n + 1)).toFun (σ.coord (n + 1))) :=
  isDirected_scottNatMono fun h ↦ epsPrime_coord_mono D₀ h₀ σ (Nat.succ_le_succ h)

/-- Shifted directed-supremum formula for `ε'_∞`: `ε'_∞(σ) = ⊔_n ε'_{n+1}(σ_{n+1})`. -/
@[constructive_zf]
theorem epsPrimeInfty_eq_sup (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (σ : (scottDInfty D₀ h₀).carrier) :
    (epsPrimeInfty D₀ h₀).toFun σ =
      (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).sup
        (fun n : ℕ ↦ (epsPrime D₀ h₀ (n + 1)).toFun (σ.coord (n + 1)))
        (isDirected_epsPrime_succ D₀ h₀ σ) :=
  (colimitMediator_apply (scottSystem D₀ h₀)
      (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀))
      (epsPrime D₀ h₀) (fun h x ↦ epsPrime_comm D₀ h₀ h x) σ).trans
    (scottNat_sup_shift (fun h ↦ epsPrime_coord_mono D₀ h₀ σ h) _ _)

/-- The `(n + 1)`-th coordinate of a thread in `scottDInfty`, typed as a continuous endomap on
`D_n`. -/
@[expose] def scottCoordFun {D₀ : DCPO.{0, 1, 1}} {h₀ : IsPointed D₀}
    (σ : (scottDInfty D₀ h₀).carrier) (n : ℕ) :
    ContinuousHom (scottTowerObj D₀ n) (scottTowerObj D₀ n) :=
  σ.coord (n + 1 : ℕ)

/-- Evaluation identity relating `epsPrime (n + 1)` to `epsInfty n` on thread coordinates. -/
@[constructive_zf]
private theorem epsPrime_succ_coord_apply (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (σ τ : (scottDInfty D₀ h₀).carrier) (n : ℕ) :
    ((epsPrime D₀ h₀ (n + 1)).toFun (σ.coord (n + 1 : ℕ))).toFun τ =
      (epsInfty (scottSystem D₀ h₀) n).toFun ((scottCoordFun σ n).toFun (τ.coord n)) :=
  (epsPrime_succ_apply D₀ h₀ n (scottCoordFun σ n) τ).trans
    (congrArg (epsInfty (scottSystem D₀ h₀) n).toFun
      (congrArg (scottCoordFun σ n).toFun
        (piInfty_apply (scottSystem D₀ h₀) n τ)))

/-- Directedness of `n ↦ ε_{n, ∞}(σ_{n+1}(τ_n))` in `D_∞`. -/
def isDirected_epsPrimeInfty_eval (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (σ τ : (scottDInfty D₀ h₀).carrier) :
    IsDirected (P := (scottDInfty D₀ h₀).toPoset)
      (fun n : ℕ ↦
        (epsInfty (scottSystem D₀ h₀) n).toFun ((scottCoordFun σ n).toFun (τ.coord n))) :=
  isDirected_scottNatMono fun {n m} h ↦
    (epsPrime_succ_coord_apply D₀ h₀ σ τ n) ▸
      (epsPrime_succ_coord_apply D₀ h₀ σ τ m) ▸
      (epsPrime_coord_mono D₀ h₀ σ (Nat.succ_le_succ h)).le_at τ

/-- Pointwise evaluation formula for `ε'_∞(σ)(τ)` as a directed supremum in `D_∞`. -/
@[constructive_zf]
theorem epsPrimeInfty_apply_eq_sup (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (σ τ : (scottDInfty D₀ h₀).carrier) :
    ((epsPrimeInfty D₀ h₀).toFun σ).toFun τ =
      (scottDInfty D₀ h₀).sup
        (fun n : ℕ ↦
          (epsInfty (scottSystem D₀ h₀) n).toFun ((scottCoordFun σ n).toFun (τ.coord n)))
        (isDirected_epsPrimeInfty_eval D₀ h₀ σ τ) :=
  (congrFun (congrArg ContinuousHom.toFun (epsPrimeInfty_eq_sup D₀ h₀ σ)) τ).trans
    ((expDCPO_sup_apply _ _ τ).trans
      ((scottDInfty D₀ h₀).sup_congr _ _ (epsPrime_succ_coord_apply D₀ h₀ σ τ)))

/-- Monotonicity of the sequence `n ↦ ε_{n, ∞}(π'_n(f))` in `D_∞`. -/
private def piPrime_epsInfty_mono (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (f : (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).carrier) {n m : ℕ} (h : n ≤ m) :
    (scottDInfty D₀ h₀).le
      ((epsInfty (scottSystem D₀ h₀) n).toFun ((piPrime D₀ h₀ n).toFun f))
      ((epsInfty (scottSystem D₀ h₀) m).toFun ((piPrime D₀ h₀ m).toFun f)) :=
  (congrArg (epsInfty (scottSystem D₀ h₀) n).toFun (piPrimeInfty_coord D₀ h₀ f n)) ▸
    (congrArg (epsInfty (scottSystem D₀ h₀) m).toFun (piPrimeInfty_coord D₀ h₀ f m)) ▸
    epsInfty_coord_mono (scottSystem D₀ h₀) ((piPrimeInfty D₀ h₀).toFun f) ⟨h⟩

/-- Directedness of the shifted approximation sequence `n ↦ ε_{n+1, ∞}(π'_{n+1}(f))` in `D_∞`. -/
def isDirected_piPrime_succ (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (f : (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).carrier) :
    IsDirected (P := (scottDInfty D₀ h₀).toPoset)
      (fun n : ℕ ↦
        (epsInfty (scottSystem D₀ h₀) (n + 1)).toFun ((piPrime D₀ h₀ (n + 1)).toFun f)) :=
  isDirected_scottNatMono fun h ↦ piPrime_epsInfty_mono D₀ h₀ f (Nat.succ_le_succ h)

/-- Shifted directed-supremum formula for `π'_∞`: `π'_∞(f) = ⊔_n ε_{n+1, ∞}(π'_{n+1}(f))`. -/
@[constructive_zf]
theorem piPrimeInfty_eq_sup (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (f : (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).carrier) :
    (piPrimeInfty D₀ h₀).toFun f =
      (scottDInfty D₀ h₀).sup
        (fun n : ℕ ↦
          (epsInfty (scottSystem D₀ h₀) (n + 1)).toFun ((piPrime D₀ h₀ (n + 1)).toFun f))
        (isDirected_piPrime_succ D₀ h₀ f) := by
  have hdir : IsDirected (P := (scottDInfty D₀ h₀).toPoset)
      (fun n : ℕ ↦ (epsInfty (scottSystem D₀ h₀) n).toFun ((piPrime D₀ h₀ n).toFun f)) :=
    isDirected_scottNatMono fun h ↦ piPrime_epsInfty_mono D₀ h₀ f h
  calc
    (piPrimeInfty D₀ h₀).toFun f
      = (scottDInfty D₀ h₀).sup
          (fun n : ℕ ↦ (epsInfty (scottSystem D₀ h₀) n).toFun
            (((piPrimeInfty D₀ h₀).toFun f).coord n))
          (isDirected_epsInfty_coord (scottSystem D₀ h₀) ((piPrimeInfty D₀ h₀).toFun f)) :=
        (dInfty_eq_sup_epsInfty (scottSystem D₀ h₀) ((piPrimeInfty D₀ h₀).toFun f)).symm
    _ = (scottDInfty D₀ h₀).sup
          (fun n : ℕ ↦ (epsInfty (scottSystem D₀ h₀) n).toFun ((piPrime D₀ h₀ n).toFun f))
          hdir :=
        (scottDInfty D₀ h₀).sup_congr _ _ fun n ↦
          congrArg (epsInfty (scottSystem D₀ h₀) n).toFun (piPrimeInfty_coord D₀ h₀ f n)
    _ = (scottDInfty D₀ h₀).sup
          (fun n : ℕ ↦
            (epsInfty (scottSystem D₀ h₀) (n + 1)).toFun ((piPrime D₀ h₀ (n + 1)).toFun f))
          (isDirected_piPrime_succ D₀ h₀ f) :=
        scottNat_sup_shift (fun h ↦ piPrime_epsInfty_mono D₀ h₀ f h) hdir
          (isDirected_piPrime_succ D₀ h₀ f)

/-- Left inverse identity `π'_∞ (ε'_∞ σ) = σ`. -/
@[constructive_zf]
theorem piPrimeInfty_epsPrimeInfty (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (σ : (scottDInfty D₀ h₀).carrier) :
    (piPrimeInfty D₀ h₀).toFun ((epsPrimeInfty D₀ h₀).toFun σ) = σ := by
  let S := scottSystem D₀ h₀
  let ρ := (piPrimeInfty D₀ h₀).toFun ((epsPrimeInfty D₀ h₀).toFun σ)
  have hsucc : ∀ n : ℕ, ρ.coord (n + 1 : ℕ) = σ.coord (n + 1 : ℕ) := by
    intro n
    refine (piPrimeInfty_coord D₀ h₀ ((epsPrimeInfty D₀ h₀).toFun σ) (n + 1)).trans ?_
    refine ContinuousHom.ext fun x ↦ ?_
    let τ : (scottDInfty D₀ h₀).carrier := (epsInfty S n).toFun x
    let a : ℕ → (scottTowerObj D₀ n).carrier := fun m ↦
      ((epsInfty S m).toFun ((scottCoordFun σ m).toFun (τ.coord m))).coord n
    have ha_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → (scottTowerObj D₀ n).le (a m₁) (a m₂) := by
      intro m₁ m₂ h₁₂
      have h1 : (((epsPrime D₀ h₀ (m₁ + 1)).toFun (σ.coord (m₁ + 1 : ℕ))).toFun τ).coord n =
          a m₁ :=
        congrArg (fun v : (scottDInfty D₀ h₀).carrier ↦ v.coord n)
          (epsPrime_succ_coord_apply D₀ h₀ σ τ m₁)
      have h2 : (((epsPrime D₀ h₀ (m₂ + 1)).toFun (σ.coord (m₂ + 1 : ℕ))).toFun τ).coord n =
          a m₂ :=
        congrArg (fun v : (scottDInfty D₀ h₀).carrier ↦ v.coord n)
          (epsPrime_succ_coord_apply D₀ h₀ σ τ m₂)
      have hle : (scottTowerObj D₀ n).le
          ((((epsPrime D₀ h₀ (m₁ + 1)).toFun (σ.coord (m₁ + 1 : ℕ))).toFun τ).coord n)
          ((((epsPrime D₀ h₀ (m₂ + 1)).toFun (σ.coord (m₂ + 1 : ℕ))).toFun τ).coord n) :=
        ((epsPrime_coord_mono D₀ h₀ σ (Nat.succ_le_succ h₁₂)).le_at τ).le_at n
      exact h1 ▸ h2 ▸ hle
    have ha_ge : ∀ {m : ℕ}, n ≤ m → a m = (scottCoordFun σ n).toFun x := by
      intro m hnm
      have h1 : a m = (scottTowerEP D₀ h₀ hnm).proj.toFun
          ((scottCoordFun σ m).toFun (τ.coord m)) :=
        epsInfty_coord_of_ge S ⟨hnm⟩ _
      have h2 : (scottTowerEP D₀ h₀ hnm).proj.toFun ((scottCoordFun σ m).toFun (τ.coord m)) =
          (scottTowerEP D₀ h₀ hnm).proj.toFun
            ((scottCoordFun σ m).toFun ((scottTowerEP D₀ h₀ hnm).emb.toFun x)) :=
        congrArg (scottTowerEP D₀ h₀ hnm).proj.toFun
          (congrArg (scottCoordFun σ m).toFun (epsInfty_coord_of_le S ⟨hnm⟩ x))
      have h3 : (scottTowerEP D₀ h₀ hnm).proj.toFun
            ((scottCoordFun σ m).toFun ((scottTowerEP D₀ h₀ hnm).emb.toFun x)) =
          ((scottSelfExp (scottTowerEP D₀ h₀ hnm)).proj.toFun (scottCoordFun σ m)).toFun x :=
        (scottSelfExp_proj_apply (scottTowerEP D₀ h₀ hnm) (scottCoordFun σ m) x).symm
      have h4 : ((scottSelfExp (scottTowerEP D₀ h₀ hnm)).proj.toFun (scottCoordFun σ m)).toFun x =
          ((scottTowerEP D₀ h₀ (Nat.succ_le_succ hnm)).proj.toFun (scottCoordFun σ m)).toFun x :=
        congrFun (congrArg ContinuousHom.toFun
          (congrFun (congrArg (fun p ↦ p.proj.toFun)
            (scottTowerEP_succ_succ D₀ h₀ hnm (Nat.succ_le_succ hnm)).symm)
            (scottCoordFun σ m))) x
      have h5 : ((scottTowerEP D₀ h₀ (Nat.succ_le_succ hnm)).proj.toFun
            (scottCoordFun σ m)).toFun x = (scottCoordFun σ n).toFun x :=
        congrFun (congrArg ContinuousHom.toFun
          (σ.compat (i := (n + 1 : ℕ)) (j := (m + 1 : ℕ)) ⟨Nat.succ_le_succ hnm⟩)) x
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
    have hsup : (scottTowerObj D₀ n).sup a (isDirected_scottNatMono ha_mono) =
        (scottCoordFun σ n).toFun x :=
      (scottTowerObj D₀ n).sup_eq_of_isSup (isDirected_scottNatMono ha_mono)
        ⟨⟨fun m ↦ (ha_ge (Nat.le_max_right m n)) ▸ ha_mono (Nat.le_max_left m n)⟩,
         fun u hu ↦ (ha_ge (Nat.le_refl n)) ▸ hu.ub n⟩
    have hc1 : ((piPrime D₀ h₀ (n + 1)).toFun ((epsPrimeInfty D₀ h₀).toFun σ)).toFun x =
        (((epsPrimeInfty D₀ h₀).toFun σ).toFun τ).coord n :=
      (piPrime_succ_apply D₀ h₀ n ((epsPrimeInfty D₀ h₀).toFun σ) x).trans
        (piInfty_apply S n _)
    have hc2 : (((epsPrimeInfty D₀ h₀).toFun σ).toFun τ).coord n =
        ((scottDInfty D₀ h₀).sup
          (fun m : ℕ ↦ (epsInfty S m).toFun ((scottCoordFun σ m).toFun (τ.coord m)))
          (isDirected_epsPrimeInfty_eval D₀ h₀ σ τ)).coord n :=
      congrArg (fun v : (scottDInfty D₀ h₀).carrier ↦ v.coord n)
        (epsPrimeInfty_apply_eq_sup D₀ h₀ σ τ)
    have hc3 : ((scottDInfty D₀ h₀).sup
          (fun m : ℕ ↦ (epsInfty S m).toFun ((scottCoordFun σ m).toFun (τ.coord m)))
          (isDirected_epsPrimeInfty_eval D₀ h₀ σ τ)).coord n =
        (scottTowerObj D₀ n).sup a (isDirected_scottNatMono ha_mono) :=
      (dInftyDCPO_sup_coord S _ (isDirected_epsPrimeInfty_eval D₀ h₀ σ τ) n).trans
        ((scottTowerObj D₀ n).sup_congr _ _ fun _ ↦ rfl)
    exact hc1.trans (hc2.trans (hc3.trans hsup))
  refine DInftyElem.ext fun (r : ℕ) ↦ ?_
  cases r with
  | zero =>
    calc
      ρ.coord (0 : ℕ)
        = (S.ep ⟨Nat.zero_le 1⟩).proj.toFun (ρ.coord (1 : ℕ)) :=
          (ρ.compat ⟨Nat.zero_le 1⟩).symm
      _ = (S.ep ⟨Nat.zero_le 1⟩).proj.toFun (σ.coord (1 : ℕ)) :=
          congrArg (S.ep ⟨Nat.zero_le 1⟩).proj.toFun (hsucc 0)
      _ = σ.coord (0 : ℕ) :=
          σ.compat ⟨Nat.zero_le 1⟩
  | succ n =>
    exact hsucc n

/-- Right inverse identity `ε'_∞ (π'_∞ f) = f`. -/
@[constructive_zf]
theorem epsPrimeInfty_piPrimeInfty (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (f : (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)).carrier) :
    (epsPrimeInfty D₀ h₀).toFun ((piPrimeInfty D₀ h₀).toFun f) = f := by
  refine ContinuousHom.ext fun τ ↦ ?_
  let S := scottSystem D₀ h₀
  let δ : ℕ → (scottDInfty D₀ h₀).carrier → (scottDInfty D₀ h₀).carrier :=
    fun n x ↦ (epsInfty S n).toFun (x.coord n)
  have hδ_defl : ∀ n x, (scottDInfty D₀ h₀).le (δ n x) x := fun n x ↦ by
    have h1 : (epInfty S n).emb.toFun ((epInfty S n).proj.toFun x) = δ n x :=
      (scott_epInfty_emb_apply D₀ h₀ n _).trans
        (congrArg (epsInfty S n).toFun (scott_epInfty_proj_apply D₀ h₀ n x))
    have hd : (scottDInfty D₀ h₀).le
        ((epInfty S n).emb.toFun ((epInfty S n).proj.toFun x)) x :=
      (epInfty S n).defl.defl x
    exact h1 ▸ hd
  have hδ_mono_arg : ∀ n {x y}, (scottDInfty D₀ h₀).le x y →
      (scottDInfty D₀ h₀).le (δ n x) (δ n y) := fun n {_ _} hxy ↦
    (epsInfty S n).mono.mono (hxy.le_at n)
  have hδ_mono_idx : ∀ {n m : ℕ} (_ : n ≤ m) (x : (scottDInfty D₀ h₀).carrier),
      (scottDInfty D₀ h₀).le (δ n x) (δ m x) := fun h x ↦
    epsInfty_coord_mono S x ⟨h⟩
  let b : ℕ → (scottDInfty D₀ h₀).carrier := fun n ↦ δ n (f.toFun (δ n τ))
  have hb_eq : ∀ n : ℕ,
      (epsInfty S n).toFun
        ((scottCoordFun ((piPrimeInfty D₀ h₀).toFun f) n).toFun (τ.coord n)) = b n := fun n ↦
    (congrArg (epsInfty S n).toFun
        (congrFun (congrArg ContinuousHom.toFun (piPrimeInfty_coord D₀ h₀ f (n + 1)))
          (τ.coord n))).trans
      ((congrArg (epsInfty S n).toFun (piPrime_succ_apply D₀ h₀ n f (τ.coord n))).trans
        (congrArg (epsInfty S n).toFun (piInfty_apply S n _)))
  have hdir_b : IsDirected (P := (scottDInfty D₀ h₀).toPoset) b :=
    isDirected_scottNatMono fun {n m} hnm ↦
      (scottDInfty D₀ h₀).le_trans
        (hδ_mono_arg n (f.mono.mono (hδ_mono_idx hnm τ)))
        (hδ_mono_idx hnm (f.toFun (δ m τ)))
  have hsup_eq : (scottDInfty D₀ h₀).sup b hdir_b = f.toFun τ := by
    refine (scottDInfty D₀ h₀).le_antisymm ?_ ?_
    · exact (scottDInfty D₀ h₀).sup_le b hdir_b fun n ↦
        (scottDInfty D₀ h₀).le_trans (hδ_defl n (f.toFun (δ n τ))) (f.mono.mono (hδ_defl n τ))
    · have h1 := f.continuous.preservesSup (fun n : ℕ ↦ δ n τ) (isDirected_epsInfty_coord S τ)
      have heq : (scottDInfty D₀ h₀).sup (fun n : ℕ ↦ δ n τ)
          (isDirected_epsInfty_coord S τ) = τ :=
        dInfty_eq_sup_epsInfty S τ
      have hfSup : IsSup (P := (scottDInfty D₀ h₀).toPoset) (fun n : ℕ ↦ f.toFun (δ n τ))
          (f.toFun τ) :=
        Eq.ndrec (motive := fun z ↦ IsSup (P := (scottDInfty D₀ h₀).toPoset)
          (fun n : ℕ ↦ f.toFun (δ n τ)) (f.toFun z)) h1 heq
      refine hfSup.least _ ⟨fun (n : ℕ) ↦ ?_⟩
      refine (dInfty_isSup_epsInfty S (f.toFun (δ n τ))).least _ ⟨fun (m : ℕ) ↦ ?_⟩
      have hle1 : (scottDInfty D₀ h₀).le
          (δ m (f.toFun (δ n τ))) (δ m (f.toFun (δ (max m n) τ))) :=
        hδ_mono_arg m (f.mono.mono (hδ_mono_idx (Nat.le_max_right m n) τ))
      have hle2 : (scottDInfty D₀ h₀).le
          (δ m (f.toFun (δ (max m n) τ))) (δ (max m n) (f.toFun (δ (max m n) τ))) :=
        hδ_mono_idx (Nat.le_max_left m n) (f.toFun (δ (max m n) τ))
      exact (scottDInfty D₀ h₀).le_trans hle1
        ((scottDInfty D₀ h₀).le_trans hle2 ((scottDInfty D₀ h₀).le_sup b hdir_b (max m n)))
  exact (epsPrimeInfty_apply_eq_sup D₀ h₀ ((piPrimeInfty D₀ h₀).toFun f) τ).trans
    (((scottDInfty D₀ h₀).sup_congr _ hdir_b hb_eq).trans hsup_eq)

/-- Scott's isomorphism `D_∞ ≃ D_∞^{D_∞}` for any pointed `D₀ : DCPO.{0, 1, 1}`. -/
def scottDInfty_iso_selfExp (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    ContinuousIso (scottDInfty D₀ h₀)
      (expDCPO (scottDInfty D₀ h₀) (scottDInfty D₀ h₀)) where
  toHom := epsPrimeInfty D₀ h₀
  invHom := piPrimeInfty D₀ h₀
  left_inv := piPrimeInfty_epsPrimeInfty D₀ h₀
  right_inv := epsPrimeInfty_piPrimeInfty D₀ h₀

/-- Forward map of `scottDInfty_iso_selfExp`. -/
@[simp, constructive_zf]
theorem scottDInfty_iso_selfExp_toHom (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    (scottDInfty_iso_selfExp D₀ h₀).toHom = epsPrimeInfty D₀ h₀ := by
  rfl

/-- Inverse map of `scottDInfty_iso_selfExp`. -/
@[simp, constructive_zf]
theorem scottDInfty_iso_selfExp_invHom (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀) :
    (scottDInfty_iso_selfExp D₀ h₀).invHom = piPrimeInfty D₀ h₀ := by
  rfl

/-! ### Nontriviality of `D_∞` -/

/-- The `n`-th coordinate of `ε_{0, ∞}(x₀)` is `ε_{0, n}(x₀)`. -/
@[constructive_zf]
theorem scottDInfty_epsInfty_zero_coord (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (x₀ : D₀.carrier) (n : ℕ) :
    ((epsInfty (scottSystem D₀ h₀) (0 : ℕ)).toFun x₀).coord n =
      (scottTowerEP D₀ h₀ (Nat.zero_le n)).emb.toFun x₀ :=
  epsInfty_coord_of_le (scottSystem D₀ h₀) ⟨Nat.zero_le n⟩ x₀

/-- If `D₀` has a non-bottom element `x₀ ≠ ⊥_{D₀}`, then `ε_{0, ∞}(x₀) ≠ ⊥_{D_∞}` in `D_∞`. -/
@[constructive_zf]
theorem scottDInfty_nontrivial (D₀ : DCPO.{0, 1, 1}) (h₀ : IsPointed D₀)
    (x₀ : D₀.carrier) (hx : x₀ ≠ h₀.bot) :
    (epsInfty (scottSystem D₀ h₀) (0 : ℕ)).toFun x₀ ≠ (scottDInfty_isPointed D₀ h₀).bot := by
  intro h
  have h0 : ((epsInfty (scottSystem D₀ h₀) (0 : ℕ)).toFun x₀).coord (0 : ℕ) =
      ((scottDInfty_isPointed D₀ h₀).bot).coord (0 : ℕ) :=
    congrArg (fun σ : (scottDInfty D₀ h₀).carrier ↦ σ.coord (0 : ℕ)) h
  exact hx ((epsInfty_coord_self (scottSystem D₀ h₀) (0 : ℕ) x₀).symm.trans h0)

/-! ### Specialization to `D₀ = ℒ_{U_0}(1_{U_0})` and unconditional `propDCPO` witness -/

/-- Scott's model `D_∞` built from `D₀ = ℒ_{U_0}(1_{U_0})` under `TypePropExt.{0}`. -/
@[expose] def scottModel (hpe : TypePropExt.{0}) : DCPO.{0, 1, 1} :=
  scottDInfty (liftingDCPO hpe PUnit.{1}) (liftingDCPO_isPointed hpe PUnit.{1})

/-- `scottModel hpe` is pointed. -/
@[expose] def scottModel_isPointed (hpe : TypePropExt.{0}) : IsPointed (scottModel hpe) :=
  scottDInfty_isPointed (liftingDCPO hpe PUnit.{1}) (liftingDCPO_isPointed hpe PUnit.{1})

/-- `scottModel hpe` is isomorphic to its self-exponential. -/
def scottModel_iso_selfExp (hpe : TypePropExt.{0}) :
    ContinuousIso (scottModel hpe) (expDCPO (scottModel hpe) (scottModel hpe)) :=
  scottDInfty_iso_selfExp (liftingDCPO hpe PUnit.{1}) (liftingDCPO_isPointed hpe PUnit.{1})

/-- `scottModel hpe` is nontrivial: `ε_{0, ∞}(η(⋆)) ≠ ⊥`. -/
@[constructive_zf]
theorem scottModel_nontrivial (hpe : TypePropExt.{0}) :
    (epsInfty (scottSystem (liftingDCPO hpe PUnit.{1})
      (liftingDCPO_isPointed hpe PUnit.{1})) (0 : ℕ)).toFun (liftingEta PUnit.unit) ≠
      (scottModel_isPointed hpe).bot :=
  scottDInfty_nontrivial (liftingDCPO hpe PUnit.{1}) (liftingDCPO_isPointed hpe PUnit.{1})
    (liftingEta PUnit.unit) (lifting_punit_nontrivial hpe)

/-- Unconditional constructive Scott model built from `propDCPO`, requiring zero `TypePropExt`. -/
@[expose] def propScottModel : DCPO.{0, 1, 1} :=
  scottDInfty propDCPO propDCPO_isPointed

/-- `propScottModel` is pointed. -/
@[expose] def propScottModel_isPointed : IsPointed propScottModel :=
  scottDInfty_isPointed propDCPO propDCPO_isPointed

/-- `propScottModel` is isomorphic to its self-exponential without `TypePropExt`. -/
def propScottModel_iso_selfExp :
    ContinuousIso propScottModel (expDCPO propScottModel propScottModel) :=
  scottDInfty_iso_selfExp propDCPO propDCPO_isPointed

/-- `propScottModel` is nontrivial without `TypePropExt`: `ε_{0, ∞}(⊤) ≠ ⊥`. -/
@[constructive_zf]
theorem propScottModel_nontrivial :
    (epsInfty (scottSystem propDCPO propDCPO_isPointed) (0 : ℕ)).toFun (ULift.up True) ≠
      propScottModel_isPointed.bot :=
  scottDInfty_nontrivial propDCPO propDCPO_isPointed (ULift.up True) propDCPO_nontrivial

end Papers.arxiv_2008_01422

end
