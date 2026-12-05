module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciarán Dunne, J. B. Wells, Fairouz
   Kamareddine, "Adding an Abstraction Barrier to ZF Set Theory", arXiv:2005.13954,
   https://arxiv.org/abs/2005.13954. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.FirstOrder.Interpretation
public import Mathlib.ModelTheory.Satisfiability
public import Papers.arxiv_2005_13954.Hierarchy
public import Papers.arxiv_2005_13954.ZFP
import Mathlib.Tactic.FinCases

/-!
# Interpreting ZFP in ZF and Relative Consistency

This module formalizes Section 4.2 (`sec:interpreting-zfp-zf`, L1410–1555) of
Ciarán Dunne, J. B. Wells, and Fairouz Kamareddine,
*Adding an Abstraction Barrier to ZF Set Theory* (`arXiv:2005.13954`).

Using the upstream `Cslib.Logic.FO.Interpretation` carrier (`CslibFrontier`), we package the
cumulative hierarchy `W` and interpreted relations `∈̂`, `π̂₁`, `π̂₂` from `Hierarchy.lean` as a
first-order interpretation `zfpInterpretation : Interpretation L_ZF L_ZFP Unit`, define the
exact syntactic translation `φ ↦ φ*` on definite-description formulas (Definition 4.7), prove
all 11 translated ZFP axioms (**S1–S6**, **P1–P5**) in any model `M ⊨ ZF`, and deduce the
relative consistency of `ZFP` with respect to `ZF`.

## Main definitions

* `zfpInterpretation`: First-order interpretation of `L_ZFP` in `L_ZF` of dimension `Unit`.
* `translateTerm`, `translateFormula`: **Definition 4.7** (`def:translation`) recursive
  translation `X ↦ X*` and `φ ↦ φ*` on terms and formulas with definite descriptions.

## Main results

* `realize_translateFormula`: Semantic correspondence between `φ*` in `M ⊨ ZF` and `φ` in
  `zfpInterpretation.Model M`.
* `translation_existential`: **Lemma 4.8** (`lem:translation-existential`).
* `u_set_pair`, `u_set_set`: **Lemma 4.9** (`lem:u_set`).
* `translation_zfpS3_powerSet`: **Lemma 4.11** (translation of ZFP Power Set holds in ZF).
* `translation_zfp_axioms`, `model_zfp_of_model_zf`: **Theorem 4.10** (for every ZFP axiom
  `φ`, its translation `φ*` holds in every model `M ⊨ ZF`, so `zfpInterpretation.Model M ⊨ ZFP`).
* `zfp_isSatisfiable_of_zf_isSatisfiable`: Relative consistency (`ZF.IsSatisfiable →
  ZFP.IsSatisfiable`).
-/

public section

namespace Papers.arxiv_2005_13954

open FirstOrder Language Cslib.Logic.FO

/-! ### Upstream `Cslib.Logic.FO.Interpretation` of `L_ZFP` in `L_ZF` -/

/-- First-order interpretation of `L_ZFP` in `L_ZF` with domain `H(x)` (`isInWF`) and binary
relations `∈̂`, `π̂₁`, `π̂₂` (`zinF`, `zplF`, `zprF`). -/
noncomputable def zfpInterpretation : Interpretation L_ZF L_ZFP Unit where
  domain := isInWF ()
  rel {n} r :=
    match n, r with
    | 2, .mem => zinF (0, ()) (1, ())
    | 2, .proj1 => zplF (0, ()) (1, ())
    | 2, .proj2 => zprF (0, ()) (1, ())
    | 0, r => Empty.elim r
    | 1, r => Empty.elim r
    | _ + 3, r => Empty.elim r

section InterpretedModel

variable {M : Type*} [L_ZF.Structure M] [hZF : M ⊨ ZF]

/-- Extracts the underlying element of `M` from an element of `zfpInterpretation.Model M`. -/
def valW (x : zfpInterpretation.Model M) : M :=
  x.1 ()

/-- Packages an element `x : M` satisfying `H(x)` into `zfpInterpretation.Model M`. -/
noncomputable def mkW (x : M) (hx : zfInW x) : zfpInterpretation.Model M :=
  Interpretation.Model.mk (fun _ ↦ x) (by simpa [zfpInterpretation] using hx)

theorem valW_inW (x : zfpInterpretation.Model M) : zfInW (valW x) := by
  have hx := x.2
  simpa [zfpInterpretation, valW] using hx

@[simp]
theorem valW_mkW (x : M) (hx : zfInW x) : valW (mkW x hx) = x := by
  rw [valW, mkW, Interpretation.Model.val_mk]

omit hZF in
theorem valW_injective : Function.Injective (valW (M := M)) := by
  intro x y h
  refine Interpretation.Model.ext (funext fun u ↦ ?_)
  cases u
  exact h

omit hZF in
@[simp]
theorem valW_inj {x y : zfpInterpretation.Model M} : valW x = valW y ↔ x = y :=
  valW_injective.eq_iff

@[simp]
theorem mkW_valW (x : zfpInterpretation.Model M) : mkW (valW x) (valW_inW x) = x :=
  valW_injective (valW_mkW _ _)

@[simp]
theorem zfpMem_model (x y : zfpInterpretation.Model M) :
    zfpMem x y ↔ zin (valW x) (valW y) := by
  rw [zfpMem_iff_relMap]
  have h := Interpretation.relMap_model (I := zfpInterpretation) (M := M) (n := 2)
    (ZfpRel.mem : L_ZFP.Relations 2) ![x, y]
  simpa [zfpInterpretation, valW] using h

@[simp]
theorem zfpProj1_model (x y : zfpInterpretation.Model M) :
    zfpProj1 x y ↔ zpl (valW x) (valW y) := by
  rw [zfpProj1_iff_relMap]
  have h := Interpretation.relMap_model (I := zfpInterpretation) (M := M) (n := 2)
    (ZfpRel.proj1 : L_ZFP.Relations 2) ![x, y]
  simpa [zfpInterpretation, valW] using h

@[simp]
theorem zfpProj2_model (x y : zfpInterpretation.Model M) :
    zfpProj2 x y ↔ zpr (valW x) (valW y) := by
  rw [zfpProj2_iff_relMap]
  have h := Interpretation.relMap_model (I := zfpInterpretation) (M := M) (n := 2)
    (ZfpRel.proj2 : L_ZFP.Relations 2) ![x, y]
  simpa [zfpInterpretation, valW] using h

end InterpretedModel

/-! ### Definition 4.7 (`def:translation`): Translation `φ ↦ φ*` on `DescFormula` -/

/-- `DescFormula` encoding `H(X)` for an arbitrary `ZF` term `X` (evaluates to `False` if `X`
is undefined). -/
noncomputable def inWDesc {n : ℕ} (X : DescTerm Unit n) : DescFormula Unit n :=
  DescFormula.ex (DescFormula.and
    (DescFormula.eq (.var 0) X.shift)
    ((ofFOFormula (isInWF (0 : Fin 1))).map ![0]))

private noncomputable def binRelDesc {n : ℕ} (rF : L_ZF.Formula (Fin 2))
    (X Y : DescTerm Unit n) : DescFormula Unit n :=
  DescFormula.ex (DescFormula.ex
    (DescFormula.and (DescFormula.eq (.var 1) X.shift.shift)
      (DescFormula.and (DescFormula.eq (.var 0) Y.shift.shift)
        ((ofFOFormula rF).map ![1, 0]))))

/-- `DescFormula` encoding `X ∈̂ Y` for arbitrary `ZF` terms `X, Y`. -/
noncomputable def zinDesc {n : ℕ} (X Y : DescTerm Unit n) : DescFormula Unit n :=
  binRelDesc (zinF (0 : Fin 2) 1) X Y

/-- `DescFormula` encoding `X π̂₁ Y` for arbitrary `ZF` terms `X, Y`. -/
noncomputable def zplDesc {n : ℕ} (X Y : DescTerm Unit n) : DescFormula Unit n :=
  binRelDesc (zplF (0 : Fin 2) 1) X Y

/-- `DescFormula` encoding `X π̂₂ Y` for arbitrary `ZF` terms `X, Y`. -/
noncomputable def zprDesc {n : ℕ} (X Y : DescTerm Unit n) : DescFormula Unit n :=
  binRelDesc (zprF (0 : Fin 2) 1) X Y

mutual
  /-- **Definition 4.7 (`def:translation`, L1415–1437)**: Translation `X ↦ X*` on ZFP terms:
  `x* := x` and `(ι x : φ)* := ι x : H(x) ∧ φ*`. -/
  noncomputable def translateTerm {n : ℕ} : DescTerm ZfpRel n → DescTerm Unit n
    | .var i => .var i
    | .iota φ => .iota (DescFormula.and (inWDesc (.var 0)) (translateFormula φ))

  /-- **Definition 4.7 (`def:translation`, L1415–1437)**: Translation `φ ↦ φ*` on ZFP formulas:
  replaces `∈`, `π₁`, `π₂` with `∈̂`, `π̂₁`, `π̂₂`, preserves `=`, `→`, `¬`, and restricts
  quantifiers to `H`: `(∀ x : φ)* := ∀ x : H(x) → φ*`. -/
  noncomputable def translateFormula {n : ℕ} : DescFormula ZfpRel n → DescFormula Unit n
    | .atom .eq X Y => .atom .eq (translateTerm X) (translateTerm Y)
    | .atom (.rel .mem) X Y => zinDesc (translateTerm X) (translateTerm Y)
    | .atom (.rel .proj1) X Y => zplDesc (translateTerm X) (translateTerm Y)
    | .atom (.rel .proj2) X Y => zprDesc (translateTerm X) (translateTerm Y)
    | .imp φ ψ => .imp (translateFormula φ) (translateFormula ψ)
    | .not φ => .not (translateFormula φ)
    | .all φ => .all ((inWDesc (.var 0)).imp (translateFormula φ))
end

section TranslationSemantics

variable {M : Type*} [L_ZF.Structure M] [hZF : M ⊨ ZF]

@[simp]
theorem realize_inWDesc {n : ℕ} (X : DescTerm Unit n) (v : Fin n → M) :
    (inWDesc X).Realize v ↔
      match evalTerm X v with
      | some x => zfInW x
      | none => False := by
  simp only [inWDesc, DescFormula.realize_ex, DescFormula.realize_and, DescFormula.realize_eq,
    evalTerm_var, evalTerm_shift, DescFormula.realize_map, realize_ofFOFormula, realize_isInWF,
    Fin.cons_zero]
  have hcomp : ∀ u : M, (Fin.cons u v ∘ ![0] : Fin 1 → M) 0 = u := fun _ ↦ rfl
  simp_rw [hcomp]
  cases evalTerm X v with
  | none => simp
  | some x => simp

omit hZF in
private theorem realize_binRelDesc {n : ℕ} (rF : L_ZF.Formula (Fin 2)) (rel : M → M → Prop)
    (hr : ∀ v : Fin 2 → M, rF.Realize v ↔ rel (v 0) (v 1))
    (X Y : DescTerm Unit n) (v : Fin n → M) :
    (binRelDesc rF X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => rel x y
      | _, _ => False := by
  simp only [binRelDesc, DescFormula.realize_ex, DescFormula.realize_and, DescFormula.realize_eq,
    evalTerm_var, evalTerm_shift, DescFormula.realize_map, realize_ofFOFormula, hr,
    Fin.cons_zero, Fin.cons_one]
  have h0 : ∀ u w : M, (Fin.cons w (Fin.cons u v) ∘ ![1, 0] : Fin 2 → M) 0 = u := fun _ _ ↦ rfl
  have h1 : ∀ u w : M, (Fin.cons w (Fin.cons u v) ∘ ![1, 0] : Fin 2 → M) 1 = w := fun _ _ ↦ rfl
  simp_rw [h0, h1]
  cases evalTerm X v <;> cases evalTerm Y v <;> simp

@[simp]
theorem realize_zinDesc {n : ℕ} (X Y : DescTerm Unit n) (v : Fin n → M) :
    (zinDesc X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => zin x y
      | _, _ => False :=
  realize_binRelDesc _ zin (fun w ↦ realize_zinF (0 : Fin 2) 1 w) X Y v

@[simp]
theorem realize_zplDesc {n : ℕ} (X Y : DescTerm Unit n) (v : Fin n → M) :
    (zplDesc X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => zpl x y
      | _, _ => False :=
  realize_binRelDesc _ zpl (fun w ↦ realize_zplF (0 : Fin 2) 1 w) X Y v

@[simp]
theorem realize_zprDesc {n : ℕ} (X Y : DescTerm Unit n) (v : Fin n → M) :
    (zprDesc X Y).Realize v ↔
      match evalTerm X v, evalTerm Y v with
      | some x, some y => zpr x y
      | _, _ => False :=
  realize_binRelDesc _ zpr (fun w ↦ realize_zprF (0 : Fin 2) 1 w) X Y v

omit hZF in
private theorem valW_comp_finCons {n : ℕ} (x : zfpInterpretation.Model M)
    (v : Fin n → zfpInterpretation.Model M) :
    valW ∘ Fin.cons x v = Fin.cons (valW x) (valW ∘ v) := by
  funext i
  refine Fin.cases rfl (fun _ ↦ rfl) i

mutual
  /-- Term-level semantic correspondence for **Definition 4.7**: evaluating `t*` in `M` on
  elements of `W` matches evaluating `t` in `zfpInterpretation.Model M` (mapping `some x ↦
  some (valW x)` and `none ↦ none`). -/
  theorem evalTerm_translateTerm {n : ℕ} :
      (t : DescTerm ZfpRel n) → (v : Fin n → zfpInterpretation.Model M) →
      evalTerm (translateTerm t) (valW ∘ v) = (evalTerm t v).map valW
    | .var i, v => by
        simp [translateTerm]
    | .iota φ, v => by
        simp only [translateTerm]
        by_cases hu : ∃! x : zfpInterpretation.Model M, φ.Realize (Fin.cons x v)
        · rcases hu with ⟨x₀, hx₀, huniq⟩
          rw [evalTerm_iota_eq_some hx₀ huniq]
          simp only [Option.map_some]
          refine evalTerm_iota_eq_some ?_ ?_
          · simp only [DescFormula.realize_and, realize_inWDesc, evalTerm_var, Fin.cons_zero]
            refine ⟨valW_inW x₀, ?_⟩
            rw [← valW_comp_finCons]
            exact (realize_translateFormula φ (Fin.cons x₀ v)).2 hx₀
          · intro y hy
            simp only [DescFormula.realize_and, realize_inWDesc, evalTerm_var,
              Fin.cons_zero] at hy
            obtain ⟨hyW, hyφ⟩ := hy
            have hy' : φ.Realize (Fin.cons (mkW y hyW) v) := by
              refine (realize_translateFormula φ (Fin.cons (mkW y hyW) v)).1 ?_
              rwa [valW_comp_finCons, valW_mkW]
            have hmk : mkW y hyW = x₀ := huniq (mkW y hyW) hy'
            exact (valW_mkW y hyW).symm.trans (congrArg valW hmk)
        · rw [evalTerm_iota_eq_none hu]
          simp only [Option.map_none]
          refine evalTerm_iota_eq_none ?_
          rintro ⟨y₀, hy₀, huniq⟩
          simp only [DescFormula.realize_and, realize_inWDesc, evalTerm_var,
            Fin.cons_zero] at hy₀
          apply hu
          refine ⟨mkW y₀ hy₀.1, ?_, fun x hx ↦ ?_⟩
          · refine (realize_translateFormula φ (Fin.cons (mkW y₀ hy₀.1) v)).1 ?_
            rw [valW_comp_finCons, valW_mkW]
            exact hy₀.2
          · have hxe : valW x = y₀ := huniq (valW x) (by
              simp only [DescFormula.realize_and, realize_inWDesc, evalTerm_var, Fin.cons_zero]
              refine ⟨valW_inW x, ?_⟩
              rw [← valW_comp_finCons]
              exact (realize_translateFormula φ (Fin.cons x v)).2 hx)
            exact valW_injective (hxe.trans (valW_mkW y₀ hy₀.1).symm)
  termination_by t _ => t.size
  decreasing_by
    all_goals simp only [DescTerm.size]; omega

  /-- Formula-level semantic correspondence for **Definition 4.7**: for any ZFP formula `φ`
  (possibly with definite descriptions) and any assignment `v` into `zfpInterpretation.Model M`,
  `φ*` holds in `M` on `valW ∘ v` iff `φ` holds in `zfpInterpretation.Model M` on `v`. -/
  theorem realize_translateFormula {n : ℕ} :
      (φ : DescFormula ZfpRel n) → (v : Fin n → zfpInterpretation.Model M) →
      ((translateFormula φ).Realize (valW ∘ v) ↔ φ.Realize v)
    | .atom .eq X Y, v => by
        simp only [translateFormula, DescFormula.realize_atom, evalDescPred_eq]
        rw [evalTerm_translateTerm X v, evalTerm_translateTerm Y v]
        cases evalTerm X v <;> cases evalTerm Y v <;> simp
    | .atom (.rel .mem) X Y, v => by
        simp only [translateFormula, realize_zinDesc, DescFormula.realize_atom, evalDescPred_rel]
        rw [evalTerm_translateTerm X v, evalTerm_translateTerm Y v]
        cases evalTerm X v <;> cases evalTerm Y v <;>
          first | exact Iff.rfl | exact (zfpMem_model _ _).symm
    | .atom (.rel .proj1) X Y, v => by
        simp only [translateFormula, realize_zplDesc, DescFormula.realize_atom, evalDescPred_rel]
        rw [evalTerm_translateTerm X v, evalTerm_translateTerm Y v]
        cases evalTerm X v <;> cases evalTerm Y v <;>
          first | exact Iff.rfl | exact (zfpProj1_model _ _).symm
    | .atom (.rel .proj2) X Y, v => by
        simp only [translateFormula, realize_zprDesc, DescFormula.realize_atom, evalDescPred_rel]
        rw [evalTerm_translateTerm X v, evalTerm_translateTerm Y v]
        cases evalTerm X v <;> cases evalTerm Y v <;>
          first | exact Iff.rfl | exact (zfpProj2_model _ _).symm
    | .imp φ ψ, v => by
        simp only [translateFormula, DescFormula.realize_imp]
        rw [realize_translateFormula φ v, realize_translateFormula ψ v]
    | .not φ, v => by
        simp only [translateFormula, DescFormula.realize_not]
        rw [realize_translateFormula φ v]
    | .all φ, v => by
        simp only [translateFormula, DescFormula.realize_all, DescFormula.realize_imp,
          realize_inWDesc, evalTerm_var, Fin.cons_zero]
        constructor
        · intro h x
          have hx := h (valW x) (valW_inW x)
          rw [← valW_comp_finCons] at hx
          exact (realize_translateFormula φ (Fin.cons x v)).1 hx
        · intro h y hy
          have hx := (realize_translateFormula φ (Fin.cons (mkW y hy) v)).2 (h (mkW y hy))
          rwa [valW_comp_finCons, valW_mkW] at hx
  termination_by φ _ => φ.size
  decreasing_by
    all_goals simp only [DescFormula.size]; omega
end

/-- Sentence-level correspondence unifying `translateFormula` (Definition 4.7),
`elimSentence`, and upstream `Cslib.Logic.FO.Interpretation.onSentence`. -/
theorem models_translateFormula_iff (φ : DescFormula ZfpRel 0) :
    (translateFormula φ).Models M ↔ φ.Models (zfpInterpretation.Model M) := by
  have h := realize_translateFormula φ (Fin.elim0 : Fin 0 → zfpInterpretation.Model M)
  have h0 : valW ∘ (Fin.elim0 : Fin 0 → zfpInterpretation.Model M) = Fin.elim0 := by
    funext i; exact i.elim0
  rw [h0] at h
  rw [DescFormula.models_eq, DescFormula.models_eq]
  exact h

theorem models_onSentence_iff_translateFormula (φ : DescFormula ZfpRel 0) :
    M ⊨ zfpInterpretation.onSentence (elimSentence φ) ↔ (translateFormula φ).Models M := by
  rw [Interpretation.realize_onSentence, models_elimSentence, models_translateFormula_iff]

/-! ### Lemma 4.8 (`lem:translation-existential`) and Lemma 4.9 (`lem:u_set`) -/

/-- **Lemma 4.8 (`lem:translation-existential`, L1439–1447)**:
`(∃ x : φ)* ↔ (∃ x : H(x) ∧ φ*)`. -/
theorem translation_existential {n : ℕ} (φ : DescFormula ZfpRel (n + 1)) (v : Fin n → M) :
    (translateFormula (DescFormula.ex φ)).Realize v ↔
      ∃ x : M, zfInW x ∧ (translateFormula φ).Realize (Fin.cons x v) := by
  simp [DescFormula.ex_eq_not_all_not, translateFormula]

/-- **Lemma 4.9 (1) (`lem:u_set`, L1465–1472)**:
If `H(x)`, then `Pair(x)* ↔ ∃ a, b : x = ⟨1, ⟨a, b⟩⟩`. -/
theorem u_set_pair {x : M} (hx : zfInW x) :
    (translateFormula (zfpPairPredDesc (.var 0))).Realize ![x] ↔
      ∃ a b : M, x = zfKPair (zfOne M) (zfKPair a b) := by
  rw [zfpPairPredDesc_var, translation_existential]
  simp only [DescFormula.zfpProj1_eq_atom, translateFormula, translateTerm, realize_zplDesc,
    evalTerm_var, Fin.cons_zero, zpl_iff]
  constructor
  · rintro ⟨_, _, u, v, hxpair, _⟩
    exact ⟨u, v, hxpair⟩
  · rintro ⟨a, b, hxpair⟩
    have ha : zfInW a := zfInW_of_rel hx (Or.inr (Or.inl ⟨a, b, hxpair, rfl⟩))
    exact ⟨a, ha, a, b, hxpair, rfl⟩

/-- **Lemma 4.9 (2) (`lem:u_set`, L1465–1472)**:
If `H(x)`, then `Set(x)* ↔ ∃ y : x = ⟨0, y⟩`. -/
theorem u_set_set {x : M} (hx : zfInW x) :
    (translateFormula (zfpSetPredDesc (.var 0))).Realize ![x] ↔
      ∃ y : M, x = zfKPair (zfZero M) y := by
  have hnot : (translateFormula (zfpSetPredDesc (.var 0))).Realize ![x] ↔
      ¬ (translateFormula (zfpPairPredDesc (.var 0))).Realize ![x] := by
    rw [zfpSetPredDesc_eq_not, translateFormula, DescFormula.realize_not]
  rw [hnot, u_set_pair hx]
  constructor
  · intro hnp
    obtain ⟨α, hα, hxα⟩ := hx
    obtain ⟨_, _, _, hcases⟩ := zset_or_zpair hα hxα
    rcases hcases with ⟨x', hx', _⟩ | ⟨a, b, hx', _, _⟩
    · exact ⟨x', hx'⟩
    · exact absurd ⟨a, b, hx'⟩ hnp
  · rintro ⟨y, rfl⟩ ⟨a, b, hpair⟩
    exact zfZero_ne_zfOne (zfKPair_inj.1 hpair).1

/-- Characterization of `zfpIsPair` in `zfpInterpretation.Model M` via Lemma 4.9. -/
theorem zfpIsPair_model_iff (x : zfpInterpretation.Model M) :
    zfpIsPair x ↔ ∃ a b : M, valW x = zfKPair (zfOne M) (zfKPair a b) := by
  have h := realize_translateFormula (zfpPairPredDesc (.var 0)) ![x]
  have hcomp : valW ∘ ![x] = ![valW x] := by funext i; fin_cases i; rfl
  rw [hcomp, u_set_pair (valW_inW x)] at h
  simpa [zfpIsPair_iff] using h.symm

/-- Characterization of `zfpIsSet` in `zfpInterpretation.Model M` via Lemma 4.9. -/
theorem zfpIsSet_model_iff (x : zfpInterpretation.Model M) :
    zfpIsSet x ↔ ∃ y : M, valW x = zfKPair (zfZero M) y := by
  have h := realize_translateFormula (zfpSetPredDesc (.var 0)) ![x]
  have hcomp : valW ∘ ![x] = ![valW x] := by funext i; fin_cases i; rfl
  rw [hcomp, u_set_set (valW_inW x)] at h
  simpa [zfpIsSet_iff, zfpIsPair_iff] using h.symm

/-! ### Helper Constructors for Elements of `W` -/

private theorem kpair_zero_inW {y α : M} (hα : zfIsOrd α) (hy : zfSubset y (zfW α)) :
    zfInW (zfKPair (zfZero M) y) :=
  ⟨zfSucc α, zfIsOrd_succ hα, zfKPair_zero_mem_zfW_succ hα hy⟩

private theorem kpair_one_inW {a b α : M} (hα : zfIsOrd α)
    (ha : zfMem a (zfW α)) (hb : zfMem b (zfW α)) :
    zfInW (zfKPair (zfOne M) (zfKPair a b)) :=
  ⟨zfSucc α, zfIsOrd_succ hα, zfKPair_one_mem_zfW_succ hα ha hb⟩

private theorem empty_mset_inW : zfInW (zfKPair (zfZero M) (zfEmpty M)) :=
  kpair_zero_inW zfIsOrd_empty (fun _ h ↦ absurd h (not_zfMem_zfEmpty _))

/-! ### Lemma 4.11 (Power Set Translation) and All 11 ZFP Axioms (Theorem 4.10) -/

/-- **Lemma 4.11 (L1486–1555)**: The translation of ZFP's Power Set axiom (**S3**) holds in
every model `M ⊨ ZF`, constructed via `y = ⟨0, {0} × P(x')⟩ ∈ W_{α⁺⁺}` exactly as in the
paper's proof. -/
theorem translation_zfpS3_powerSet :
    (translateFormula zfpS3PowerSetDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpS3]
  intro x hxset
  obtain ⟨x', hx'eq⟩ := (zfpIsSet_model_iff x).1 hxset
  obtain ⟨α, hαord, hxα⟩ := valW_inW x
  have hxα_succ : zfMem (valW x) (zfW (zfSucc α)) :=
    W_subset_of_le hαord (zfIsOrd_succ hαord)
      ⟨Or.inl (zfMem_zfSucc.2 (Or.inr rfl)), hαord, zfIsOrd_succ hαord⟩ _ hxα
  obtain ⟨β, hβord, hβlt, hcases⟩ := zset_or_zpair (zfIsOrd_succ hαord) hxα_succ
  have hx'_sub_Wα : zfSubset x' (zfW α) := by
    have hβleα : zfOrdLe β α := ⟨zfMem_zfSucc.1 hβlt, hβord, hαord⟩
    rcases hcases with ⟨x'', hx'', hx''sub⟩ | ⟨a, b, hpair, _, _⟩
    · obtain ⟨_, rfl⟩ := zfKPair_inj.1 (hx'eq.symm.trans hx'')
      exact fun u hu ↦ W_subset_of_le hβord hαord hβleα u (hx''sub u hu)
    · exact absurd (zfKPair_inj.1 (hx'eq.symm.trans hpair)).1 zfZero_ne_zfOne
  -- Candidate `y = ⟨0, y'⟩` where `y' = {0} × P(x')` (L1516)
  let y' : M := zfProd (zfSingleton (zfZero M)) (zfPowerset x')
  have hy'_sub : zfSubset y' (zfW (zfSucc α)) := by
    intro u hu
    obtain ⟨t, ht, z', hz', rfl⟩ := zfMem_zfProd.1 hu
    have ht0 : t = zfZero M := zfMem_zfSingleton.1 ht
    subst ht0
    have hz'_sub_Wα : zfSubset z' (zfW α) := fun w hw ↦ hx'_sub_Wα w (zfMem_zfPowerset.1 hz' w hw)
    exact zfKPair_zero_mem_zfW_succ hαord hz'_sub_Wα
  have hyW : zfInW (zfKPair (zfZero M) y') := kpair_zero_inW (zfIsOrd_succ hαord) hy'_sub
  refine ⟨mkW (zfKPair (zfZero M) y') hyW, fun z ↦ ?_⟩
  rw [zfpMem_model, valW_mkW]
  simp only [zin_iff, zfpSubset_iff, zfpIsSet_model_iff, zfpMem_model]
  constructor
  · rintro ⟨w, hw, hzw⟩
    obtain ⟨_, rfl⟩ := zfKPair_inj.1 hw
    obtain ⟨t, ht, z', hz', hzeq⟩ := zfMem_zfProd.1 hzw
    have ht0 : t = zfZero M := zfMem_zfSingleton.1 ht
    subst ht0
    refine ⟨⟨z', hzeq⟩, ⟨x', hx'eq⟩, fun c hc ↦ ?_⟩
    obtain ⟨u, hu, hcu⟩ := hc
    obtain ⟨_, rfl⟩ := zfKPair_inj.1 (hzeq.symm.trans hu)
    exact ⟨x', hx'eq, zfMem_zfPowerset.1 hz' (valW c) hcu⟩
  · rintro ⟨⟨z', hzeq⟩, _, hsub⟩
    refine ⟨y', rfl, zfMem_zfProd.2 ⟨zfZero M, zfMem_zfSingleton.2 rfl, z', ?_, hzeq⟩⟩
    refine zfMem_zfPowerset.2 fun u hu ↦ ?_
    have huW : zfInW u := zfInW_of_rel (valW_inW z) (Or.inl ⟨z', hzeq, hu⟩)
    obtain ⟨v, hv, huv⟩ := hsub (mkW u huW) ⟨z', hzeq, hu⟩
    obtain ⟨_, rfl⟩ := zfKPair_inj.1 (hx'eq.symm.trans hv)
    exact huv

/-- **Theorem 4.10, S1**: Translation of Set Extensionality holds in every `M ⊨ ZF`. -/
theorem translation_zfpS1_extensionality :
    (translateFormula zfpS1ExtensionalityDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpS1]
  intro x y hxset hyset hmem
  obtain ⟨x', hx'⟩ := (zfpIsSet_model_iff x).1 hxset
  obtain ⟨y', hy'⟩ := (zfpIsSet_model_iff y).1 hyset
  apply valW_injective
  rw [hx', hy']
  congr 1
  refine zf_ext fun a ↦ ⟨fun hax' ↦ ?_, fun hay' ↦ ?_⟩
  · have haW : zfInW a := zfInW_of_rel (valW_inW x) (Or.inl ⟨x', hx', hax'⟩)
    have h1 : zfpMem (mkW a haW) x := (zfpMem_model _ _).2 ⟨x', hx', hax'⟩
    obtain ⟨w, hw, haw⟩ := (zfpMem_model _ _).1 ((hmem (mkW a haW)).1 h1)
    obtain ⟨_, rfl⟩ := zfKPair_inj.1 (hy'.symm.trans hw)
    exact haw
  · have haW : zfInW a := zfInW_of_rel (valW_inW y) (Or.inl ⟨y', hy', hay'⟩)
    have h1 : zfpMem (mkW a haW) y := (zfpMem_model _ _).2 ⟨y', hy', hay'⟩
    obtain ⟨w, hw, haw⟩ := (zfpMem_model _ _).1 ((hmem (mkW a haW)).2 h1)
    obtain ⟨_, rfl⟩ := zfKPair_inj.1 (hx'.symm.trans hw)
    exact haw

/-- **Theorem 4.10, S2**: Translation of Union holds in every `M ⊨ ZF`. -/
theorem translation_zfpS2_union :
    (translateFormula zfpS2UnionDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpS2]
  intro x hxset
  obtain ⟨x', hx'⟩ := (zfpIsSet_model_iff x).1 hxset
  obtain ⟨α, hαord, hxα⟩ := valW_inW x
  -- Define `y' = {a ∈ W_α | ∃ z ∈ x', a ∈̂ z}` by Specification
  let unionElemF : L_ZF.Formula (Fin 1 ⊕ Unit) :=
    ex₁ (memF none (some (.inl 0)) ⊓ zinF (some (.inr ())) none)
  obtain ⟨y', hy'⟩ := zf_specification_n unionElemF ![x'] (zfW α)
  have hy'_sub : zfSubset y' (zfW α) := fun a ha ↦ ((hy' a).1 ha).1
  have hyW : zfInW (zfKPair (zfZero M) y') := kpair_zero_inW hαord hy'_sub
  refine ⟨mkW (zfKPair (zfZero M) y') hyW, fun a ↦ ?_⟩
  rw [zfpMem_model, valW_mkW]
  simp only [zin_iff, zfpMem_model]
  constructor
  · rintro ⟨w, hw, haw⟩
    obtain ⟨_, rfl⟩ := zfKPair_inj.1 hw
    obtain ⟨_, hbody⟩ := (hy' (valW a)).1 haw
    simp only [unionElemF, realize_ex₁, Formula.realize_inf, realize_memF, realize_zinF,
      Option.elim'_none, Option.elim'_some, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero] at hbody
    obtain ⟨z, hzx', haz⟩ := hbody
    have hzW : zfInW z := zfInW_of_rel (valW_inW x) (Or.inl ⟨x', hx', hzx'⟩)
    exact ⟨mkW z hzW, ⟨x', hx', hzx'⟩, haz⟩
  · rintro ⟨z, ⟨w, hw, hzw⟩, haz⟩
    obtain ⟨_, rfl⟩ := zfKPair_inj.1 (hx'.symm.trans hw)
    refine ⟨y', rfl, (hy' (valW a)).2 ⟨?_, ?_⟩⟩
    · obtain ⟨β, hβord, hβα, hzβ⟩ := prev_tier_rel hαord hxα (Or.inl ⟨x', hx', hzw⟩)
      obtain ⟨γ, hγord, hγβ, haγ⟩ := prev_tier_rel hβord hzβ (Or.inl haz)
      exact W_subset_of_le hγord hαord ⟨Or.inl (hαord.1 β hβα γ hγβ), hγord, hαord⟩ _ haγ
    · simp only [unionElemF, realize_ex₁, Formula.realize_inf, realize_memF, realize_zinF,
        Option.elim'_none, Option.elim'_some, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
      exact ⟨valW z, hzw, haz⟩

/-- First-order approximation predicate for embedding `ω` into `W`:
`f` is a function on `n⁺` (for `n ∈ ω`) with `f(0) = ⟨0, ∅⟩` and
`f(k⁺) = ⟨0, y ∪ {f(k)}⟩` whenever `f(k) = ⟨0, y⟩`. -/
private def zfIsNatWApprox (n f : M) : Prop :=
  zfMem n (zfOmega M) ∧
  (∀ p : M, zfMem p f → ∃ k : M, zfMem k (zfSucc n) ∧ ∃ e : M, p = zfKPair k e) ∧
  (∀ k : M, zfMem k (zfSucc n) → ∃! e : M, zfMem (zfKPair k e) f) ∧
  zfMem (zfKPair (zfEmpty M) (zfKPair (zfZero M) (zfEmpty M))) f ∧
  (∀ k s : M, zfMem k (zfSucc n) → zfMem s (zfSucc n) → s = zfSucc k →
    ∀ y e' : M, zfMem (zfKPair k (zfKPair (zfZero M) y)) f →
      zfMem (zfKPair s e') f →
      e' = zfKPair (zfZero M) (zfUnion y (zfSingleton (zfKPair (zfZero M) y))))

private noncomputable def isNatWStepF {α : Type*} (e e' : α) : L_ZF.Formula α :=
  ex₁ (isEmptyF none ⊓
    ex₁ (isKPairF (some none) none (some (some e)) ⊓
      ex₁ (isSingletonF (some (some (some e))) none ⊓
        ex₁ (isUnionF (some (some none)) (some none) none ⊓
          isKPairF (some (some (some none))) none (some (some (some (some e'))))))))

private theorem realize_isNatWStepF {α : Type*} (e e' : α) (v : α → M) :
    (isNatWStepF e e').Realize v ↔
      ∃ y : M, v e = zfKPair (zfZero M) y ∧
        v e' = zfKPair (zfZero M) (zfUnion y (zfSingleton (v e))) := by
  simp only [isNatWStepF, realize_ex₁, Formula.realize_inf, realize_isEmptyF, realize_isKPairF,
    realize_isSingletonF, realize_isUnionF, Option.elim'_none, Option.elim'_some, zfZero_eq_zfEmpty]
  constructor
  · rintro ⟨_, rfl, y, he, _, rfl, _, rfl, he'⟩
    exact ⟨y, he, he'⟩
  · rintro ⟨y, he, he'⟩
    exact ⟨zfEmpty M, rfl, y, he, zfSingleton (v e), rfl, zfUnion y (zfSingleton (v e)), rfl, he'⟩

private noncomputable def isNatWApproxStepF {α : Type*} (f : α) : L_ZF.Formula (Option α) :=
  let inner : L_ZF.Formula (Option (Option (Option (Option (Option α))))) :=
    all₁ ((isEmptyF none).imp
      (all₁ ((isKPairF (some none) none (some (some (some none)))).imp
        (isNatWStepF (some (some (some none))) (some (some none))))))
  all₁ ((memF none (some none)).imp
    (all₁ ((memF none (some (some none))).imp
      ((isSuccF (some none) none).imp
        (all₁ ((pairMemF (some (some none)) none (some (some (some (some f))))).imp
          (all₁ ((pairMemF (some (some none)) none
              (some (some (some (some (some f)))))).imp inner))))))))

private noncomputable def isNatWApproxF {α : Type*} (om n f : α) : L_ZF.Formula α :=
  memF n om ⊓
  ex₁ (isSuccF (some n) none ⊓
    all₁ ((memF none (some (some f))).imp
      (ex₁ (ex₁ (memF (some none) (some (some (some none))) ⊓
        isKPairF (some none) none (some (some none)))))) ⊓
    all₁ ((memF none (some none)).imp
      (exUnique₁ (pairMemF (some none) none (some (some (some f)))))) ⊓
    ex₁ (isEmptyF none ⊓ ex₁ (isKPairF (some none) (some none) none ⊓
      pairMemF (some none) none (some (some (some f))))) ⊓
    isNatWApproxStepF f)

private theorem realize_isNatWApproxF {α : Type*} (om n f : α) (v : α → M)
    (hom : v om = zfOmega M) :
    (isNatWApproxF om n f).Realize v ↔ zfIsNatWApprox (v n) (v f) := by
  simp only [isNatWApproxF, isNatWApproxStepF, Formula.realize_inf, realize_memF, hom,
    realize_ex₁, realize_isSuccF, realize_all₁, Formula.realize_imp, realize_isKPairF,
    realize_exUnique₁, realize_pairMemF, realize_isEmptyF, realize_isNatWStepF,
    Option.elim'_none, Option.elim'_some, zfIsNatWApprox, zfZero_eq_zfEmpty]
  constructor
  · rintro ⟨hn, _, ⟨⟨⟨⟨rfl, hdom⟩, hfun⟩, ⟨_, rfl, _, rfl, hzero⟩⟩, hstep⟩⟩
    refine ⟨hn, ?_, hfun, hzero, ?_⟩
    · intro p hp
      obtain ⟨k, e, hk, rfl⟩ := hdom p hp
      exact ⟨k, hk, e, rfl⟩
    · intro k s hk hs hseq y e' hkmem hsmem
      obtain ⟨y', hy', he'⟩ :=
        hstep k hk s hs hseq (zfKPair (zfEmpty M) y) hkmem e' hsmem (zfEmpty M) rfl y rfl
      obtain ⟨_, rfl⟩ := zfKPair_inj.1 hy'
      exact he'
  · rintro ⟨hn, hdom, hfun, hzero, hstep⟩
    refine ⟨hn, zfSucc (v n),
      ⟨⟨⟨⟨rfl, ?_⟩, hfun⟩, ⟨zfEmpty M, rfl, zfKPair (zfEmpty M) (zfEmpty M), rfl, hzero⟩⟩, ?_⟩⟩
    · intro p hp
      obtain ⟨k, hk, e, rfl⟩ := hdom p hp
      exact ⟨k, e, hk, rfl⟩
    · intro k hk s hs hseq e hkmem e' hsmem _ rfl y he
      subst he
      exact ⟨y, rfl, hstep k s hk hs hseq y e' hkmem hsmem⟩

private theorem zfIsNatWApprox_agree {n m f g : M}
    (hf : zfIsNatWApprox n f) (hg : zfIsNatWApprox m g)
    {k e₁ e₂ : M} (hkn : zfMem k (zfSucc n)) (hkm : zfMem k (zfSucc m))
    (he₁ : zfMem (zfKPair k e₁) f) (he₂ : zfMem (zfKPair k e₂) g) :
    e₁ = e₂ ∧ ∃ y : M, e₁ = zfKPair (zfZero M) y := by
  let agreeBody : L_ZF.Formula (Option (Option (Fin 4 ⊕ Unit))) :=
    eqF (some none) none ⊓
      ex₁ (isEmptyF none ⊓ ex₁ (isKPairF (some none) none (some (some (some none)))))
  let agreeF : L_ZF.Formula (Fin 4 ⊕ Unit) :=
    (memF (.inr ()) (.inl 0)).imp
      ((memF (.inr ()) (.inl 1)).imp
        (all₁ ((pairMemF (some (.inr ())) none (some (.inl 2))).imp
          (all₁ ((pairMemF (some (some (.inr ()))) none (some (some (.inl 3)))).imp agreeBody)))))
  have hrec := zfOrd_induction (M := M) agreeF ![zfSucc n, zfSucc m, f, g] (fun δ hδord ih ↦ by
    simp only [agreeF, agreeBody, Formula.realize_imp, realize_memF, realize_all₁, realize_pairMemF,
      Formula.realize_inf, realize_eqF, realize_ex₁, realize_isEmptyF, realize_isKPairF,
      Option.elim'_none, Option.elim'_some, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at ih ⊢
    intro hδn hδm u₁ hu₁ u₂ hu₂
    have hδω : zfMem δ (zfOmega M) := by
      rcases zfMem_zfSucc.1 hδn with h | rfl
      · exact zfIsOrd_zfOmega.1 n hf.1 δ h
      · exact hf.1
    rcases zfOmega_cases hδω with rfl | ⟨k', _, rfl⟩
    · have h1 := (hf.2.2.1 (zfEmpty M) hδn).choose_spec.2
      have h2 := (hg.2.2.1 (zfEmpty M) hδm).choose_spec.2
      have hu1eq : u₁ = zfKPair (zfEmpty M) (zfEmpty M) :=
        (h1 u₁ hu₁).trans (h1 _ hf.2.2.2.1).symm
      have hu2eq : u₂ = zfKPair (zfEmpty M) (zfEmpty M) :=
        (h2 u₂ hu₂).trans (h2 _ hg.2.2.2.1).symm
      exact ⟨hu1eq.trans hu2eq.symm, zfEmpty M, rfl, zfEmpty M, hu1eq⟩
    · have hk'δ : zfMem k' (zfSucc k') := zfMem_zfSucc.2 (Or.inr rfl)
      have hk'n : zfMem k' (zfSucc n) :=
        (zfIsOrd_succ (zfIsOrd_of_mem zfIsOrd_zfOmega hf.1)).1 (zfSucc k') hδn k' hk'δ
      have hk'm : zfMem k' (zfSucc m) :=
        (zfIsOrd_succ (zfIsOrd_of_mem zfIsOrd_zfOmega hg.1)).1 (zfSucc k') hδm k' hk'δ
      obtain ⟨v₁, hv₁, _⟩ := hf.2.2.1 k' hk'n
      obtain ⟨v₂, hv₂, _⟩ := hg.2.2.1 k' hk'm
      obtain ⟨hveq, _, rfl, y, hv1eq⟩ := ih k' hk'δ hk'n hk'm v₁ hv₁ v₂ hv₂
      subst hv1eq; subst hveq
      have hu1eq := hf.2.2.2.2 k' (zfSucc k') hk'n hδn rfl y u₁ hv₁ hu₁
      have hu2eq := hg.2.2.2.2 k' (zfSucc k') hk'm hδm rfl y u₂ hv₂ hu₂
      exact ⟨hu1eq.trans hu2eq.symm, zfEmpty M, rfl,
        zfUnion y (zfSingleton (zfKPair (zfEmpty M) y)), hu1eq⟩)
  have hkord : zfIsOrd k := zfIsOrd_of_mem (zfIsOrd_succ (zfIsOrd_of_mem zfIsOrd_zfOmega hf.1)) hkn
  have hres := hrec k hkord
  simp only [agreeF, agreeBody, Formula.realize_imp, realize_memF, realize_all₁, realize_pairMemF,
    Formula.realize_inf, realize_eqF, realize_ex₁, realize_isEmptyF, realize_isKPairF,
    Option.elim'_none, Option.elim'_some, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hres
  obtain ⟨heq, _, rfl, y, hy⟩ := hres hkn hkm e₁ he₁ e₂ he₂
  exact ⟨heq, y, hy⟩

private theorem zfIsNatWApprox_exists {n : M} (hn : zfMem n (zfOmega M)) :
    ∃ f : M, zfIsNatWApprox n f := by
  let hasF : L_ZF.Formula (Fin 1 ⊕ Unit) :=
    (memF (.inr ()) (.inl 0)).imp (ex₁ (isNatWApproxF (some (.inl 0)) (some (.inr ())) none))
  have hrec := zfOrd_induction (M := M) hasF ![zfOmega M] (fun δ _ ih ↦ by
    simp only [hasF, Formula.realize_imp, realize_memF, realize_ex₁,
      Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero] at ih ⊢
    intro hδω
    have hconv : ∀ m f : M,
        (isNatWApproxF (some (.inl 0)) (some (.inr ())) none).Realize
          (Option.elim' f (Sum.elim ![zfOmega M] fun _ ↦ m)) ↔ zfIsNatWApprox m f := fun m f ↦
      realize_isNatWApproxF _ _ _ _ rfl
    simp_rw [hconv] at ih ⊢
    rcases zfOmega_cases hδω with rfl | ⟨k, hkω, rfl⟩
    · refine ⟨zfSingleton (zfKPair (zfEmpty M) (zfKPair (zfZero M) (zfEmpty M))),
        hδω, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rw [zfMem_zfSingleton.1 hp]
        exact ⟨zfEmpty M, zfMem_zfSucc.2 (Or.inr rfl), _, rfl⟩
      · intro j hj
        rcases zfMem_zfSucc.1 hj with h | rfl
        · exact absurd h (not_zfMem_zfEmpty j)
        · refine ⟨zfKPair (zfZero M) (zfEmpty M), zfMem_zfSingleton.2 rfl, fun e he ↦ ?_⟩
          exact (zfKPair_inj.1 (zfMem_zfSingleton.1 he)).2
      · exact zfMem_zfSingleton.2 rfl
      · intro j s _ hs hseq
        rcases zfMem_zfSucc.1 hs with h | rfl
        · exact absurd h (not_zfMem_zfEmpty s)
        · exact absurd (zfMem_zfSucc.2 (Or.inr rfl)) (hseq ▸ not_zfMem_zfEmpty j)
    · have hkord : zfIsOrd k := zfIsOrd_of_mem zfIsOrd_zfOmega hkω
      obtain ⟨fk, hfk⟩ := ih k (zfMem_zfSucc.2 (Or.inr rfl)) hkω
      obtain ⟨ek, hek, huniqk⟩ := hfk.2.2.1 k (zfMem_zfSucc.2 (Or.inr rfl))
      obtain ⟨_, yk, hekeq⟩ :=
        zfIsNatWApprox_agree hfk hfk (zfMem_zfSucc.2 (Or.inr rfl))
          (zfMem_zfSucc.2 (Or.inr rfl)) hek hek
      subst hekeq
      let ek' : M := zfKPair (zfZero M) (zfUnion yk (zfSingleton (zfKPair (zfZero M) yk)))
      let f' : M := zfUnion fk (zfSingleton (zfKPair (zfSucc k) ek'))
      refine ⟨f', hδω, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases zfMem_zfUnion.1 hp with h1 | h2
        · obtain ⟨j, hj, e, rfl⟩ := hfk.2.1 p h1
          exact ⟨j, zfMem_zfSucc.2 (Or.inl hj), e, rfl⟩
        · rw [zfMem_zfSingleton.1 h2]
          exact ⟨zfSucc k, zfMem_zfSucc.2 (Or.inr rfl), ek', rfl⟩
      · intro j hj
        rcases zfMem_zfSucc.1 hj with hjk | hjeq
        · obtain ⟨e, he, hu⟩ := hfk.2.2.1 j hjk
          refine ⟨e, zfMem_zfUnion.2 (Or.inl he), fun e' he' ↦ ?_⟩
          rcases zfMem_zfUnion.1 he' with h1 | h2
          · exact hu e' h1
          · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hjk)
              (zfMem_irrefl (zfSucc k))
        · rw [hjeq]
          refine ⟨ek', zfMem_zfUnion.2 (Or.inr (zfMem_zfSingleton.2 rfl)), fun e' he' ↦ ?_⟩
          rcases zfMem_zfUnion.1 he' with h1 | h2
          · obtain ⟨j', hj', _, hpair⟩ := hfk.2.1 _ h1
            exact absurd ((zfKPair_inj.1 hpair).1 ▸ hj') (zfMem_irrefl (zfSucc k))
          · exact (zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).2
      · exact zfMem_zfUnion.2 (Or.inl hfk.2.2.2.1)
      · intro j s hj hs hseq y e' hjmem hsmem
        rcases zfMem_zfSucc.1 hs with hsk | hseqk
        · have hjs : zfMem j s := hseq ▸ zfMem_zfSucc.2 (Or.inr rfl)
          have hjk : zfMem j (zfSucc k) := (zfIsOrd_succ hkord).1 s hsk j hjs
          have hjf : zfMem (zfKPair j (zfKPair (zfZero M) y)) fk := by
            rcases zfMem_zfUnion.1 hjmem with h1 | h2
            · exact h1
            · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hjk)
                (zfMem_irrefl (zfSucc k))
          have hsf : zfMem (zfKPair s e') fk := by
            rcases zfMem_zfUnion.1 hsmem with h1 | h2
            · exact h1
            · exact absurd ((zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1 ▸ hsk)
                (zfMem_irrefl (zfSucc k))
          exact hfk.2.2.2.2 j s hjk hsk hseq y e' hjf hsf
        · have hjeq : j = k := by
            have hjord : zfIsOrd j := zfIsOrd_of_mem (zfIsOrd_succ (zfIsOrd_succ hkord)) hj
            rcases zfOrd_trichotomy hjord hkord with rfl | hlt | hgt
            · rfl
            · have h1 : zfMem k (zfSucc j) := (hseq.symm.trans hseqk) ▸ zfMem_zfSucc.2 (Or.inr rfl)
              rcases zfMem_zfSucc.1 h1 with h2 | heq
              · exact absurd h2 (zfMem_asymm hlt)
              · exact absurd (heq ▸ hlt) (zfMem_irrefl k)
            · have h1 : zfMem j (zfSucc k) := (hseqk.symm.trans hseq) ▸ zfMem_zfSucc.2 (Or.inr rfl)
              rcases zfMem_zfSucc.1 h1 with h2 | heq
              · exact absurd h2 (zfMem_asymm hgt)
              · exact absurd (heq ▸ hgt) (zfMem_irrefl j)
          subst hjeq
          have hjf : zfMem (zfKPair j (zfKPair (zfZero M) y)) fk := by
            rcases zfMem_zfUnion.1 hjmem with h1 | h2
            · exact h1
            · have heq : j = zfSucc j := (zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).1
              have hjmem' : zfMem j (zfSucc j) := zfMem_zfSucc.2 (Or.inr rfl)
              rw [← heq] at hjmem'
              exact False.elim (zfMem_irrefl j hjmem')
          have hyeq : y = yk := (zfKPair_inj.1 (huniqk _ hjf)).2
          subst hyeq
          rw [hseqk] at hsmem
          rcases zfMem_zfUnion.1 hsmem with h1 | h2
          · obtain ⟨j', hj', _, hpair⟩ := hfk.2.1 _ h1
            exact absurd ((zfKPair_inj.1 hpair).1 ▸ hj') (zfMem_irrefl (zfSucc j))
          · exact (zfKPair_inj.1 (zfMem_zfSingleton.1 h2)).2)
  have hres := hrec n (zfIsOrd_of_mem zfIsOrd_zfOmega hn)
  simp only [hasF, Formula.realize_imp, realize_memF, realize_ex₁,
    Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero] at hres
  obtain ⟨f, hf⟩ := hres hn
  exact ⟨f, (realize_isNatWApproxF _ _ _ _ rfl).1 hf⟩

/-- **Theorem 4.10, S4**: Translation of Infinity holds in every `M ⊨ ZF`. -/
theorem translation_zfpS4_infinity :
    (translateFormula zfpS4InfinityDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpS4]
  -- Define `isNatWValF om n e := ∃ f, isNatWApproxF om n f ∧ ⟨n, e⟩ ∈ f`
  let isNatWValF : L_ZF.Formula (Fin 1 ⊕ Fin 2) :=
    ex₁ (isNatWApproxF (some (.inl 0)) (some (.inr 0)) none ⊓
      pairMemF (some (.inr 0)) (some (.inr 1)) none)
  have hval_uniq : ∀ n : M, zfMem n (zfOmega M) →
      ∃! e : M, isNatWValF.Realize (Sum.elim ![zfOmega M] ![n, e]) := by
    intro n hn
    obtain ⟨f, hf⟩ := zfIsNatWApprox_exists hn
    obtain ⟨e, he, _⟩ := hf.2.2.1 n (zfMem_zfSucc.2 (Or.inr rfl))
    refine ⟨e, ?_, fun e' he' ↦ ?_⟩
    · simp only [isNatWValF, realize_ex₁, Formula.realize_inf, realize_pairMemF,
        Option.elim'_none, Option.elim'_some]
      exact ⟨f, (realize_isNatWApproxF _ _ _ _ rfl).2 hf, he⟩
    · simp only [isNatWValF, realize_ex₁, Formula.realize_inf, realize_pairMemF,
        Option.elim'_none, Option.elim'_some] at he'
      obtain ⟨g, hg, hge'⟩ := he'
      exact (zfIsNatWApprox_agree ((realize_isNatWApproxF _ _ _ _ rfl).1 hg) hf
        (zfMem_zfSucc.2 (Or.inr rfl)) (zfMem_zfSucc.2 (Or.inr rfl)) hge' he).1
  obtain ⟨Y', hY'⟩ := zf_replacement_n isNatWValF ![zfOmega M] (zfOmega M) hval_uniq
  -- Every value `e` at stage `n ∈ ω` lies in `W_{n⁺} ⊆ W_ω`.
  have hmem_Wsucc : ∀ n : M, zfMem n (zfOmega M) → ∀ e : M,
      isNatWValF.Realize (Sum.elim ![zfOmega M] ![n, e]) → zfMem e (zfW (zfSucc n)) := by
    let boundF : L_ZF.Formula (Fin 1 ⊕ Unit) :=
      (memF (.inr ()) (.inl 0)).imp
        (all₁ ((ex₁ (isNatWApproxF (some (some (.inl 0))) (some (some (.inr ()))) none ⊓
            pairMemF (some (some (.inr ()))) (some none) none)).imp
          (ex₁ (isSuccF (some (some (.inr ()))) none ⊓
            ex₁ (isWValF (some none) none ⊓ memF (some (some none)) none)))))
    have hrec := zfOrd_induction (M := M) boundF ![zfOmega M] (fun δ _ ih ↦ by
      simp only [boundF, Formula.realize_imp, realize_memF, realize_all₁, realize_ex₁,
        Formula.realize_inf, realize_pairMemF, realize_isSuccF, realize_isWValF,
        Option.elim'_none, Option.elim'_some, Sum.elim_inr, Sum.elim_inl,
        Matrix.cons_val_zero] at ih ⊢
      intro hδω e ⟨f, hfF, hfe⟩
      have hf := (realize_isNatWApproxF _ _ _ _ rfl).1 hfF
      refine ⟨zfSucc δ, rfl, zfW (zfSucc δ), ⟨zfIsOrd_succ (zfIsOrd_of_mem zfIsOrd_zfOmega hδω),
        rfl⟩, ?_⟩
      rcases zfOmega_cases hδω with rfl | ⟨k, hkω, rfl⟩
      · have heq := (zfIsNatWApprox_agree hf hf (zfMem_zfSucc.2 (Or.inr rfl))
          (zfMem_zfSucc.2 (Or.inr rfl)) hfe hf.2.2.2.1).1
        rw [heq]
        exact zfKPair_zero_mem_zfW_succ zfIsOrd_empty (fun _ h ↦ absurd h (not_zfMem_zfEmpty _))
      · have hkord : zfIsOrd k := zfIsOrd_of_mem zfIsOrd_zfOmega hkω
        obtain ⟨fk, hfk⟩ := zfIsNatWApprox_exists hkω
        obtain ⟨ek, hek, _⟩ := hfk.2.2.1 k (zfMem_zfSucc.2 (Or.inr rfl))
        obtain ⟨_, yk, hekeq⟩ := zfIsNatWApprox_agree hfk hfk
          (zfMem_zfSucc.2 (Or.inr rfl)) (zfMem_zfSucc.2 (Or.inr rfl)) hek hek
        subst hekeq
        obtain ⟨_, rfl, _, ⟨_, rfl⟩, hekW⟩ :=
          ih k (zfMem_zfSucc.2 (Or.inr rfl)) hkω (zfKPair (zfZero M) yk)
            ⟨fk, (realize_isNatWApproxF _ _ _ _ rfl).2 hfk, hek⟩
        -- `ek ∈ W_{k⁺}` implies `yk ⊆ W_{k⁺}`
        have hyk_sub : zfSubset yk (zfW (zfSucc k)) := fun u hu ↦ by
          obtain ⟨β, hβord, hβlt, huβ⟩ := prev_tier_rel (zfIsOrd_succ hkord) hekW
            (Or.inl ⟨yk, rfl, hu⟩)
          exact W_subset_of_le hβord (zfIsOrd_succ hkord)
            ⟨Or.inl hβlt, hβord, zfIsOrd_succ hkord⟩ u huβ
        -- Match `e` with `f(k⁺)`
        have hkmem : zfMem (zfKPair k (zfKPair (zfZero M) yk)) f := by
          have hkss : zfMem k (zfSucc (zfSucc k)) :=
            zfMem_zfSucc.2 (Or.inl (zfMem_zfSucc.2 (Or.inr rfl)))
          obtain ⟨ek', hek', _⟩ := hf.2.2.1 k hkss
          have hsame := (zfIsNatWApprox_agree hf hfk hkss
            (zfMem_zfSucc.2 (Or.inr rfl)) hek' hek).1
          exact hsame ▸ hek'
        have heq := hf.2.2.2.2 k (zfSucc k)
          (zfMem_zfSucc.2 (Or.inl (zfMem_zfSucc.2 (Or.inr rfl))))
          (zfMem_zfSucc.2 (Or.inr rfl)) rfl yk e hkmem hfe
        rw [heq]
        refine zfKPair_zero_mem_zfW_succ (zfIsOrd_succ hkord) fun u hu ↦ ?_
        rcases zfMem_zfUnion.1 hu with huyk | huek
        · exact hyk_sub u huyk
        · rw [zfMem_zfSingleton.1 huek]; exact hekW)
    intro n hn e he
    have hres := hrec n (zfIsOrd_of_mem zfIsOrd_zfOmega hn)
    simp only [boundF, Formula.realize_imp, realize_memF, realize_all₁, realize_ex₁,
      Formula.realize_inf, realize_pairMemF, realize_isSuccF, realize_isWValF,
      Option.elim'_none, Option.elim'_some, Sum.elim_inr, Sum.elim_inl,
      Matrix.cons_val_zero] at hres
    simp only [isNatWValF, realize_ex₁, Formula.realize_inf, realize_pairMemF,
      Option.elim'_none, Option.elim'_some] at he
    obtain ⟨f, hf, hfe⟩ := he
    have hf' := (realize_isNatWApproxF _ _ _ _ rfl).1 hf
    obtain ⟨_, rfl, _, ⟨_, rfl⟩, hmem⟩ :=
      hres hn e ⟨f, (realize_isNatWApproxF _ _ _ _ rfl).2 hf', hfe⟩
    exact hmem
  have hY'_sub : zfSubset Y' (zfW (zfOmega M)) := by
    intro e he
    obtain ⟨n, hn, hne⟩ := (hY' e).1 he
    have heW : zfMem e (zfW (zfSucc n)) := hmem_Wsucc n hn e hne
    have hsord : zfIsOrd (zfSucc n) := zfIsOrd_succ (zfIsOrd_of_mem zfIsOrd_zfOmega hn)
    exact W_subset_of_le hsord zfIsOrd_zfOmega
      ⟨Or.inl (zfSucc_mem_zfOmega hn), hsord, zfIsOrd_zfOmega⟩ e heW
  have hYW : zfInW (zfKPair (zfZero M) Y') := kpair_zero_inW zfIsOrd_zfOmega hY'_sub
  refine ⟨mkW (zfKPair (zfZero M) Y') hYW, ?_, ?_⟩
  · -- Empty m-set `⟨0, ∅⟩ ∈̂ Y`
    refine ⟨mkW (zfKPair (zfZero M) (zfEmpty M)) empty_mset_inW, ?_, ?_, ?_⟩
    · exact (zfpIsSet_model_iff _).2 ⟨zfEmpty M, rfl⟩
    · rw [zfpMem_model, valW_mkW, valW_mkW]
      refine ⟨Y', rfl, (hY' _).2 ⟨zfEmpty M, zfEmpty_mem_zfOmega, ?_⟩⟩
      obtain ⟨f0, hf0⟩ := zfIsNatWApprox_exists (zfEmpty_mem_zfOmega (M := M))
      simp only [isNatWValF, realize_ex₁, Formula.realize_inf, realize_pairMemF,
        Option.elim'_none, Option.elim'_some]
      exact ⟨f0, (realize_isNatWApproxF _ _ _ _ rfl).2 hf0, hf0.2.2.2.1⟩
    · intro b hb
      obtain ⟨w, hw, hbw⟩ := (zfpMem_model _ _).1 hb
      obtain ⟨_, rfl⟩ := zfKPair_inj.1 hw
      exact not_zfMem_zfEmpty _ hbw
  · -- Closure under successor `x ↦ x ∪ {x}` inside `Y`
    intro x hxY
    obtain ⟨w, hw, hxw⟩ := (zfpMem_model _ _).1 hxY
    obtain ⟨_, rfl⟩ := zfKPair_inj.1 hw
    obtain ⟨n, hnω, hnx⟩ := (hY' (valW x)).1 hxw
    simp only [isNatWValF, realize_ex₁, Formula.realize_inf, realize_pairMemF,
      Option.elim'_none, Option.elim'_some, Sum.elim_inr, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hnx
    obtain ⟨fn, hfnF, hfnx⟩ := hnx
    have hfn : zfIsNatWApprox n fn := by
      simpa using (realize_isNatWApproxF _ _ _ _ rfl).1 hfnF
    obtain ⟨_, yn, hxe⟩ := zfIsNatWApprox_agree hfn hfn
      (zfMem_zfSucc.2 (Or.inr rfl)) (zfMem_zfSucc.2 (Or.inr rfl)) hfnx hfnx
    obtain ⟨fs, hfs⟩ := zfIsNatWApprox_exists (zfSucc_mem_zfOmega hnω)
    obtain ⟨es, hes, _⟩ := hfs.2.2.1 (zfSucc n) (zfMem_zfSucc.2 (Or.inr rfl))
    have hns : zfMem (zfKPair n (valW x)) fs := by
      obtain ⟨en', hen', _⟩ := hfs.2.2.1 n (zfMem_zfSucc.2 (Or.inl (zfMem_zfSucc.2 (Or.inr rfl))))
      have hsame := (zfIsNatWApprox_agree hfs hfn
        (zfMem_zfSucc.2 (Or.inl (zfMem_zfSucc.2 (Or.inr rfl))))
        (zfMem_zfSucc.2 (Or.inr rfl)) hen' hfnx).1
      exact hsame ▸ hen'
    have heseq : es = zfKPair (zfZero M) (zfUnion yn (zfSingleton (zfKPair (zfZero M) yn))) :=
      hfs.2.2.2.2 n (zfSucc n)
        (zfMem_zfSucc.2 (Or.inl (zfMem_zfSucc.2 (Or.inr rfl))))
        (zfMem_zfSucc.2 (Or.inr rfl)) rfl yn es (hxe ▸ hns) hes
    have hesY' : zfMem es Y' := by
      refine (hY' es).2 ⟨zfSucc n, zfSucc_mem_zfOmega hnω, ?_⟩
      simp only [isNatWValF, realize_ex₁, Formula.realize_inf, realize_pairMemF,
        Option.elim'_none, Option.elim'_some]
      exact ⟨fs, (realize_isNatWApproxF _ _ _ _ rfl).2 hfs, hes⟩
    have hesW : zfInW es := zfInW_of_rel hYW (Or.inl ⟨Y', rfl, hesY'⟩)
    refine ⟨mkW es hesW, (zfpMem_model _ _).2 ⟨Y', rfl, hesY'⟩, fun c ↦ ?_⟩
    simp only [zfpMem_model, valW_mkW, zin_iff, heseq, hxe]
    constructor
    · rintro ⟨u, hu, hcu⟩
      obtain ⟨_, rfl⟩ := zfKPair_inj.1 hu
      rcases zfMem_zfUnion.1 hcu with hyn | hsing
      · exact Or.inl ⟨yn, rfl, hyn⟩
      · exact Or.inr (valW_injective (zfMem_zfSingleton.1 hsing |>.trans hxe.symm))
    · rintro (⟨u, hu, hcu⟩ | rfl)
      · obtain ⟨_, rfl⟩ := zfKPair_inj.1 hu
        exact ⟨_, rfl, zfMem_zfUnion.2 (Or.inl hcu)⟩
      · exact ⟨_, rfl, zfMem_zfUnion.2 (Or.inr (zfMem_zfSingleton.2 hxe))⟩

/-- **Theorem 4.10, S5**: Translation of every instance of ZFP Replacement holds in every
`M ⊨ ZF`. -/
theorem translation_zfpS5_replacement (φ : DescFormula ZfpRel 4) :
    (translateFormula (zfpS5ReplacementDesc φ)).Models M := by
  rw [models_translateFormula_iff, models_zfpS5]
  intro c₁ c₂ x hfun
  by_cases hxset : zfpIsSet x
  · obtain ⟨x', hx'⟩ := (zfpIsSet_model_iff x).1 hxset
    -- Build `y'` in `M` by 2-parameter ZF Replacement on `x'`
    let bodyF : L_ZF.Formula (Fin 2 ⊕ Fin 2) :=
      isInWF (.inr 1) ⊓
        (elimFormula (translateFormula φ)).relabel ![.inr 0, .inr 1, .inl 0, .inl 1]
    have hbody : ∀ a b : M,
        bodyF.Realize (Sum.elim ![valW c₁, valW c₂] ![a, b]) ↔
          zfInW b ∧ (translateFormula φ).Realize ![a, b, valW c₁, valW c₂] := by
      intro a b
      simp only [bodyF, Formula.realize_inf, realize_isInWF, Formula.realize_relabel,
        realize_elimFormula, Sum.elim_inr, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      refine and_congr_right fun _ ↦ iff_of_eq (congrArg (translateFormula φ).Realize ?_)
      funext i; fin_cases i <;> rfl
    have hfun_zf : ∀ a : M, zfMem a x' →
        ∃! b : M, bodyF.Realize (Sum.elim ![valW c₁, valW c₂] ![a, b]) := by
      intro a hax'
      have haW : zfInW a := zfInW_of_rel (valW_inW x) (Or.inl ⟨x', hx', hax'⟩)
      have ha_mem : zfpMem (mkW a haW) x := (zfpMem_model _ _).2 ⟨x', hx', hax'⟩
      obtain ⟨b₀, hb₀, huniq⟩ := hfun (mkW a haW) ha_mem
      have hvec : ∀ b : zfpInterpretation.Model M,
          valW ∘ ![mkW a haW, b, c₁, c₂] = ![a, valW b, valW c₁, valW c₂] := fun b ↦ by
        funext i; fin_cases i <;> rfl
      refine ⟨valW b₀, (hbody a (valW b₀)).2 ⟨valW_inW b₀, ?_⟩, fun b hb ↦ ?_⟩
      · rw [← hvec b₀]
        exact (realize_translateFormula φ ![mkW a haW, b₀, c₁, c₂]).2 hb₀
      · obtain ⟨hbW, hbφ⟩ := (hbody a b).1 hb
        have hb' : φ.Realize ![mkW a haW, mkW b hbW, c₁, c₂] := by
          refine (realize_translateFormula φ ![mkW a haW, mkW b hbW, c₁, c₂]).1 ?_
          rwa [hvec (mkW b hbW), valW_mkW]
        exact (valW_mkW b hbW).symm.trans (congrArg valW (huniq (mkW b hbW) hb'))
    obtain ⟨y', hy'⟩ := zf_replacement_n bodyF ![valW c₁, valW c₂] x' hfun_zf
    -- Collect the minimal `W`-ranks of all `b ∈ y'` to find a uniform bounding tier `γ`
    have hy'_inW : ∀ b : M, zfMem b y' → zfInW b := fun b hb ↦ by
      obtain ⟨a, _, hab⟩ := (hy' b).1 hb
      exact ((hbody a b).1 hab).1
    obtain ⟨R, hR⟩ := zf_replacement_n (isWRankF (.inr 0) (.inr 1)) Fin.elim0 y'
      (fun b hb ↦ by simpa using zfIsWRank_existsUnique (hy'_inW b hb))
    let γ : M := zfSUnion R
    have hγord : zfIsOrd γ := zfIsOrd_sUnion fun α hαR ↦ by
      obtain ⟨b, _, hbα⟩ := (hR α).1 hαR
      have hrank : zfIsWRank b α := by simpa using hbα
      exact hrank.1
    have hy'_sub : zfSubset y' (zfW γ) := by
      intro b hby'
      obtain ⟨ρ, hρ, _⟩ := zfIsWRank_existsUnique (hy'_inW b hby')
      have hρR : zfMem ρ R := (hR ρ).2 ⟨b, hby', by simpa using hρ⟩
      have hρle : zfOrdLe ρ γ := (zfOrd_le_iff_subset hρ.1 hγord).2
        fun u hu ↦ zfMem_zfSUnion.2 ⟨ρ, hρR, hu⟩
      exact W_subset_of_le hρ.1 hγord hρle b hρ.2.1
    have hyW : zfInW (zfKPair (zfZero M) y') := kpair_zero_inW hγord hy'_sub
    refine ⟨mkW (zfKPair (zfZero M) y') hyW, (zfpIsSet_model_iff _).2 ⟨y', rfl⟩, fun b ↦ ?_⟩
    rw [zfpMem_model, valW_mkW]
    simp only [zin_iff]
    constructor
    · rintro ⟨w, hw, hbw⟩
      obtain ⟨_, rfl⟩ := zfKPair_inj.1 hw
      obtain ⟨a, hax', hab⟩ := (hy' (valW b)).1 hbw
      have haW : zfInW a := zfInW_of_rel (valW_inW x) (Or.inl ⟨x', hx', hax'⟩)
      have hvec : valW ∘ ![mkW a haW, b, c₁, c₂] = ![a, valW b, valW c₁, valW c₂] := by
        funext i; fin_cases i <;> rfl
      refine ⟨mkW a haW, (zfpMem_model _ _).2 ⟨x', hx', hax'⟩, ?_⟩
      exact (realize_translateFormula φ ![mkW a haW, b, c₁, c₂]).1
        (hvec.symm ▸ ((hbody a (valW b)).1 hab).2)
    · rintro ⟨a, hax, hab⟩
      obtain ⟨w, hw, haw⟩ := (zfpMem_model _ _).1 hax
      obtain ⟨_, rfl⟩ := zfKPair_inj.1 (hx'.symm.trans hw)
      have hvec : valW ∘ ![a, b, c₁, c₂] = ![valW a, valW b, valW c₁, valW c₂] := by
        funext i; fin_cases i <;> rfl
      refine ⟨y', rfl, (hy' (valW b)).2 ⟨valW a, haw, (hbody (valW a) (valW b)).2
        ⟨valW_inW b, hvec ▸ (realize_translateFormula φ ![a, b, c₁, c₂]).2 hab⟩⟩⟩
  · -- If `x` is a pair, it has no members, so the empty m-set `⟨0, ∅⟩` witnesses S5
    have hxpair : zfpIsPair x := zfpIsPair_of_not_isSet hxset
    obtain ⟨u, v, hxpair_eq⟩ := (zfpIsPair_model_iff x).1 hxpair
    refine ⟨mkW (zfKPair (zfZero M) (zfEmpty M)) empty_mset_inW,
      (zfpIsSet_model_iff _).2 ⟨zfEmpty M, rfl⟩, fun b ↦ ?_⟩
    rw [zfpMem_model, valW_mkW]
    constructor
    · rintro ⟨w, hw, hbw⟩
      obtain ⟨_, rfl⟩ := zfKPair_inj.1 hw
      exact absurd hbw (not_zfMem_zfEmpty _)
    · rintro ⟨a, hax, _⟩
      obtain ⟨w, hw, _⟩ := (zfpMem_model _ _).1 hax
      exact absurd (zfKPair_inj.1 (hxpair_eq.symm.trans hw)).1.symm zfZero_ne_zfOne

/-- **Theorem 4.10, S6**: Translation of ZFP Foundation holds in every `M ⊨ ZF`. -/
theorem translation_zfpS6_foundation :
    (translateFormula zfpS6FoundationDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpS6]
  have hemp_eval : ∀ x : zfpInterpretation.Model M,
      evalTerm (zfpEmptyTerm (n := 1)) ![x] =
        some (mkW (zfKPair (zfZero M) (zfEmpty M)) empty_mset_inW) := fun x ↦ by
    refine evalTerm_zfpEmptyTerm_eq_some ![x] ?_ ?_ ?_
    · exact (zfpIsSet_model_iff _).2 ⟨zfEmpty M, valW_mkW _ _⟩
    · intro a ha
      obtain ⟨w, hw, haw⟩ := (zfpMem_model _ _).1 ha
      obtain ⟨_, rfl⟩ := zfKPair_inj.1 hw
      exact not_zfMem_zfEmpty _ haw
    · intro y hyset hyemp
      obtain ⟨y', hy'⟩ := (zfpIsSet_model_iff y).1 hyset
      apply valW_injective
      rw [hy', valW_mkW]
      congr 1
      refine eq_zfEmpty_iff.2 fun a hay' ↦ ?_
      have haW : zfInW a := zfInW_of_rel (valW_inW y) (Or.inl ⟨y', hy', hay'⟩)
      exact hyemp (mkW a haW) ((zfpMem_model _ _).2 ⟨y', hy', hay'⟩)
  intro x hxset
  rw [hemp_eval x]
  obtain ⟨x', hx'⟩ := (zfpIsSet_model_iff x).1 hxset
  by_cases hne : x' = zfEmpty M
  · left
    apply valW_injective
    rw [hx', hne, valW_mkW]
  · right
    have hx'_inW : ∀ a : M, zfMem a x' → zfInW a :=
      fun a ha ↦ zfInW_of_rel (valW_inW x) (Or.inl ⟨x', hx', ha⟩)
    obtain ⟨R, hR⟩ := zf_replacement_n (isWRankF (.inr 0) (.inr 1)) Fin.elim0 x'
      (fun a ha ↦ by simpa using zfIsWRank_existsUnique (hx'_inW a ha))
    have hRne : R ≠ zfEmpty M := by
      intro hRe
      apply hne
      refine eq_zfEmpty_iff.2 fun a hax' ↦ ?_
      obtain ⟨ρ, hρ, _⟩ := zfIsWRank_existsUnique (hx'_inW a hax')
      exact not_zfMem_zfEmpty ρ (hRe ▸ (hR ρ).2 ⟨a, hax', by simpa using hρ⟩)
    rcases zf_foundation R with hemp | ⟨δ, hδR, hmin⟩
    · exact absurd hemp hRne
    · obtain ⟨a, hax', haδ⟩ := (hR δ).1 hδR
      have harank : zfIsWRank a δ := by simpa using haδ
      have haW : zfInW a := hx'_inW a hax'
      refine ⟨mkW a haW, (zfpMem_model _ _).2 ⟨x', hx', hax'⟩, ?_⟩
      rintro ⟨b, hbx, hrel⟩
      obtain ⟨w, hw, hbw⟩ := (zfpMem_model _ _).1 hbx
      obtain ⟨_, rfl⟩ := zfKPair_inj.1 (hx'.symm.trans hw)
      have hrel' : zin (valW b) a ∨ zpl (valW b) a ∨ zpr (valW b) a := by
        rcases hrel with h1 | h2 | h3
        · exact Or.inr (Or.inl ((zfpProj1_model _ _).1 h1))
        · exact Or.inr (Or.inr ((zfpProj2_model _ _).1 h2))
        · exact Or.inl ((zfpMem_model _ _).1 h3)
      obtain ⟨β, hβord, hβδ, hbβ⟩ := prev_tier_rel harank.1 harank.2.1 hrel'
      obtain ⟨ρb, hρb, _⟩ := zfIsWRank_existsUnique (valW_inW b)
      have hρbR : zfMem ρb R := (hR ρb).2 ⟨valW b, hbw, by simpa using hρb⟩
      have hρb_le_β : zfOrdLe ρb β := hρb.2.2 β hβord hbβ
      have hρb_lt_δ : zfMem ρb δ := by
        rcases hρb_le_β.1 with hlt | rfl
        · exact harank.1.1 β hβδ ρb hlt
        · exact hβδ
      exact hmin ρb hρbR hρb_lt_δ

/-- **Theorem 4.10, P1**: Translation of Ordered Pair Emptiness holds in every `M ⊨ ZF`. -/
theorem translation_zfpP1_pairEmpty :
    (translateFormula zfpP1PairEmptyDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpP1]
  intro p hp a hap
  obtain ⟨u, v, hp_eq⟩ := (zfpIsPair_model_iff p).1 hp
  obtain ⟨y, hy, _⟩ := (zfpMem_model a p).1 hap
  exact zfZero_ne_zfOne (zfKPair_inj.1 (hy.symm.trans hp_eq)).1

/-- **Theorem 4.10, P2**: Translation of Ordered Pair Formation holds in every `M ⊨ ZF`. -/
theorem translation_zfpP2_pairForm :
    (translateFormula zfpP2PairFormDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpP2]
  intro a b
  obtain ⟨α, hα, haα⟩ := valW_inW a
  obtain ⟨β, hβ, hbβ⟩ := valW_inW b
  let γ : M := zfUnion α β
  have hγ : zfIsOrd γ := zfIsOrd_union hα hβ
  have haγ : zfMem (valW a) (zfW γ) :=
    W_subset_of_le hα hγ ((zfOrd_le_iff_subset hα hγ).2 fun u hu ↦ zfMem_zfUnion.2 (Or.inl hu))
      _ haα
  have hbγ : zfMem (valW b) (zfW γ) :=
    W_subset_of_le hβ hγ ((zfOrd_le_iff_subset hβ hγ).2 fun u hu ↦ zfMem_zfUnion.2 (Or.inr hu))
      _ hbβ
  have hpW : zfInW (zfKPair (zfOne M) (zfKPair (valW a) (valW b))) :=
    kpair_one_inW hγ haγ hbγ
  refine ⟨mkW _ hpW, ?_, ?_⟩
  · exact (zfpProj1_model _ _).2 ⟨valW a, valW b, rfl, rfl⟩
  · exact (zfpProj2_model _ _).2 ⟨valW a, valW b, rfl, rfl⟩

/-- **Theorem 4.10, P3**: Translation of Projection Both-Or-Neither holds in every `M ⊨ ZF`. -/
theorem translation_zfpP3_projBothOrNeither :
    (translateFormula zfpP3ProjBothOrNeitherDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpP3]
  intro p
  constructor
  · rintro ⟨a, hap⟩
    obtain ⟨u, v, hp_eq, _⟩ := (zfpProj1_model a p).1 hap
    have hvW : zfInW v := zfInW_of_rel (valW_inW p) (Or.inr (Or.inr ⟨u, v, hp_eq, rfl⟩))
    exact ⟨mkW v hvW, (zfpProj2_model _ _).2 ⟨u, v, hp_eq, rfl⟩⟩
  · rintro ⟨b, hbp⟩
    obtain ⟨u, v, hp_eq, _⟩ := (zfpProj2_model b p).1 hbp
    have huW : zfInW u := zfInW_of_rel (valW_inW p) (Or.inr (Or.inl ⟨u, v, hp_eq, rfl⟩))
    exact ⟨mkW u huW, (zfpProj1_model _ _).2 ⟨u, v, hp_eq, rfl⟩⟩

/-- **Theorem 4.10, P4**: Translation of Projection Uniqueness holds in every `M ⊨ ZF`. -/
theorem translation_zfpP4_projUnique :
    (translateFormula zfpP4ProjUniqueDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpP4]
  intro p hp
  obtain ⟨u, v, hp_eq⟩ := (zfpIsPair_model_iff p).1 hp
  have huW : zfInW u := zfInW_of_rel (valW_inW p) (Or.inr (Or.inl ⟨u, v, hp_eq, rfl⟩))
  have hvW : zfInW v := zfInW_of_rel (valW_inW p) (Or.inr (Or.inr ⟨u, v, hp_eq, rfl⟩))
  refine ⟨⟨mkW u huW, (zfpProj1_model _ _).2 ⟨u, v, hp_eq, rfl⟩, fun a ha ↦ ?_⟩,
    ⟨mkW v hvW, (zfpProj2_model _ _).2 ⟨u, v, hp_eq, rfl⟩, fun b hb ↦ ?_⟩⟩
  · obtain ⟨u', v', hp', rfl⟩ := (zfpProj1_model a p).1 ha
    have hpair := (zfKPair_inj.1 (hp'.symm.trans hp_eq)).2
    exact valW_injective ((zfKPair_inj.1 hpair).1)
  · obtain ⟨u', v', hp', rfl⟩ := (zfpProj2_model b p).1 hb
    have hpair := (zfKPair_inj.1 (hp'.symm.trans hp_eq)).2
    exact valW_injective ((zfKPair_inj.1 hpair).2)

/-- **Theorem 4.10, P5**: Translation of Ordered Pair Extensionality holds in every `M ⊨ ZF`. -/
theorem translation_zfpP5_pairExt :
    (translateFormula zfpP5PairExtDesc).Models M := by
  rw [models_translateFormula_iff, models_zfpP5]
  intro p q hp hq hproj
  obtain ⟨u₁, v₁, hp_eq⟩ := (zfpIsPair_model_iff p).1 hp
  obtain ⟨u₂, v₂, hq_eq⟩ := (zfpIsPair_model_iff q).1 hq
  have hu₁W : zfInW u₁ := zfInW_of_rel (valW_inW p) (Or.inr (Or.inl ⟨u₁, v₁, hp_eq, rfl⟩))
  have hv₁W : zfInW v₁ := zfInW_of_rel (valW_inW p) (Or.inr (Or.inr ⟨u₁, v₁, hp_eq, rfl⟩))
  have hu1q : zfpProj1 (mkW u₁ hu₁W) q :=
    (hproj (mkW u₁ hu₁W)).1.1 ((zfpProj1_model _ _).2 ⟨u₁, v₁, hp_eq, rfl⟩)
  have hv1q : zfpProj2 (mkW v₁ hv₁W) q :=
    (hproj (mkW v₁ hv₁W)).2.1 ((zfpProj2_model _ _).2 ⟨u₁, v₁, hp_eq, rfl⟩)
  obtain ⟨u', v', hq1, hu1_eq⟩ := (zfpProj1_model _ _).1 hu1q
  obtain ⟨u'', v'', hq2, hv1_eq⟩ := (zfpProj2_model _ _).1 hv1q
  have hu_eq : u₁ = u₂ := by
    rw [valW_mkW] at hu1_eq
    exact hu1_eq.trans (zfKPair_inj.1 (zfKPair_inj.1 (hq1.symm.trans hq_eq)).2).1
  have hv_eq : v₁ = v₂ := by
    rw [valW_mkW] at hv1_eq
    exact hv1_eq.trans (zfKPair_inj.1 (zfKPair_inj.1 (hq2.symm.trans hq_eq)).2).2
  exact valW_injective (hp_eq.trans (by rw [hu_eq, hv_eq, hq_eq]))

/-! ### Main Theorem 4.10 and Relative Consistency Corollary -/

/-- **Theorem 4.10 (L1476–1478, model form)**: For every model `M ⊨ ZF`, the interpreted
structure `zfpInterpretation.Model M` (domain `W` with relations `∈̂`, `π̂₁`, `π̂₂`) is a
model of `ZFP`. -/
theorem model_zfp_of_model_zf : zfpInterpretation.Model M ⊨ ZFP := by
  refine ⟨fun ψ hψ ↦ ?_⟩
  rcases hψ with hbase | ⟨φ, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hbase
    rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpS1_extensionality)
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpS2_union)
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpS3_powerSet)
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpS4_infinity)
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpS6_foundation)
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpP1_pairEmpty)
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpP2_pairForm)
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpP3_projBothOrNeither)
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpP4_projUnique)
    · exact (models_elimSentence _).2
        ((models_translateFormula_iff _).1 translation_zfpP5_pairExt)
  · exact (models_elimSentence _).2
      ((models_translateFormula_iff _).1 (translation_zfpS5_replacement φ))

/-- **Theorem 4.10 (L1476–1478, translation form)**: For every axiom `ψ ∈ ZFP`, its translated
sentence `zfpInterpretation.onSentence ψ` holds in every model `M ⊨ ZF`. -/
theorem zfp_axioms_translation_holds {ψ : L_ZFP.Sentence} (hψ : ψ ∈ ZFP) :
    M ⊨ zfpInterpretation.onSentence ψ := by
  rw [Interpretation.realize_onSentence]
  have : zfpInterpretation.Model M ⊨ ZFP := model_zfp_of_model_zf (M := M)
  exact Theory.realize_sentence_of_mem ZFP hψ

/-- The interpreted domain `zfpInterpretation.Model M` is nonempty (witnessed by `⟨0, ∅⟩ ∈ W_1`).
-/
theorem nonempty_model_zfp_of_model_zf : Nonempty (zfpInterpretation.Model M) :=
  ⟨mkW (zfKPair (zfZero M) (zfEmpty M)) empty_mset_inW⟩

end TranslationSemantics

/-- **Relative Consistency Corollary (Section 4, L1253–1254, L1474)**:
If `ZF` is satisfiable (consistent), then `ZFP` is satisfiable (consistent). -/
theorem zfp_isSatisfiable_of_zf_isSatisfiable (hZF : ZF.IsSatisfiable) :
    ZFP.IsSatisfiable := by
  rcases hZF with ⟨M⟩
  have : Nonempty (zfpInterpretation.Model M) := nonempty_model_zfp_of_model_zf (M := M)
  have : zfpInterpretation.Model M ⊨ ZFP := model_zfp_of_model_zf (M := M)
  exact Theory.Model.isSatisfiable (zfpInterpretation.Model M)

end Papers.arxiv_2005_13954

end
