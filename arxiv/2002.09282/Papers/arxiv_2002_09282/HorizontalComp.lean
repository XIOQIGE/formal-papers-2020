module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Chen, "Homotopy Type Theory in
   Isabelle", arXiv:2002.09282, https://arxiv.org/abs/2002.09282. Original paper copyright (c)
   2020 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2002_09282.ProofInfra

/-!
# Object-Logic Path Algebra, Calculational Instances & Horizontal Composition

Formalizes the path-algebra foundation and horizontal composition of Section 5
(`main.tex:315-327`, Figure 1) and the object-logic calculational-type instances of Section 3
(`main.tex:286-293`) of Joshua Chen, *Homotopy Type Theory in Isabelle* (`arXiv:2002.09282`),
deriving all path-algebra laws strictly inside the intensional MLTT object logic
`IsabelleHoTTSystem` using only path induction (`IdInd`) and zero UIP / Axiom K.

## Main definitions

* `Papers.arxiv_2002_09282.pathComp`, `pathInv`, `pathCompReflRight`: path concatenation,
  inversion, and right-unit law built strictly via `IdInd`.
* `Papers.arxiv_2002_09282.objCalcId`, `objCalcHomotopy`: object-logic `ObjCalculationalType`
  instances for propositional equality `Id A` and pointwise homotopy `f ~ g` (`main.tex:291-293`).
* `Papers.arxiv_2002_09282.whiskerR`, `whiskerL`, `horizPathComp`, `horizPathComp'`:
  right/left whiskering and the two horizontal compositions of 2-paths (`main.tex:318-319`).

## Main results

* `derives_pathComp`, `derives_pathInv`, `derives_pathCompReflRight`, `derives_whiskerR`,
  `derives_whiskerL`, `derives_horizPathComp`, `derives_horizPathComp'`: object-logic typing
  derivations for all 1-path and 2-path operations.
* `horizPathComp_eq_horizPathComp'`: UIP-free object-logic derivation that the two horizontal
  compositions `horiz_pathcomp` and `horiz_pathcomp'` are propositionally equal
  (`main.tex:318`, Figure 1), which feeds `Papers.arxiv_2002_09282.EckmannHilton`.
-/

public section

namespace Papers.arxiv_2002_09282

/-! ### Local-Closure Commutation Helpers -/

private theorem openBVar_lc {k : ℕ} {u t : Term} (ht : Term.LocallyClosed t) :
    Term.openBVar k u t = t :=
  Term.openBVar_eq_of_lcAt (Term.lcAt_mono (Nat.zero_le k) ht) u

private theorem open0_lc {u t : Term} (ht : Term.LocallyClosed t) : Term.open0 u t = t :=
  openBVar_lc ht

private theorem unfold_open2 (u v t : Term) :
    Term.open2 u v t = Term.openBVar 0 v (Term.openBVar 1 u t) := rfl

private theorem unfold_open3 (u v w t : Term) :
    Term.open3 u v w t = Term.openBVar 0 w (Term.openBVar 1 v (Term.openBVar 2 u t)) := rfl

private theorem open3_lc {u v w t : Term} (ht : Term.LocallyClosed t) :
    Term.open3 u v w t = t := by
  simp only [unfold_open3, openBVar_lc ht]

private noncomputable def toDeriv {Γ : Ctx} {t T : Term} (h : Derives Γ t T) : Deriv Γ t T :=
  Classical.choice h

private theorem ofDeriv {Γ : Ctx} {t T : Term} (d : Deriv Γ t T) : Derives Γ t T :=
  ⟨d⟩

private theorem deriv_idForm_ty {Γ : Ctx} {A x y : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i)) (hx : Derives Γ x A) (hy : Derives Γ y A) :
    Derives Γ (.idTy A x y) (.univ i) := by
  obtain ⟨dA⟩ := hA; obtain ⟨dx⟩ := hx; obtain ⟨dy⟩ := hy
  exact ⟨.idForm dA dx dy⟩

private theorem deriv_idIntro_ty {Γ : Ctx} {A x : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i)) (hx : Derives Γ x A) :
    Derives Γ (.refl A x) (.idTy A x x) := by
  obtain ⟨dA⟩ := hA; obtain ⟨dx⟩ := hx
  exact ⟨.idIntro dA dx⟩

private theorem deriv_conv {Γ : Ctx} {a A A' : Term} {i : Lvl}
    (ha : Derives Γ a A) (heq : Conv A A') (hA' : Derives Γ A' (.univ i)) :
    Derives Γ a A' := by
  obtain ⟨da⟩ := ha; obtain ⟨dA'⟩ := hA'
  exact ⟨.conv da heq dA'⟩

/-! ### Path Concatenation (`p • q`) and Inversion (`p⁻¹`) via `IdInd` -/

/-- Closed motive for path concatenation (`bvar 2` = `x`, `bvar 1` = `y`, `bvar 0` = `p`),
quantifying `z : A` inside the motive so `openBVar` commutes with `pathComp`. -/
@[expose] public def pathCompMotive (A : Term) : Term :=
  .pi A (.pi (.idTy A (.bvar 2) (.bvar 0)) (.idTy A (.bvar 4) (.bvar 1)))

/-- Closed reflexivity base case for path concatenation (`bvar 0` = `x`). -/
@[expose] public def pathCompBase (A : Term) : Term :=
  .lam A (.lam (.idTy A (.bvar 1) (.bvar 0)) (.bvar 0))

/-- Object-logic vertical path concatenation `p • q : Id A x z` defined strictly by `IdInd`
(`main.tex:287-291`). -/
@[expose] public def pathComp (A x y z p q : Term) : Term :=
  .app (.app (.idInd A (pathCompMotive A) (pathCompBase A) x y p) z) q

/-- `openBVar` commutes with `pathComp` whenever `A` is locally closed. -/
theorem openBVar_pathComp {k : ℕ} {u A x y z p q : Term} (hA : Term.LocallyClosed A) :
    Term.openBVar k u (pathComp A x y z p q) =
      pathComp A (Term.openBVar k u x) (Term.openBVar k u y) (Term.openBVar k u z)
        (Term.openBVar k u p) (Term.openBVar k u q) := by
  simp [pathComp, pathCompMotive, pathCompBase, openBVar_lc hA]

/-- Opening `pathCompMotive A` with `(u, v, r)` yields `Π (z : A), Id A v z → Id A u z`. -/
theorem open3_pathCompMotive {A u v r : Term} (hA : Term.LocallyClosed A)
    (hu : Term.LocallyClosed u) (hv : Term.LocallyClosed v) :
    Term.open3 u v r (pathCompMotive A) =
      .pi A (.pi (.idTy A v (.bvar 0)) (.idTy A u (.bvar 1))) := by
  simp [unfold_open3, pathCompMotive, openBVar_lc hA, openBVar_lc hu, openBVar_lc hv]

/-- `pathComp` preserves `lcAt k` whenever its type `A` is locally closed and endpoints/paths are
`lcAt k`. -/
theorem lcAt_pathComp {k : ℕ} {A x y z p q : Term} (hA : Term.LocallyClosed A)
    (hx : x.lcAt k) (hy : y.lcAt k) (hz : z.lcAt k) (hp : p.lcAt k) (hq : q.lcAt k) :
    (pathComp A x y z p q).lcAt k := by
  have hAk : A.lcAt k := Term.lcAt_mono (Nat.zero_le k) hA
  have hAk1 : A.lcAt (k + 1) := Term.lcAt_mono (Nat.zero_le _) hA
  have hAk2 : A.lcAt (k + 2) := Term.lcAt_mono (Nat.zero_le _) hA
  have hAk3 : A.lcAt (k + 3) := Term.lcAt_mono (Nat.zero_le _) hA
  have hAk4 : A.lcAt (k + 4) := Term.lcAt_mono (Nat.zero_le _) hA
  have hAk5 : A.lcAt (k + 5) := Term.lcAt_mono (Nat.zero_le _) hA
  refine ⟨⟨⟨hAk, ⟨hAk3, ⟨⟨hAk4, by simp, by simp⟩,
    ⟨hAk5, by simp, by simp⟩⟩⟩,
    ⟨hAk1, ⟨⟨hAk2, by simp, by simp⟩, by simp⟩⟩,
    hx, hy, hp⟩, hz⟩, hq⟩

/-- Judgmental left-unit law for path concatenation: `refl A x • q ≡ q`. -/
theorem pathComp_refl_left {A x z q : Term}
    (hA : Term.LocallyClosed A) (hx : Term.LocallyClosed x)
    (hz : Term.LocallyClosed z) (hq : Term.LocallyClosed q) :
    Conv (pathComp A x x z (.refl A x) q) q := by
  have h1 : Conv (.idInd A (pathCompMotive A) (pathCompBase A) x x (.refl A x))
      (.lam A (.lam (.idTy A x (.bvar 0)) (.bvar 0))) := by
    have hbaseLc : (pathCompBase A).lcAt 1 :=
      ⟨Term.lcAt_mono (Nat.zero_le 1) hA,
        ⟨⟨Term.lcAt_mono (Nat.zero_le 2) hA, by simp, by simp⟩, by simp⟩⟩
    have hb := Conv.betaId A (pathCompMotive A) (pathCompBase A) x hbaseLc hx
    simpa [pathCompBase, openBVar_lc hA] using hb
  have h2 : Conv (.app (.idInd A (pathCompMotive A) (pathCompBase A) x x (.refl A x)) z)
      (.lam (.idTy A x z) (.bvar 0)) := by
    have hlamLc : (Term.lam (.idTy A x (.bvar 0)) (.bvar 0)).lcAt 1 :=
      ⟨⟨Term.lcAt_mono (Nat.zero_le 1) hA, Term.lcAt_mono (Nat.zero_le 1) hx, by simp⟩, by simp⟩
    have hstep : Conv (.app (.lam A (.lam (.idTy A x (.bvar 0)) (.bvar 0))) z)
        (.lam (.idTy A x z) (.bvar 0)) := by
      simpa [openBVar_lc hA, openBVar_lc hx] using
        Conv.betaPi A (.lam (.idTy A x (.bvar 0)) (.bvar 0)) z hlamLc hz
    exact .trans (.congApp h1 (.refl z)) hstep
  have h3 : Conv (.app (.lam (.idTy A x z) (.bvar 0)) q) q := by
    simpa using Conv.betaPi (.idTy A x z) (.bvar 0) q Nat.zero_lt_one hq
  exact .trans (.congApp h2 (.refl q)) h3

/-- Object-logic typing derivation for path concatenation `p • q : Id A x z`. -/
theorem derives_pathComp {Γ : Ctx} {A x y z p q : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i))
    (hx : Derives Γ x A) (hy : Derives Γ y A) (hz : Derives Γ z A)
    (hp : Derives Γ p (.idTy A x y)) (hq : Derives Γ q (.idTy A y z)) :
    Derives Γ (pathComp A x y z p q) (.idTy A x z) := by
  have hlcA := hA.lc.1
  have hlcx := hx.lc.1
  have hlcy := hy.lc.1
  have hlcz := hz.lc.1
  have dA := toDeriv hA; have dx := toDeriv hx; have dy := toDeriv hy
  have dz := toDeriv hz; have dp := toDeriv hp; have dq := toDeriv hq
  have hC : ∀ u, u ∉ (∅ : Finset ℕ) → ∀ v, v ∉ insert u (∅ : Finset ℕ) →
      ∀ r, r ∉ insert v (insert u (∅ : Finset ℕ)) →
      Derives ((r, .idTy A (.fvar u) (.fvar v)) :: (v, A) :: (u, A) :: Γ)
        (Term.open3 (.fvar u) (.fvar v) (.fvar r) (pathCompMotive A)) (.univ i) := by
    intro u _ v _ r _
    rw [open3_pathCompMotive hlcA (by trivial) (by trivial)]
    let Γ₃ : Ctx := (r, .idTy A (.fvar u) (.fvar v)) :: (v, A) :: (u, A) :: Γ
    have dA₃ : Deriv Γ₃ A (.univ i) := dA.mono fun _ h ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    refine ⟨.piForm ∅ dA₃ fun w _ ↦ ?_⟩
    let Γ₄ : Ctx := (w, A) :: Γ₃
    have dA₄ : Deriv Γ₄ A (.univ i) := dA₃.mono fun _ h ↦ List.mem_cons_of_mem _ h
    have du₄ : Deriv Γ₄ (.fvar u) A := .var (by simp [Γ₄, Γ₃]) hlcA
    have dv₄ : Deriv Γ₄ (.fvar v) A := .var (by simp [Γ₄, Γ₃]) hlcA
    have dw₄ : Deriv Γ₄ (.fvar w) A := .var (by simp [Γ₄]) hlcA
    have hdom : Deriv Γ₄ (.idTy A (.fvar v) (.fvar w)) (.univ i) := .idForm dA₄ dv₄ dw₄
    have hcod : ∀ s, s ∉ (∅ : Finset ℕ) →
        Deriv ((s, .idTy A (.fvar v) (.fvar w)) :: Γ₄)
          (Term.open0 (.fvar s) (.idTy A (.fvar u) (.fvar w))) (.univ i) := by
      intro s _
      have dA₅ : Deriv ((s, .idTy A (.fvar v) (.fvar w)) :: Γ₄) A (.univ i) :=
        dA₄.mono fun _ h ↦ List.mem_cons_of_mem _ h
      have du₅ : Deriv ((s, .idTy A (.fvar v) (.fvar w)) :: Γ₄) (.fvar u) A :=
        du₄.mono fun _ h ↦ List.mem_cons_of_mem _ h
      have dw₅ : Deriv ((s, .idTy A (.fvar v) (.fvar w)) :: Γ₄) (.fvar w) A :=
        dw₄.mono fun _ h ↦ List.mem_cons_of_mem _ h
      simpa [openBVar_lc hlcA] using Deriv.idForm dA₅ du₅ dw₅
    have hpi : Deriv Γ₄ (.pi (.idTy A (.fvar v) (.fvar w)) (.idTy A (.fvar u) (.fvar w)))
        (.univ i) := .piForm ∅ hdom hcod
    simpa [openBVar_lc hlcA] using hpi
  have hd : ∀ u, u ∉ (∅ : Finset ℕ) →
      Derives ((u, A) :: Γ) (Term.open0 (.fvar u) (pathCompBase A))
        (Term.open3 (.fvar u) (.fvar u) (.refl A (.fvar u)) (pathCompMotive A)) := by
    intro u _
    rw [open3_pathCompMotive hlcA (by trivial) (by trivial)]
    have dA₁ : Deriv ((u, A) :: Γ) A (.univ i) := dA.mono fun _ h ↦ List.mem_cons_of_mem _ h
    have du₁ : Deriv ((u, A) :: Γ) (.fvar u) A := .var (List.mem_cons_self ..) hlcA
    have hinner : ∀ w, w ∉ (∅ : Finset ℕ) →
        Deriv ((w, A) :: (u, A) :: Γ)
          (Term.open0 (.fvar w) (.lam (.idTy A (.fvar u) (.bvar 0)) (.bvar 0)))
          (Term.open0 (.fvar w) (.pi (.idTy A (.fvar u) (.bvar 0))
            (.idTy A (.fvar u) (.bvar 1)))) := by
      intro w _
      let Γ₂ : Ctx := (w, A) :: (u, A) :: Γ
      have dA₂ : Deriv Γ₂ A (.univ i) := dA₁.mono fun _ h ↦ List.mem_cons_of_mem _ h
      have du₂ : Deriv Γ₂ (.fvar u) A := du₁.mono fun _ h ↦ List.mem_cons_of_mem _ h
      have dw₂ : Deriv Γ₂ (.fvar w) A := .var (List.mem_cons_self ..) hlcA
      have hdom : Deriv Γ₂ (.idTy A (.fvar u) (.fvar w)) (.univ i) := .idForm dA₂ du₂ dw₂
      have hbody : ∀ s, s ∉ (∅ : Finset ℕ) →
          Deriv ((s, .idTy A (.fvar u) (.fvar w)) :: Γ₂)
            (Term.open0 (.fvar s) (.bvar 0))
            (Term.open0 (.fvar s) (.idTy A (.fvar u) (.fvar w))) := by
        intro s _
        have hlcId : Term.LocallyClosed (.idTy A (.fvar u) (.fvar w)) := ⟨hlcA, trivial, trivial⟩
        simpa [openBVar_lc hlcA] using
          Deriv.var (Γ := (s, .idTy A (.fvar u) (.fvar w)) :: Γ₂) (List.mem_cons_self ..) hlcId
      have hlam : Deriv Γ₂ (.lam (.idTy A (.fvar u) (.fvar w)) (.bvar 0))
          (.pi (.idTy A (.fvar u) (.fvar w)) (.idTy A (.fvar u) (.fvar w))) :=
        .piIntro ∅ hdom hbody
      simpa [openBVar_lc hlcA] using hlam
    have houter : Deriv ((u, A) :: Γ) (.lam A (.lam (.idTy A (.fvar u) (.bvar 0)) (.bvar 0)))
        (.pi A (.pi (.idTy A (.fvar u) (.bvar 0)) (.idTy A (.fvar u) (.bvar 1)))) :=
      .piIntro ∅ dA₁ hinner
    simpa [pathCompBase, openBVar_lc hlcA] using ofDeriv houter
  have helim : Deriv Γ (.idInd A (pathCompMotive A) (pathCompBase A) x y p)
      (Term.open3 x y p (pathCompMotive A)) :=
    .idElim ∅ (toDeriv hA) (fun u hu v hv r hr ↦ toDeriv (hC u hu v hv r hr))
      (fun u hu ↦ toDeriv (hd u hu)) (toDeriv hx) (toDeriv hy) (toDeriv hp)
  rw [open3_pathCompMotive hlcA hlcx hlcy] at helim
  have happ1 : Deriv Γ (.app (.idInd A (pathCompMotive A) (pathCompBase A) x y p) z)
      (Term.open0 z (.pi (.idTy A y (.bvar 0)) (.idTy A x (.bvar 1)))) :=
    .piElim helim (toDeriv hz)
  have hty1 : Term.open0 z (.pi (.idTy A y (.bvar 0)) (.idTy A x (.bvar 1))) =
      .pi (.idTy A y z) (.idTy A x z) := by
    simp [openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcy]
  rw [hty1] at happ1
  have happ2 : Deriv Γ (Papers.arxiv_2002_09282.pathComp A x y z p q)
      (Term.open0 q (.idTy A x z)) := .piElim happ1 (toDeriv hq)
  have hty2 : Term.open0 q (.idTy A x z) = .idTy A x z :=
    open0_lc ⟨hlcA, hlcx, hlcz⟩
  rw [hty2] at happ2
  exact ⟨happ2⟩

/-- Object-logic path inversion `p⁻¹ : Id A y x` defined strictly by `IdInd`. -/
@[expose] public def pathInv (A x y p : Term) : Term :=
  .idInd A (.idTy A (.bvar 1) (.bvar 2)) (.refl A (.bvar 0)) x y p

/-- `openBVar` commutes with `pathInv` whenever `A` is locally closed. -/
theorem openBVar_pathInv {k : ℕ} {u A x y p : Term} (hA : Term.LocallyClosed A) :
    Term.openBVar k u (pathInv A x y p) =
      pathInv A (Term.openBVar k u x) (Term.openBVar k u y) (Term.openBVar k u p) := by
  simp [pathInv, openBVar_lc hA]

/-- Judgmental computation rule for path inversion: `(refl A x)⁻¹ ≡ refl A x`. -/
theorem pathInv_refl {A x : Term} (hA : Term.LocallyClosed A) (hx : Term.LocallyClosed x) :
    Conv (pathInv A x x (.refl A x)) (.refl A x) := by
  have hb := Conv.betaId A (.idTy A (.bvar 1) (.bvar 2)) (.refl A (.bvar 0)) x
    ⟨Term.lcAt_mono (Nat.zero_le 1) hA, Nat.zero_lt_one⟩ hx
  simpa [pathInv, openBVar_lc hA] using hb

/-- Object-logic typing derivation for path inversion `p⁻¹ : Id A y x`. -/
theorem derives_pathInv {Γ : Ctx} {A x y p : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i))
    (hx : Derives Γ x A) (hy : Derives Γ y A) (hp : Derives Γ p (.idTy A x y)) :
    Derives Γ (pathInv A x y p) (.idTy A y x) := by
  have hlcA := hA.lc.1
  have hlcx := hx.lc.1
  have hlcy := hy.lc.1
  have dA := toDeriv hA; have dx := toDeriv hx; have dy := toDeriv hy; have dp := toDeriv hp
  have hC : ∀ u, u ∉ (∅ : Finset ℕ) → ∀ v, v ∉ insert u (∅ : Finset ℕ) →
      ∀ r, r ∉ insert v (insert u (∅ : Finset ℕ)) →
      Deriv ((r, .idTy A (.fvar u) (.fvar v)) :: (v, A) :: (u, A) :: Γ)
        (Term.open3 (.fvar u) (.fvar v) (.fvar r) (.idTy A (.bvar 1) (.bvar 2))) (.univ i) := by
    intro u _ v _ r _
    let Γ₃ : Ctx := (r, .idTy A (.fvar u) (.fvar v)) :: (v, A) :: (u, A) :: Γ
    have dA₃ : Deriv Γ₃ A (.univ i) := dA.mono fun _ h ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have du₃ : Deriv Γ₃ (.fvar u) A := .var (by simp [Γ₃]) hlcA
    have dv₃ : Deriv Γ₃ (.fvar v) A := .var (by simp [Γ₃]) hlcA
    simpa [unfold_open3, openBVar_lc hlcA] using Deriv.idForm dA₃ dv₃ du₃
  have hd : ∀ u, u ∉ (∅ : Finset ℕ) →
      Deriv ((u, A) :: Γ) (Term.open0 (.fvar u) (.refl A (.bvar 0)))
        (Term.open3 (.fvar u) (.fvar u) (.refl A (.fvar u)) (.idTy A (.bvar 1) (.bvar 2))) := by
    intro u _
    have dA₁ : Deriv ((u, A) :: Γ) A (.univ i) := dA.mono fun _ h ↦ List.mem_cons_of_mem _ h
    have du₁ : Deriv ((u, A) :: Γ) (.fvar u) A := .var (List.mem_cons_self ..) hlcA
    simpa [unfold_open3, openBVar_lc hlcA] using Deriv.idIntro dA₁ du₁
  have helim := Deriv.idElim ∅ dA hC hd dx dy dp
  simpa [Papers.arxiv_2002_09282.pathInv, unfold_open3, openBVar_lc hlcA, openBVar_lc hlcx,
    openBVar_lc hlcy] using ofDeriv helim

/-! ### Object-Logic Calculational Types for `Id` and Pointwise Homotopy (`main.tex:291-293`) -/

/-- Closed composition lambda term `λ x y z p q. pathComp A x y z p q` for `Id A`. -/
@[expose] public def idCalcCompTerm (A : Term) : Term :=
  .lam A (.lam A (.lam A (.lam (.idTy A (.bvar 2) (.bvar 1))
    (.lam (.idTy A (.bvar 2) (.bvar 1))
      (pathComp A (.bvar 4) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))))))

/-- Propositional identity `Id A` is an object-logic calculational type (`main.tex:291`). -/
public def objCalcId {Γ : Ctx} {A : Term} {i : Lvl} (hA : Derives Γ A (.univ i)) :
    ObjCalculationalType Γ A i where
  rel := .idTy A (.bvar 1) (.bvar 0)
  comp := idCalcCompTerm A
  hA := hA
  hRel x y hx hy := by
    have hlcA := hA.lc.1
    have hlcx := hx.lc.1
    simpa [unfold_open2, openBVar_lc hlcA, openBVar_lc hlcx] using
      deriv_idForm_ty hA hx hy
  hComp x y z r₁ r₂ hx hy hz hr₁ hr₂ := by
    have hlcA := hA.lc.1
    have hlcx := hx.lc.1
    have hlcy := hy.lc.1
    have hlcz := hz.lc.1
    have hopen : ∀ u v, Term.LocallyClosed u →
        Term.open2 u v (.idTy A (.bvar 1) (.bvar 0)) = .idTy A u v := by
      intro u v hu
      simp [unfold_open2, openBVar_lc hlcA, openBVar_lc hu]
    rw [hopen x y hlcx] at hr₁
    rw [hopen y z hlcy] at hr₂
    rw [hopen x z hlcx]
    -- Type the 5-argument abstraction `idCalcCompTerm A` directly via `piIntro`:
    obtain ⟨dA⟩ := hA; obtain ⟨dx⟩ := hx; obtain ⟨dy⟩ := hy; obtain ⟨dz⟩ := hz
    obtain ⟨dr₁⟩ := hr₁; obtain ⟨dr₂⟩ := hr₂
    have hfn : Derives Γ (idCalcCompTerm A)
        (.pi A (.pi A (.pi A (.pi (.idTy A (.bvar 2) (.bvar 1))
          (.pi (.idTy A (.bvar 2) (.bvar 1)) (.idTy A (.bvar 4) (.bvar 2))))))) := by
      refine ⟨.piIntro ∅ dA fun u _ ↦ ?_⟩
      have dA₁ : Deriv ((u, A) :: Γ) A (.univ i) := dA.mono fun _ h ↦ List.mem_cons_of_mem _ h
      have h2 : Deriv ((u, A) :: Γ)
          (.lam A (.lam A (.lam (.idTy A (.fvar u) (.bvar 1))
            (.lam (.idTy A (.bvar 2) (.bvar 1))
              (pathComp A (.fvar u) (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))))))
          (.pi A (.pi A (.pi (.idTy A (.fvar u) (.bvar 1))
            (.pi (.idTy A (.bvar 2) (.bvar 1)) (.idTy A (.fvar u) (.bvar 2)))))) := by
        refine .piIntro ∅ dA₁ fun v _ ↦ ?_
        have dA₂ : Deriv ((v, A) :: (u, A) :: Γ) A (.univ i) :=
          dA₁.mono fun _ h ↦ List.mem_cons_of_mem _ h
        have h3 : Deriv ((v, A) :: (u, A) :: Γ)
            (.lam A (.lam (.idTy A (.fvar u) (.fvar v))
              (.lam (.idTy A (.fvar v) (.bvar 1))
                (pathComp A (.fvar u) (.fvar v) (.bvar 2) (.bvar 1) (.bvar 0)))))
            (.pi A (.pi (.idTy A (.fvar u) (.fvar v))
              (.pi (.idTy A (.fvar v) (.bvar 1)) (.idTy A (.fvar u) (.bvar 2))))) := by
          refine .piIntro ∅ dA₂ fun w _ ↦ ?_
          let Γ₃ : Ctx := (w, A) :: (v, A) :: (u, A) :: Γ
          have dA₃ : Deriv Γ₃ A (.univ i) := dA₂.mono fun _ h ↦ List.mem_cons_of_mem _ h
          have du₃ : Deriv Γ₃ (.fvar u) A := .var (by simp [Γ₃]) hlcA
          have dv₃ : Deriv Γ₃ (.fvar v) A := .var (by simp [Γ₃]) hlcA
          have dw₃ : Deriv Γ₃ (.fvar w) A := .var (by simp [Γ₃]) hlcA
          have dId1 : Deriv Γ₃ (.idTy A (.fvar u) (.fvar v)) (.univ i) := .idForm dA₃ du₃ dv₃
          have h4 : Deriv Γ₃
              (.lam (.idTy A (.fvar u) (.fvar v))
                (.lam (.idTy A (.fvar v) (.fvar w))
                  (pathComp A (.fvar u) (.fvar v) (.fvar w) (.bvar 1) (.bvar 0))))
              (.pi (.idTy A (.fvar u) (.fvar v))
                (.pi (.idTy A (.fvar v) (.fvar w)) (.idTy A (.fvar u) (.fvar w)))) := by
            refine .piIntro ∅ dId1 fun p₁ _ ↦ ?_
            let Γ₄ : Ctx := (p₁, .idTy A (.fvar u) (.fvar v)) :: Γ₃
            have dA₄ : Deriv Γ₄ A (.univ i) := dA₃.mono fun _ h ↦ List.mem_cons_of_mem _ h
            have dv₄ : Deriv Γ₄ (.fvar v) A := dv₃.mono fun _ h ↦ List.mem_cons_of_mem _ h
            have dw₄ : Deriv Γ₄ (.fvar w) A := dw₃.mono fun _ h ↦ List.mem_cons_of_mem _ h
            have dId2 : Deriv Γ₄ (.idTy A (.fvar v) (.fvar w)) (.univ i) := .idForm dA₄ dv₄ dw₄
            have h5 : Deriv Γ₄
                (.lam (.idTy A (.fvar v) (.fvar w))
                  (pathComp A (.fvar u) (.fvar v) (.fvar w) (.fvar p₁) (.bvar 0)))
                (.pi (.idTy A (.fvar v) (.fvar w)) (.idTy A (.fvar u) (.fvar w))) := by
              refine .piIntro ∅ dId2 fun p₂ _ ↦ ?_
              let Γ₅ : Ctx := (p₂, .idTy A (.fvar v) (.fvar w)) :: Γ₄
              have hpc : Derives Γ₅
                  (pathComp A (.fvar u) (.fvar v) (.fvar w) (.fvar p₁) (.fvar p₂))
                  (.idTy A (.fvar u) (.fvar w)) :=
                derives_pathComp
                  ⟨dA₄.mono fun _ h ↦ List.mem_cons_of_mem _ h⟩
                  ⟨du₃.mono fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)⟩
                  ⟨dv₄.mono fun _ h ↦ List.mem_cons_of_mem _ h⟩
                  ⟨dw₄.mono fun _ h ↦ List.mem_cons_of_mem _ h⟩
                  ⟨.var (by simp [Γ₅, Γ₄]) ⟨hlcA, trivial, trivial⟩⟩
                  ⟨.var (by simp [Γ₅]) ⟨hlcA, trivial, trivial⟩⟩
              have dpc : Deriv Γ₅
                  (pathComp A (.fvar u) (.fvar v) (.fvar w) (.fvar p₁) (.fvar p₂))
                  (.idTy A (.fvar u) (.fvar w)) := Classical.choice hpc
              simpa [openBVar_pathComp hlcA, openBVar_lc hlcA] using dpc
            simpa [openBVar_pathComp hlcA, openBVar_lc hlcA] using h5
          simpa [openBVar_pathComp hlcA, openBVar_lc hlcA] using h4
        simpa [openBVar_pathComp hlcA, openBVar_lc hlcA] using h3
      simpa [openBVar_pathComp hlcA, openBVar_lc hlcA] using h2
    have a1 : Deriv Γ (.app (idCalcCompTerm A) x)
        (.pi A (.pi A (.pi (.idTy A x (.bvar 1))
          (.pi (.idTy A (.bvar 2) (.bvar 1)) (.idTy A x (.bvar 2)))))) := by
      simpa [openBVar_lc hlcA] using Deriv.piElim (toDeriv hfn) dx
    have a2 : Deriv Γ (.app (.app (idCalcCompTerm A) x) y)
        (.pi A (.pi (.idTy A x y)
          (.pi (.idTy A y (.bvar 1)) (.idTy A x (.bvar 2))))) := by
      simpa [openBVar_lc hlcA, openBVar_lc hlcx] using
        Deriv.piElim a1 dy
    have a3 : Deriv Γ (.app (.app (.app (idCalcCompTerm A) x) y) z)
        (.pi (.idTy A x y) (.pi (.idTy A y z) (.idTy A x z))) := by
      simpa [openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcy] using
        Deriv.piElim a2 dz
    have a4 : Deriv Γ (.app (.app (.app (.app (idCalcCompTerm A) x) y) z) r₁)
        (.pi (.idTy A y z) (.idTy A x z)) := by
      simpa [openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcy,
        openBVar_lc hlcz] using Deriv.piElim a3 dr₁
    have a5 : Deriv Γ (.app (.app (.app (.app (.app (idCalcCompTerm A) x) y) z) r₁) r₂)
        (.idTy A x z) := by
      simpa [openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcz] using
        Deriv.piElim a4 dr₂
    exact ⟨a5⟩

/-- The underlying relation family of `objCalcId hA` is `Id A (bvar 1) (bvar 0)`. -/
@[simp]
theorem objCalcId_rel {Γ : Ctx} {A : Term} {i : Lvl} (hA : Derives Γ A (.univ i)) :
    (objCalcId hA).rel = .idTy A (.bvar 1) (.bvar 0) := by
  rfl

/-- The underlying composition term of `objCalcId hA` is `idCalcCompTerm A`. -/
@[simp]
theorem objCalcId_comp {Γ : Ctx} {A : Term} {i : Lvl} (hA : Derives Γ A (.univ i)) :
    (objCalcId hA).comp = idCalcCompTerm A := by
  rfl

/-- Object-logic pointwise homotopy `f ~ g := Π (x : A), Id B (f x) (g x)` (`main.tex:293`). -/
@[expose] public def homotopyTy (A B f g : Term) : Term :=
  .pi A (.idTy B (.app f (.bvar 0)) (.app g (.bvar 0)))

/-- Pointwise homotopy composition term for `f ~ g ~ h` (`main.tex:293`). -/
@[expose] public def homotopyComp (A B f g h H₁ H₂ : Term) : Term :=
  .lam A (pathComp B (.app f (.bvar 0)) (.app g (.bvar 0)) (.app h (.bvar 0))
    (.app H₁ (.bvar 0)) (.app H₂ (.bvar 0)))

/-- Object-logic typing derivation showing pointwise homotopy `f ~ g` is transitive
(`main.tex:293`: supporting calculational reasoning with chains of homotopies). -/
theorem derives_homotopyComp {Γ : Ctx} {A B f g h H₁ H₂ : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i)) (hB : Derives Γ B (.univ i))
    (hf : Derives Γ f (.pi A B)) (hg : Derives Γ g (.pi A B)) (hh : Derives Γ h (.pi A B))
    (hH₁ : Derives Γ H₁ (homotopyTy A B f g))
    (hH₂ : Derives Γ H₂ (homotopyTy A B g h)) :
    Derives Γ (homotopyComp A B f g h H₁ H₂) (homotopyTy A B f h) := by
  have hlcA := hA.lc.1; have hlcB := hB.lc.1
  have hlcf := hf.lc.1; have hlcg := hg.lc.1; have hlch := hh.lc.1
  have hlcH₁ := hH₁.lc.1; have hlcH₂ := hH₂.lc.1
  obtain ⟨dA⟩ := hA; obtain ⟨dB⟩ := hB
  obtain ⟨df⟩ := hf; obtain ⟨dg⟩ := hg; obtain ⟨dh⟩ := hh
  obtain ⟨dH₁⟩ := hH₁; obtain ⟨dH₂⟩ := hH₂
  refine ⟨.piIntro ∅ dA fun x _ ↦ ?_⟩
  let Γ₁ : Ctx := (x, A) :: Γ
  have dx : Deriv Γ₁ (.fvar x) A := .var (List.mem_cons_self ..) hlcA
  have dA₁ : Deriv Γ₁ A (.univ i) := dA.mono fun _ h ↦ List.mem_cons_of_mem _ h
  have dB₁ : Deriv Γ₁ B (.univ i) := dB.mono fun _ h ↦ List.mem_cons_of_mem _ h
  have dfx : Deriv Γ₁ (.app f (.fvar x)) B := by
    simpa [openBVar_lc hlcB] using
      Deriv.piElim (df.mono fun _ h ↦ List.mem_cons_of_mem _ h) dx
  have dgx : Deriv Γ₁ (.app g (.fvar x)) B := by
    simpa [openBVar_lc hlcB] using
      Deriv.piElim (dg.mono fun _ h ↦ List.mem_cons_of_mem _ h) dx
  have dhx : Deriv Γ₁ (.app h (.fvar x)) B := by
    simpa [openBVar_lc hlcB] using
      Deriv.piElim (dh.mono fun _ h ↦ List.mem_cons_of_mem _ h) dx
  have dH₁x : Deriv Γ₁ (.app H₁ (.fvar x)) (.idTy B (.app f (.fvar x)) (.app g (.fvar x))) := by
    simpa [homotopyTy, openBVar_lc hlcB, openBVar_lc hlcf, openBVar_lc hlcg] using
      Deriv.piElim (dH₁.mono fun _ h ↦ List.mem_cons_of_mem _ h) dx
  have dH₂x : Deriv Γ₁ (.app H₂ (.fvar x)) (.idTy B (.app g (.fvar x)) (.app h (.fvar x))) := by
    simpa [homotopyTy, openBVar_lc hlcB, openBVar_lc hlcg, openBVar_lc hlch] using
      Deriv.piElim (dH₂.mono fun _ h ↦ List.mem_cons_of_mem _ h) dx
  have hpc := derives_pathComp ⟨dB₁⟩ ⟨dfx⟩ ⟨dgx⟩ ⟨dhx⟩ ⟨dH₁x⟩ ⟨dH₂x⟩
  have dpc : Deriv Γ₁
      (pathComp B (.app f (.fvar x)) (.app g (.fvar x)) (.app h (.fvar x))
        (.app H₁ (.fvar x)) (.app H₂ (.fvar x)))
      (.idTy B (.app f (.fvar x)) (.app h (.fvar x))) := Classical.choice hpc
  simpa [openBVar_pathComp hlcB, openBVar_lc hlcB, openBVar_lc hlcf, openBVar_lc hlcg,
    openBVar_lc hlch, openBVar_lc hlcH₁, openBVar_lc hlcH₂] using dpc

/-! ### Right-Unit Law, Whiskering, Horizontal Composition & Eckmann–Hilton (`main.tex:318`) -/

/-- Closed motive for the right-unit law `p • refl y = p`. -/
@[expose] public def pathCompReflRightMotive (A : Term) : Term :=
  .idTy (.idTy A (.bvar 2) (.bvar 1))
    (pathComp A (.bvar 2) (.bvar 1) (.bvar 1) (.bvar 0) (.refl A (.bvar 1))) (.bvar 0)

/-- Object-logic right-unit proof term `ru(p) : Id (Id A x y) (p • refl y) p`. -/
@[expose] public def pathCompReflRight (A x y p : Term) : Term :=
  .idInd A (pathCompReflRightMotive A)
    (.refl (.idTy A (.bvar 0) (.bvar 0)) (.refl A (.bvar 0))) x y p

/-- `openBVar` commutes with `pathCompReflRight` whenever `A` is locally closed. -/
theorem openBVar_pathCompReflRight {k : ℕ} {u A x y p : Term} (hA : Term.LocallyClosed A) :
    Term.openBVar k u (pathCompReflRight A x y p) =
      pathCompReflRight A (Term.openBVar k u x) (Term.openBVar k u y) (Term.openBVar k u p) := by
  simp [pathCompReflRight, pathCompReflRightMotive, openBVar_pathComp hA, openBVar_lc hA]

/-- Judgmental computation rule for `pathCompReflRight`: `ru (refl x) ≡ refl (refl x)`. -/
theorem pathCompReflRight_refl {A x : Term}
    (hA : Term.LocallyClosed A) (hx : Term.LocallyClosed x) :
    Conv (pathCompReflRight A x x (.refl A x)) (.refl (.idTy A x x) (.refl A x)) := by
  have hbaseLc : (Term.refl (.idTy A (.bvar 0) (.bvar 0)) (.refl A (.bvar 0))).lcAt 1 :=
    ⟨⟨Term.lcAt_mono (Nat.zero_le 1) hA, Nat.zero_lt_one, Nat.zero_lt_one⟩,
      ⟨Term.lcAt_mono (Nat.zero_le 1) hA, Nat.zero_lt_one⟩⟩
  have hb := Conv.betaId A (pathCompReflRightMotive A)
    (.refl (.idTy A (.bvar 0) (.bvar 0)) (.refl A (.bvar 0))) x hbaseLc hx
  simpa [pathCompReflRight, openBVar_lc hA] using hb

/-- Object-logic typing derivation for the right-unit law `p • refl y = p`. -/
theorem derives_pathCompReflRight {Γ : Ctx} {A x y p : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i))
    (hx : Derives Γ x A) (hy : Derives Γ y A) (hp : Derives Γ p (.idTy A x y)) :
    Derives Γ (pathCompReflRight A x y p)
      (.idTy (.idTy A x y) (pathComp A x y y p (.refl A y)) p) := by
  have hlcA := hA.lc.1; have hlcx := hx.lc.1; have hlcy := hy.lc.1; have hlcp := hp.lc.1
  have dA := toDeriv hA; have dx := toDeriv hx; have dy := toDeriv hy; have dp := toDeriv hp
  have hC : ∀ u, u ∉ (∅ : Finset ℕ) → ∀ v, v ∉ insert u (∅ : Finset ℕ) →
      ∀ r, r ∉ insert v (insert u (∅ : Finset ℕ)) →
      Derives ((r, .idTy A (.fvar u) (.fvar v)) :: (v, A) :: (u, A) :: Γ)
        (Term.open3 (.fvar u) (.fvar v) (.fvar r) (pathCompReflRightMotive A)) (.univ i) := by
    intro u _ v _ r _
    let Γ₃ : Ctx := (r, .idTy A (.fvar u) (.fvar v)) :: (v, A) :: (u, A) :: Γ
    have hA₃ : Derives Γ₃ A (.univ i) := ⟨dA.mono fun _ h ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))⟩
    have hu₃ : Derives Γ₃ (.fvar u) A := ⟨.var (by simp [Γ₃]) hlcA⟩
    have hv₃ : Derives Γ₃ (.fvar v) A := ⟨.var (by simp [Γ₃]) hlcA⟩
    have hr₃ : Derives Γ₃ (.fvar r) (.idTy A (.fvar u) (.fvar v)) :=
      ⟨.var (by simp [Γ₃]) ⟨hlcA, trivial, trivial⟩⟩
    have hId : Derives Γ₃ (.idTy A (.fvar u) (.fvar v)) (.univ i) :=
      deriv_idForm_ty hA₃ hu₃ hv₃
    have hpc : Derives Γ₃ (pathComp A (.fvar u) (.fvar v) (.fvar v) (.fvar r) (.refl A (.fvar v)))
        (.idTy A (.fvar u) (.fvar v)) :=
      derives_pathComp hA₃ hu₃ hv₃ hv₃ hr₃ (deriv_idIntro_ty hA₃ hv₃)
    have hres := deriv_idForm_ty hId hpc hr₃
    simpa [unfold_open3, pathCompReflRightMotive, openBVar_pathComp hlcA,
      openBVar_lc hlcA] using hres
  have hd : ∀ u, u ∉ (∅ : Finset ℕ) →
      Derives ((u, A) :: Γ)
        (Term.open0 (.fvar u) (.refl (.idTy A (.bvar 0) (.bvar 0)) (.refl A (.bvar 0))))
        (Term.open3 (.fvar u) (.fvar u) (.refl A (.fvar u)) (pathCompReflRightMotive A)) := by
    intro u _
    let Γ₁ : Ctx := (u, A) :: Γ
    have hA₁ : Derives Γ₁ A (.univ i) := ⟨dA.mono fun _ h ↦ List.mem_cons_of_mem _ h⟩
    have hu₁ : Derives Γ₁ (.fvar u) A := ⟨.var (List.mem_cons_self ..) hlcA⟩
    have hId : Derives Γ₁ (.idTy A (.fvar u) (.fvar u)) (.univ i) := deriv_idForm_ty hA₁ hu₁ hu₁
    have hrefl : Derives Γ₁ (.refl A (.fvar u)) (.idTy A (.fvar u) (.fvar u)) :=
      deriv_idIntro_ty hA₁ hu₁
    have hrr : Derives Γ₁ (.refl (.idTy A (.fvar u) (.fvar u)) (.refl A (.fvar u)))
        (.idTy (.idTy A (.fvar u) (.fvar u)) (.refl A (.fvar u)) (.refl A (.fvar u))) :=
      deriv_idIntro_ty hId hrefl
    have hpc : Derives Γ₁ (pathComp A (.fvar u) (.fvar u) (.fvar u) (.refl A (.fvar u))
        (.refl A (.fvar u))) (.idTy A (.fvar u) (.fvar u)) :=
      derives_pathComp hA₁ hu₁ hu₁ hu₁ hrefl hrefl
    have hTargetTy : Derives Γ₁ (.idTy (.idTy A (.fvar u) (.fvar u))
        (pathComp A (.fvar u) (.fvar u) (.fvar u) (.refl A (.fvar u)) (.refl A (.fvar u)))
        (.refl A (.fvar u))) (.univ i) :=
      deriv_idForm_ty hId hpc hrefl
    have hconv : Conv
        (.idTy (.idTy A (.fvar u) (.fvar u)) (.refl A (.fvar u)) (.refl A (.fvar u)))
        (.idTy (.idTy A (.fvar u) (.fvar u))
          (pathComp A (.fvar u) (.fvar u) (.fvar u) (.refl A (.fvar u)) (.refl A (.fvar u)))
          (.refl A (.fvar u))) :=
      .congIdTy (.refl _) (.symm (pathComp_refl_left hlcA (by trivial) (by trivial)
        ⟨hlcA, by trivial⟩)) (.refl _)
    have hcast := deriv_conv hrr hconv hTargetTy
    simpa [unfold_open3, pathCompReflRightMotive, openBVar_pathComp hlcA,
      openBVar_lc hlcA] using hcast
  have helim := Deriv.idElim ∅ dA
    (fun u hu v hv r hr ↦ Classical.choice (hC u hu v hv r hr))
    (fun u hu ↦ Classical.choice (hd u hu)) dx dy dp
  simpa [Papers.arxiv_2002_09282.pathCompReflRight, unfold_open3, pathCompReflRightMotive,
    openBVar_pathComp hlcA, openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcy,
      openBVar_lc hlcp] using ofDeriv helim

/-- Closed motive for right whiskering `α •_r q` (`bvar 2` = `p`, `bvar 1` = `p'`, `bvar 0` = `α`,
quantifying `q : Id A y z`). -/
@[expose] public def whiskerRMotive (A x y z : Term) : Term :=
  .pi (.idTy A y z) (.idTy (.idTy A x z)
    (pathComp A x y z (.bvar 3) (.bvar 0)) (pathComp A x y z (.bvar 2) (.bvar 0)))

/-- Closed reflexivity base case for right whiskering. -/
@[expose] public def whiskerRBase (A x y z : Term) : Term :=
  .lam (.idTy A y z) (.refl (.idTy A x z) (pathComp A x y z (.bvar 1) (.bvar 0)))

/-- Right whiskering `α •_r q : Id (Id A x z) (p • q) (p' • q)` built strictly by `IdInd`. -/
@[expose] public def whiskerR (A x y z p p' α q : Term) : Term :=
  .app (.idInd (.idTy A x y) (whiskerRMotive A x y z) (whiskerRBase A x y z) p p' α) q

/-- Closed motive for left whiskering `p •_l β` (`bvar 2` = `q`, `bvar 1` = `q'`, `bvar 0` = `β`,
quantifying `p : Id A x y`). -/
@[expose] public def whiskerLMotive (A x y z : Term) : Term :=
  .pi (.idTy A x y) (.idTy (.idTy A x z)
    (pathComp A x y z (.bvar 0) (.bvar 3)) (pathComp A x y z (.bvar 0) (.bvar 2)))

/-- Closed reflexivity base case for left whiskering. -/
@[expose] public def whiskerLBase (A x y z : Term) : Term :=
  .lam (.idTy A x y) (.refl (.idTy A x z) (pathComp A x y z (.bvar 0) (.bvar 1)))

/-- Left whiskering `p •_l β : Id (Id A x z) (p • q) (p • q')` built strictly by `IdInd`. -/
@[expose] public def whiskerL (A x y z p q q' β : Term) : Term :=
  .app (.idInd (.idTy A y z) (whiskerLMotive A x y z) (whiskerLBase A x y z) q q' β) p

/-- `openBVar` commutes with `whiskerR` when `A, x, y, z` are locally closed. -/
theorem openBVar_whiskerR {k : ℕ} {u A x y z p p' α q : Term}
    (hA : Term.LocallyClosed A) (hx : Term.LocallyClosed x)
    (hy : Term.LocallyClosed y) (hz : Term.LocallyClosed z) :
    Term.openBVar k u (whiskerR A x y z p p' α q) =
      whiskerR A x y z (Term.openBVar k u p) (Term.openBVar k u p')
        (Term.openBVar k u α) (Term.openBVar k u q) := by
  simp [whiskerR, whiskerRMotive, whiskerRBase, openBVar_pathComp hA,
    openBVar_lc hA, openBVar_lc hx, openBVar_lc hy, openBVar_lc hz]

/-- `openBVar` commutes with `whiskerL` when `A, x, y, z` are locally closed. -/
theorem openBVar_whiskerL {k : ℕ} {u A x y z p q q' β : Term}
    (hA : Term.LocallyClosed A) (hx : Term.LocallyClosed x)
    (hy : Term.LocallyClosed y) (hz : Term.LocallyClosed z) :
    Term.openBVar k u (whiskerL A x y z p q q' β) =
      whiskerL A x y z (Term.openBVar k u p) (Term.openBVar k u q)
        (Term.openBVar k u q') (Term.openBVar k u β) := by
  simp [whiskerL, whiskerLMotive, whiskerLBase, openBVar_pathComp hA,
    openBVar_lc hA, openBVar_lc hx, openBVar_lc hy, openBVar_lc hz]

/-- Judgmental computation rule for right whiskering on reflexivity:
`(refl p) •_r q ≡ refl (p • q)`. -/
theorem whiskerR_refl {A x y z p q : Term}
    (hA : Term.LocallyClosed A) (hx : Term.LocallyClosed x)
    (hy : Term.LocallyClosed y) (hz : Term.LocallyClosed z)
    (hp : Term.LocallyClosed p) (hq : Term.LocallyClosed q) :
    Conv (whiskerR A x y z p p (.refl (.idTy A x y) p) q)
      (.refl (.idTy A x z) (pathComp A x y z p q)) := by
  have h1 : Conv (.idInd (.idTy A x y) (whiskerRMotive A x y z) (whiskerRBase A x y z)
      p p (.refl (.idTy A x y) p))
      (.lam (.idTy A y z) (.refl (.idTy A x z) (pathComp A x y z p (.bvar 0)))) := by
    have hbaseLc : (whiskerRBase A x y z).lcAt 1 :=
      ⟨⟨Term.lcAt_mono (Nat.zero_le 1) hA, Term.lcAt_mono (Nat.zero_le 1) hy,
          Term.lcAt_mono (Nat.zero_le 1) hz⟩,
        ⟨⟨Term.lcAt_mono (Nat.zero_le 2) hA, Term.lcAt_mono (Nat.zero_le 2) hx,
          Term.lcAt_mono (Nat.zero_le 2) hz⟩,
          lcAt_pathComp hA (Term.lcAt_mono (Nat.zero_le 2) hx) (Term.lcAt_mono (Nat.zero_le 2) hy)
            (Term.lcAt_mono (Nat.zero_le 2) hz) (by simp) (by simp)⟩⟩
    have hb := Conv.betaId (.idTy A x y) (whiskerRMotive A x y z) (whiskerRBase A x y z) p
      hbaseLc hp
    simpa [whiskerRBase, openBVar_pathComp hA, openBVar_lc hA, openBVar_lc hx, openBVar_lc hy,
      openBVar_lc hz] using hb
  have h2 : Conv (.app (.lam (.idTy A y z) (.refl (.idTy A x z) (pathComp A x y z p (.bvar 0)))) q)
      (.refl (.idTy A x z) (pathComp A x y z p q)) := by
    have hbodyLc : (Term.refl (.idTy A x z) (pathComp A x y z p (.bvar 0))).lcAt 1 :=
      ⟨⟨Term.lcAt_mono (Nat.zero_le 1) hA, Term.lcAt_mono (Nat.zero_le 1) hx,
          Term.lcAt_mono (Nat.zero_le 1) hz⟩,
        lcAt_pathComp hA (Term.lcAt_mono (Nat.zero_le 1) hx) (Term.lcAt_mono (Nat.zero_le 1) hy)
          (Term.lcAt_mono (Nat.zero_le 1) hz) (Term.lcAt_mono (Nat.zero_le 1) hp) Nat.zero_lt_one⟩
    have hb := Conv.betaPi (.idTy A y z) (.refl (.idTy A x z) (pathComp A x y z p (.bvar 0))) q
      hbodyLc hq
    simpa [openBVar_pathComp hA, openBVar_lc hA, openBVar_lc hx, openBVar_lc hy, openBVar_lc hz,
      openBVar_lc hp] using hb
  exact .trans (.congApp h1 (.refl q)) h2

/-- Judgmental computation rule for left whiskering on reflexivity:
`p •_l (refl q) ≡ refl (p • q)`. -/
theorem whiskerL_refl {A x y z p q : Term}
    (hA : Term.LocallyClosed A) (hx : Term.LocallyClosed x)
    (hy : Term.LocallyClosed y) (hz : Term.LocallyClosed z)
    (hp : Term.LocallyClosed p) (hq : Term.LocallyClosed q) :
    Conv (whiskerL A x y z p q q (.refl (.idTy A y z) q))
      (.refl (.idTy A x z) (pathComp A x y z p q)) := by
  have h1 : Conv (.idInd (.idTy A y z) (whiskerLMotive A x y z) (whiskerLBase A x y z)
      q q (.refl (.idTy A y z) q))
      (.lam (.idTy A x y) (.refl (.idTy A x z) (pathComp A x y z (.bvar 0) q))) := by
    have hbaseLc : (whiskerLBase A x y z).lcAt 1 :=
      ⟨⟨Term.lcAt_mono (Nat.zero_le 1) hA, Term.lcAt_mono (Nat.zero_le 1) hx,
          Term.lcAt_mono (Nat.zero_le 1) hy⟩,
        ⟨⟨Term.lcAt_mono (Nat.zero_le 2) hA, Term.lcAt_mono (Nat.zero_le 2) hx,
          Term.lcAt_mono (Nat.zero_le 2) hz⟩,
          lcAt_pathComp hA (Term.lcAt_mono (Nat.zero_le 2) hx) (Term.lcAt_mono (Nat.zero_le 2) hy)
            (Term.lcAt_mono (Nat.zero_le 2) hz) (by simp) (by simp)⟩⟩
    have hb := Conv.betaId (.idTy A y z) (whiskerLMotive A x y z) (whiskerLBase A x y z) q
      hbaseLc hq
    simpa [whiskerLBase, openBVar_pathComp hA, openBVar_lc hA, openBVar_lc hx, openBVar_lc hy,
      openBVar_lc hz] using hb
  have h2 : Conv (.app (.lam (.idTy A x y) (.refl (.idTy A x z) (pathComp A x y z (.bvar 0) q))) p)
      (.refl (.idTy A x z) (pathComp A x y z p q)) := by
    have hbodyLc : (Term.refl (.idTy A x z) (pathComp A x y z (.bvar 0) q)).lcAt 1 :=
      ⟨⟨Term.lcAt_mono (Nat.zero_le 1) hA, Term.lcAt_mono (Nat.zero_le 1) hx,
          Term.lcAt_mono (Nat.zero_le 1) hz⟩,
        lcAt_pathComp hA (Term.lcAt_mono (Nat.zero_le 1) hx) (Term.lcAt_mono (Nat.zero_le 1) hy)
          (Term.lcAt_mono (Nat.zero_le 1) hz) Nat.zero_lt_one (Term.lcAt_mono (Nat.zero_le 1) hq)⟩
    have hb := Conv.betaPi (.idTy A x y) (.refl (.idTy A x z) (pathComp A x y z (.bvar 0) q)) p
      hbodyLc hp
    simpa [openBVar_pathComp hA, openBVar_lc hA, openBVar_lc hx, openBVar_lc hy, openBVar_lc hz,
      openBVar_lc hq] using hb
  exact .trans (.congApp h1 (.refl p)) h2

/-- Object-logic typing derivation for right whiskering `α •_r q`. -/
theorem derives_whiskerR {Γ : Ctx} {A x y z p p' α q : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i))
    (hx : Derives Γ x A) (hy : Derives Γ y A) (hz : Derives Γ z A)
    (hp : Derives Γ p (.idTy A x y)) (hp' : Derives Γ p' (.idTy A x y))
    (hα : Derives Γ α (.idTy (.idTy A x y) p p')) (hq : Derives Γ q (.idTy A y z)) :
    Derives Γ (whiskerR A x y z p p' α q)
      (.idTy (.idTy A x z) (pathComp A x y z p q) (pathComp A x y z p' q)) := by
  have hlcA := hA.lc.1; have hlcx := hx.lc.1; have hlcy := hy.lc.1; have hlcz := hz.lc.1
  have hlcp := hp.lc.1; have hlcp' := hp'.lc.1; have hlcq := hq.lc.1
  have hIdxy : Derives Γ (.idTy A x y) (.univ i) := deriv_idForm_ty hA hx hy
  have hIdyz : Derives Γ (.idTy A y z) (.univ i) := deriv_idForm_ty hA hy hz
  have hIdxz : Derives Γ (.idTy A x z) (.univ i) := deriv_idForm_ty hA hx hz
  have dIdxy := toDeriv hIdxy; have dp := toDeriv hp; have dp' := toDeriv hp'
  have dα := toDeriv hα; have dq := toDeriv hq
  have hC : ∀ u, u ∉ (∅ : Finset ℕ) → ∀ v, v ∉ insert u (∅ : Finset ℕ) →
      ∀ r, r ∉ insert v (insert u (∅ : Finset ℕ)) →
      Derives ((r, .idTy (.idTy A x y) (.fvar u) (.fvar v)) ::
          (v, .idTy A x y) :: (u, .idTy A x y) :: Γ)
        (Term.open3 (.fvar u) (.fvar v) (.fvar r) (whiskerRMotive A x y z)) (.univ i) := by
    intro u _ v _ r _
    let Γ₃ : Ctx := (r, .idTy (.idTy A x y) (.fvar u) (.fvar v)) ::
      (v, .idTy A x y) :: (u, .idTy A x y) :: Γ
    have hwk : ∀ t T, Derives Γ t T → Derives Γ₃ t T := fun _ _ h ↦ h.mono fun _ hm ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    obtain ⟨dIdyz₃⟩ := hwk _ _ hIdyz
    have hbody : ∀ w, w ∉ (∅ : Finset ℕ) →
        Derives ((w, .idTy A y z) :: Γ₃)
          (.idTy (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar w))
            (pathComp A x y z (.fvar v) (.fvar w))) (.univ i) := by
      intro w _
      let Γ₄ : Ctx := (w, .idTy A y z) :: Γ₃
      have hwk4 : ∀ t T, Derives Γ t T → Derives Γ₄ t T :=
        fun _ _ h ↦ (hwk _ _ h).mono fun _ hm ↦ List.mem_cons_of_mem _ hm
      have hu : Derives Γ₄ (.fvar u) (.idTy A x y) :=
        ⟨.var (by simp [Γ₄, Γ₃]) ⟨hlcA, hlcx, hlcy⟩⟩
      have hv : Derives Γ₄ (.fvar v) (.idTy A x y) :=
        ⟨.var (by simp [Γ₄, Γ₃]) ⟨hlcA, hlcx, hlcy⟩⟩
      have hw : Derives Γ₄ (.fvar w) (.idTy A y z) :=
        ⟨.var (by simp [Γ₄]) ⟨hlcA, hlcy, hlcz⟩⟩
      exact deriv_idForm_ty (hwk4 _ _ hIdxz)
        (derives_pathComp (hwk4 _ _ hA) (hwk4 _ _ hx) (hwk4 _ _ hy) (hwk4 _ _ hz) hu hw)
        (derives_pathComp (hwk4 _ _ hA) (hwk4 _ _ hx) (hwk4 _ _ hy) (hwk4 _ _ hz) hv hw)
    have hpi : Deriv Γ₃ (.pi (.idTy A y z) (.idTy (.idTy A x z)
        (pathComp A x y z (.fvar u) (.bvar 0)) (pathComp A x y z (.fvar v) (.bvar 0)))) (.univ i) :=
      .piForm ∅ (toDeriv (hwk _ _ hIdyz)) fun w hw ↦ by
        have db := toDeriv (hbody w hw)
        simpa [openBVar_pathComp hlcA, openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcy,
          openBVar_lc hlcz] using db
    simpa [unfold_open3, whiskerRMotive, openBVar_pathComp hlcA, openBVar_lc hlcA, openBVar_lc hlcx,
      openBVar_lc hlcy, openBVar_lc hlcz] using ofDeriv hpi
  have hd : ∀ u, u ∉ (∅ : Finset ℕ) →
      Derives ((u, .idTy A x y) :: Γ) (Term.open0 (.fvar u) (whiskerRBase A x y z))
        (Term.open3 (.fvar u) (.fvar u) (.refl (.idTy A x y) (.fvar u))
          (whiskerRMotive A x y z)) := by
    intro u _
    let Γ₁ : Ctx := (u, .idTy A x y) :: Γ
    have hwk1 : ∀ t T, Derives Γ t T → Derives Γ₁ t T :=
      fun _ _ h ↦ h.mono fun _ hm ↦ List.mem_cons_of_mem _ hm
    have hbody : ∀ w, w ∉ (∅ : Finset ℕ) →
        Derives ((w, .idTy A y z) :: Γ₁)
          (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar w)))
          (.idTy (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar w))
            (pathComp A x y z (.fvar u) (.fvar w))) := by
      intro w _
      let Γ₂ : Ctx := (w, .idTy A y z) :: Γ₁
      have hwk2 : ∀ t T, Derives Γ t T → Derives Γ₂ t T :=
        fun _ _ h ↦ (hwk1 _ _ h).mono fun _ hm ↦ List.mem_cons_of_mem _ hm
      have hu : Derives Γ₂ (.fvar u) (.idTy A x y) :=
        ⟨.var (by simp [Γ₂, Γ₁]) ⟨hlcA, hlcx, hlcy⟩⟩
      have hw : Derives Γ₂ (.fvar w) (.idTy A y z) :=
        ⟨.var (by simp [Γ₂]) ⟨hlcA, hlcy, hlcz⟩⟩
      exact deriv_idIntro_ty (hwk2 _ _ hIdxz)
        (derives_pathComp (hwk2 _ _ hA) (hwk2 _ _ hx) (hwk2 _ _ hy) (hwk2 _ _ hz) hu hw)
    have hlam : Deriv Γ₁ (.lam (.idTy A y z) (.refl (.idTy A x z)
          (pathComp A x y z (.fvar u) (.bvar 0))))
        (.pi (.idTy A y z) (.idTy (.idTy A x z)
          (pathComp A x y z (.fvar u) (.bvar 0)) (pathComp A x y z (.fvar u) (.bvar 0)))) :=
      .piIntro ∅ (toDeriv (hwk1 _ _ hIdyz)) fun w hw ↦ by
        have db := toDeriv (hbody w hw)
        simpa [openBVar_pathComp hlcA, openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcy,
          openBVar_lc hlcz] using db
    simpa [unfold_open3, whiskerRBase, whiskerRMotive, openBVar_pathComp hlcA, openBVar_lc hlcA,
      openBVar_lc hlcx, openBVar_lc hlcy, openBVar_lc hlcz] using ofDeriv hlam
  have helim := Deriv.idElim ∅ dIdxy
    (fun u hu v hv r hr ↦ toDeriv (hC u hu v hv r hr))
    (fun u hu ↦ toDeriv (hd u hu)) dp dp' dα
  have hty : Term.open3 p p' α (whiskerRMotive A x y z) =
      .pi (.idTy A y z) (.idTy (.idTy A x z)
        (pathComp A x y z p (.bvar 0)) (pathComp A x y z p' (.bvar 0))) := by
    simp [unfold_open3, whiskerRMotive, openBVar_pathComp hlcA, openBVar_lc hlcA, openBVar_lc hlcx,
      openBVar_lc hlcy, openBVar_lc hlcz, openBVar_lc hlcp, openBVar_lc hlcp']
  rw [hty] at helim
  have happ := Deriv.piElim helim dq
  simpa [Papers.arxiv_2002_09282.whiskerR, openBVar_pathComp hlcA, openBVar_lc hlcA,
    openBVar_lc hlcx, openBVar_lc hlcy, openBVar_lc hlcz, openBVar_lc hlcp, openBVar_lc hlcp',
      openBVar_lc hlcq] using ofDeriv happ

/-- Object-logic typing derivation for left whiskering `p •_l β`. -/
theorem derives_whiskerL {Γ : Ctx} {A x y z p q q' β : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i))
    (hx : Derives Γ x A) (hy : Derives Γ y A) (hz : Derives Γ z A)
    (hp : Derives Γ p (.idTy A x y))
    (hq : Derives Γ q (.idTy A y z)) (hq' : Derives Γ q' (.idTy A y z))
    (hβ : Derives Γ β (.idTy (.idTy A y z) q q')) :
    Derives Γ (whiskerL A x y z p q q' β)
      (.idTy (.idTy A x z) (pathComp A x y z p q) (pathComp A x y z p q')) := by
  have hlcA := hA.lc.1; have hlcx := hx.lc.1; have hlcy := hy.lc.1; have hlcz := hz.lc.1
  have hlcp := hp.lc.1; have hlcq := hq.lc.1; have hlcq' := hq'.lc.1
  have hIdxy : Derives Γ (.idTy A x y) (.univ i) := deriv_idForm_ty hA hx hy
  have hIdyz : Derives Γ (.idTy A y z) (.univ i) := deriv_idForm_ty hA hy hz
  have hIdxz : Derives Γ (.idTy A x z) (.univ i) := deriv_idForm_ty hA hx hz
  have dIdyz := toDeriv hIdyz; have dp := toDeriv hp; have dq := toDeriv hq; have dq' := toDeriv hq'
  have dβ := toDeriv hβ
  have hC : ∀ u, u ∉ (∅ : Finset ℕ) → ∀ v, v ∉ insert u (∅ : Finset ℕ) →
      ∀ r, r ∉ insert v (insert u (∅ : Finset ℕ)) →
      Derives ((r, .idTy (.idTy A y z) (.fvar u) (.fvar v)) ::
          (v, .idTy A y z) :: (u, .idTy A y z) :: Γ)
        (Term.open3 (.fvar u) (.fvar v) (.fvar r) (whiskerLMotive A x y z)) (.univ i) := by
    intro u _ v _ r _
    let Γ₃ : Ctx := (r, .idTy (.idTy A y z) (.fvar u) (.fvar v)) ::
      (v, .idTy A y z) :: (u, .idTy A y z) :: Γ
    have hwk : ∀ t T, Derives Γ t T → Derives Γ₃ t T := fun _ _ h ↦ h.mono fun _ hm ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    have hbody : ∀ w, w ∉ (∅ : Finset ℕ) →
        Derives ((w, .idTy A x y) :: Γ₃)
          (.idTy (.idTy A x z) (pathComp A x y z (.fvar w) (.fvar u))
            (pathComp A x y z (.fvar w) (.fvar v))) (.univ i) := by
      intro w _
      let Γ₄ : Ctx := (w, .idTy A x y) :: Γ₃
      have hwk4 : ∀ t T, Derives Γ t T → Derives Γ₄ t T :=
        fun _ _ h ↦ (hwk _ _ h).mono fun _ hm ↦ List.mem_cons_of_mem _ hm
      have hu : Derives Γ₄ (.fvar u) (.idTy A y z) :=
        ⟨.var (by simp [Γ₄, Γ₃]) ⟨hlcA, hlcy, hlcz⟩⟩
      have hv : Derives Γ₄ (.fvar v) (.idTy A y z) :=
        ⟨.var (by simp [Γ₄, Γ₃]) ⟨hlcA, hlcy, hlcz⟩⟩
      have hw : Derives Γ₄ (.fvar w) (.idTy A x y) :=
        ⟨.var (by simp [Γ₄]) ⟨hlcA, hlcx, hlcy⟩⟩
      exact deriv_idForm_ty (hwk4 _ _ hIdxz)
        (derives_pathComp (hwk4 _ _ hA) (hwk4 _ _ hx) (hwk4 _ _ hy) (hwk4 _ _ hz) hw hu)
        (derives_pathComp (hwk4 _ _ hA) (hwk4 _ _ hx) (hwk4 _ _ hy) (hwk4 _ _ hz) hw hv)
    have hpi : Deriv Γ₃ (.pi (.idTy A x y) (.idTy (.idTy A x z)
        (pathComp A x y z (.bvar 0) (.fvar u)) (pathComp A x y z (.bvar 0) (.fvar v)))) (.univ i) :=
      .piForm ∅ (toDeriv (hwk _ _ hIdxy)) fun w hw ↦ by
        have db := toDeriv (hbody w hw)
        simpa [openBVar_pathComp hlcA, openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcy,
          openBVar_lc hlcz] using db
    simpa [unfold_open3, whiskerLMotive, openBVar_pathComp hlcA, openBVar_lc hlcA, openBVar_lc hlcx,
      openBVar_lc hlcy, openBVar_lc hlcz] using ofDeriv hpi
  have hd : ∀ u, u ∉ (∅ : Finset ℕ) →
      Derives ((u, .idTy A y z) :: Γ) (Term.open0 (.fvar u) (whiskerLBase A x y z))
        (Term.open3 (.fvar u) (.fvar u) (.refl (.idTy A y z) (.fvar u))
          (whiskerLMotive A x y z)) := by
    intro u _
    let Γ₁ : Ctx := (u, .idTy A y z) :: Γ
    have hwk1 : ∀ t T, Derives Γ t T → Derives Γ₁ t T :=
      fun _ _ h ↦ h.mono fun _ hm ↦ List.mem_cons_of_mem _ hm
    have hbody : ∀ w, w ∉ (∅ : Finset ℕ) →
        Derives ((w, .idTy A x y) :: Γ₁)
          (.refl (.idTy A x z) (pathComp A x y z (.fvar w) (.fvar u)))
          (.idTy (.idTy A x z) (pathComp A x y z (.fvar w) (.fvar u))
            (pathComp A x y z (.fvar w) (.fvar u))) := by
      intro w _
      let Γ₂ : Ctx := (w, .idTy A x y) :: Γ₁
      have hwk2 : ∀ t T, Derives Γ t T → Derives Γ₂ t T :=
        fun _ _ h ↦ (hwk1 _ _ h).mono fun _ hm ↦ List.mem_cons_of_mem _ hm
      have hu : Derives Γ₂ (.fvar u) (.idTy A y z) :=
        ⟨.var (by simp [Γ₂, Γ₁]) ⟨hlcA, hlcy, hlcz⟩⟩
      have hw : Derives Γ₂ (.fvar w) (.idTy A x y) :=
        ⟨.var (by simp [Γ₂]) ⟨hlcA, hlcx, hlcy⟩⟩
      exact deriv_idIntro_ty (hwk2 _ _ hIdxz)
        (derives_pathComp (hwk2 _ _ hA) (hwk2 _ _ hx) (hwk2 _ _ hy) (hwk2 _ _ hz) hw hu)
    have hlam : Deriv Γ₁ (.lam (.idTy A x y) (.refl (.idTy A x z)
          (pathComp A x y z (.bvar 0) (.fvar u))))
        (.pi (.idTy A x y) (.idTy (.idTy A x z)
          (pathComp A x y z (.bvar 0) (.fvar u)) (pathComp A x y z (.bvar 0) (.fvar u)))) :=
      .piIntro ∅ (toDeriv (hwk1 _ _ hIdxy)) fun w hw ↦ by
        have db := toDeriv (hbody w hw)
        simpa [openBVar_pathComp hlcA, openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcy,
          openBVar_lc hlcz] using db
    simpa [unfold_open3, whiskerLBase, whiskerLMotive, openBVar_pathComp hlcA, openBVar_lc hlcA,
      openBVar_lc hlcx, openBVar_lc hlcy, openBVar_lc hlcz] using ofDeriv hlam
  have helim := Deriv.idElim ∅ dIdyz
    (fun u hu v hv r hr ↦ toDeriv (hC u hu v hv r hr))
    (fun u hu ↦ toDeriv (hd u hu)) dq dq' dβ
  have hty : Term.open3 q q' β (whiskerLMotive A x y z) =
      .pi (.idTy A x y) (.idTy (.idTy A x z)
        (pathComp A x y z (.bvar 0) q) (pathComp A x y z (.bvar 0) q')) := by
    simp [unfold_open3, whiskerLMotive, openBVar_pathComp hlcA, openBVar_lc hlcA, openBVar_lc hlcx,
      openBVar_lc hlcy, openBVar_lc hlcz, openBVar_lc hlcq, openBVar_lc hlcq']
  rw [hty] at helim
  have happ := Deriv.piElim helim dp
  simpa [Papers.arxiv_2002_09282.whiskerL, openBVar_pathComp hlcA, openBVar_lc hlcA,
    openBVar_lc hlcx, openBVar_lc hlcy, openBVar_lc hlcz, openBVar_lc hlcp, openBVar_lc hlcq,
      openBVar_lc hlcq'] using ofDeriv happ

/-- First horizontal composition of 2-paths (`horiz_pathcomp`, `main.tex:318-319`):
`(α •_r q) • (p' •_l β)`. -/
@[expose] public def horizPathComp (A x y z p p' q q' α β : Term) : Term :=
  pathComp (.idTy A x z) (pathComp A x y z p q) (pathComp A x y z p' q) (pathComp A x y z p' q')
    (whiskerR A x y z p p' α q) (whiskerL A x y z p' q q' β)

/-- Second horizontal composition of 2-paths (`horiz_pathcomp'`, `main.tex:318-319`):
`(p •_l β) • (α •_r q')`. -/
@[expose] public def horizPathComp' (A x y z p p' q q' α β : Term) : Term :=
  pathComp (.idTy A x z) (pathComp A x y z p q) (pathComp A x y z p q') (pathComp A x y z p' q')
    (whiskerL A x y z p q q' β) (whiskerR A x y z p p' α q')

/-- `openBVar` commutes with `horizPathComp`. -/
theorem openBVar_horizPathComp {k : ℕ} {u A x y z p p' q q' α β : Term}
    (hA : Term.LocallyClosed A) (hx : Term.LocallyClosed x)
    (hy : Term.LocallyClosed y) (hz : Term.LocallyClosed z) :
    Term.openBVar k u (horizPathComp A x y z p p' q q' α β) =
      horizPathComp A x y z (Term.openBVar k u p) (Term.openBVar k u p')
        (Term.openBVar k u q) (Term.openBVar k u q')
        (Term.openBVar k u α) (Term.openBVar k u β) := by
  have hIdxz : Term.LocallyClosed (.idTy A x z) := ⟨hA, hx, hz⟩
  simp only [horizPathComp, openBVar_pathComp hIdxz, openBVar_pathComp hA,
    openBVar_whiskerR hA hx hy hz, openBVar_whiskerL hA hx hy hz,
    openBVar_lc hx, openBVar_lc hy, openBVar_lc hz]

/-- `openBVar` commutes with `horizPathComp'`. -/
theorem openBVar_horizPathComp' {k : ℕ} {u A x y z p p' q q' α β : Term}
    (hA : Term.LocallyClosed A) (hx : Term.LocallyClosed x)
    (hy : Term.LocallyClosed y) (hz : Term.LocallyClosed z) :
    Term.openBVar k u (horizPathComp' A x y z p p' q q' α β) =
      horizPathComp' A x y z (Term.openBVar k u p) (Term.openBVar k u p')
        (Term.openBVar k u q) (Term.openBVar k u q')
        (Term.openBVar k u α) (Term.openBVar k u β) := by
  have hIdxz : Term.LocallyClosed (.idTy A x z) := ⟨hA, hx, hz⟩
  simp only [horizPathComp', openBVar_pathComp hIdxz, openBVar_pathComp hA,
    openBVar_whiskerR hA hx hy hz, openBVar_whiskerL hA hx hy hz,
    openBVar_lc hx, openBVar_lc hy, openBVar_lc hz]

/-- Object-logic typing derivation for `horiz_pathcomp` (`main.tex:318-319`). -/
theorem derives_horizPathComp {Γ : Ctx} {A x y z p p' q q' α β : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i))
    (hx : Derives Γ x A) (hy : Derives Γ y A) (hz : Derives Γ z A)
    (hp : Derives Γ p (.idTy A x y)) (hp' : Derives Γ p' (.idTy A x y))
    (hq : Derives Γ q (.idTy A y z)) (hq' : Derives Γ q' (.idTy A y z))
    (hα : Derives Γ α (.idTy (.idTy A x y) p p'))
    (hβ : Derives Γ β (.idTy (.idTy A y z) q q')) :
    Derives Γ (horizPathComp A x y z p p' q q' α β)
      (.idTy (.idTy A x z) (pathComp A x y z p q) (pathComp A x y z p' q')) :=
  derives_pathComp (deriv_idForm_ty hA hx hz)
    (derives_pathComp hA hx hy hz hp hq)
    (derives_pathComp hA hx hy hz hp' hq)
    (derives_pathComp hA hx hy hz hp' hq')
    (derives_whiskerR hA hx hy hz hp hp' hα hq)
    (derives_whiskerL hA hx hy hz hp' hq hq' hβ)

/-- Object-logic typing derivation for `horiz_pathcomp'` (`main.tex:318-319`). -/
theorem derives_horizPathComp' {Γ : Ctx} {A x y z p p' q q' α β : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i))
    (hx : Derives Γ x A) (hy : Derives Γ y A) (hz : Derives Γ z A)
    (hp : Derives Γ p (.idTy A x y)) (hp' : Derives Γ p' (.idTy A x y))
    (hq : Derives Γ q (.idTy A y z)) (hq' : Derives Γ q' (.idTy A y z))
    (hα : Derives Γ α (.idTy (.idTy A x y) p p'))
    (hβ : Derives Γ β (.idTy (.idTy A y z) q q')) :
    Derives Γ (horizPathComp' A x y z p p' q q' α β)
      (.idTy (.idTy A x z) (pathComp A x y z p q) (pathComp A x y z p' q')) :=
  derives_pathComp (deriv_idForm_ty hA hx hz)
    (derives_pathComp hA hx hy hz hp hq)
    (derives_pathComp hA hx hy hz hp hq')
    (derives_pathComp hA hx hy hz hp' hq')
    (derives_whiskerL hA hx hy hz hp hq hq' hβ)
    (derives_whiskerR hA hx hy hz hp hp' hα hq')

/-- Object-logic proof term witnessing `horiz_pathcomp α β = horiz_pathcomp' α β` (`main.tex:318`,
Figure 1), constructed by nested path induction (`IdInd`) on `α` and `β` without UIP. -/
@[expose] public def horizPathCompEqTerm (A x y z p p' q q' α β : Term) : Term :=
  let outerMotive : Term :=
    .idTy (.idTy (.idTy A x z) (pathComp A x y z (.bvar 2) q) (pathComp A x y z (.bvar 1) q'))
      (horizPathComp A x y z (.bvar 2) (.bvar 1) q q' (.bvar 0) β)
      (horizPathComp' A x y z (.bvar 2) (.bvar 1) q q' (.bvar 0) β)
  let innerMotive : Term :=
    .idTy (.idTy (.idTy A x z) (pathComp A x y z (.bvar 3) (.bvar 2))
        (pathComp A x y z (.bvar 3) (.bvar 1)))
      (horizPathComp A x y z (.bvar 3) (.bvar 3) (.bvar 2) (.bvar 1)
        (.refl (.idTy A x y) (.bvar 3)) (.bvar 0))
      (horizPathComp' A x y z (.bvar 3) (.bvar 3) (.bvar 2) (.bvar 1)
        (.refl (.idTy A x y) (.bvar 3)) (.bvar 0))
  let innerBase : Term :=
    .refl (.idTy (.idTy A x z) (pathComp A x y z (.bvar 1) (.bvar 0))
        (pathComp A x y z (.bvar 1) (.bvar 0)))
      (.refl (.idTy A x z) (pathComp A x y z (.bvar 1) (.bvar 0)))
  let outerBase : Term :=
    .idInd (.idTy A y z) innerMotive innerBase q q' β
  .idInd (.idTy A x y) outerMotive outerBase p p' α

/-- **Section 5 / Figure 1 Theorem (`main.tex:318`)**:
Inside the deeply embedded intensional MLTT object logic `IsabelleHoTTSystem` (with zero UIP /
Axiom K), the two horizontal compositions `horiz_pathcomp` and `horiz_pathcomp'` are
propositionally equal. -/
theorem horizPathComp_eq_horizPathComp' {Γ : Ctx} {A x y z p p' q q' α β : Term} {i : Lvl}
    (hA : Derives Γ A (.univ i))
    (hx : Derives Γ x A) (hy : Derives Γ y A) (hz : Derives Γ z A)
    (hp : Derives Γ p (.idTy A x y)) (hp' : Derives Γ p' (.idTy A x y))
    (hq : Derives Γ q (.idTy A y z)) (hq' : Derives Γ q' (.idTy A y z))
    (hα : Derives Γ α (.idTy (.idTy A x y) p p'))
    (hβ : Derives Γ β (.idTy (.idTy A y z) q q')) :
    Derives Γ (horizPathCompEqTerm A x y z p p' q q' α β)
      (.idTy (.idTy (.idTy A x z) (pathComp A x y z p q) (pathComp A x y z p' q'))
        (horizPathComp A x y z p p' q q' α β)
        (horizPathComp' A x y z p p' q q' α β)) := by
  have hlcA := hA.lc.1; have hlcx := hx.lc.1; have hlcy := hy.lc.1; have hlcz := hz.lc.1
  have hlcp := hp.lc.1; have hlcp' := hp'.lc.1; have hlcq := hq.lc.1; have hlcq' := hq'.lc.1
  have hlcα := hα.lc.1; have hlcβ := hβ.lc.1
  have hIdxy : Derives Γ (.idTy A x y) (.univ i) := deriv_idForm_ty hA hx hy
  have hIdyz : Derives Γ (.idTy A y z) (.univ i) := deriv_idForm_ty hA hy hz
  have hIdxz : Derives Γ (.idTy A x z) (.univ i) := deriv_idForm_ty hA hx hz
  have dIdxy := toDeriv hIdxy; have dp := toDeriv hp; have dp' := toDeriv hp'; have dα := toDeriv hα
  let outerMotive : Term :=
    .idTy (.idTy (.idTy A x z) (pathComp A x y z (.bvar 2) q) (pathComp A x y z (.bvar 1) q'))
      (horizPathComp A x y z (.bvar 2) (.bvar 1) q q' (.bvar 0) β)
      (horizPathComp' A x y z (.bvar 2) (.bvar 1) q q' (.bvar 0) β)
  let innerMotive : Term :=
    .idTy (.idTy (.idTy A x z) (pathComp A x y z (.bvar 3) (.bvar 2))
        (pathComp A x y z (.bvar 3) (.bvar 1)))
      (horizPathComp A x y z (.bvar 3) (.bvar 3) (.bvar 2) (.bvar 1)
        (.refl (.idTy A x y) (.bvar 3)) (.bvar 0))
      (horizPathComp' A x y z (.bvar 3) (.bvar 3) (.bvar 2) (.bvar 1)
        (.refl (.idTy A x y) (.bvar 3)) (.bvar 0))
  let innerBase : Term :=
    .refl (.idTy (.idTy A x z) (pathComp A x y z (.bvar 1) (.bvar 0))
        (pathComp A x y z (.bvar 1) (.bvar 0)))
      (.refl (.idTy A x z) (pathComp A x y z (.bvar 1) (.bvar 0)))
  let outerBase : Term := .idInd (.idTy A y z) innerMotive innerBase q q' β
  have hC : ∀ u, u ∉ (∅ : Finset ℕ) → ∀ v, v ∉ insert u (∅ : Finset ℕ) →
      ∀ γ, γ ∉ insert v (insert u (∅ : Finset ℕ)) →
      Derives ((γ, .idTy (.idTy A x y) (.fvar u) (.fvar v)) ::
          (v, .idTy A x y) :: (u, .idTy A x y) :: Γ)
        (Term.open3 (.fvar u) (.fvar v) (.fvar γ) outerMotive) (.univ i) := by
    intro u _ v _ γ _
    let Γ₃ : Ctx := (γ, .idTy (.idTy A x y) (.fvar u) (.fvar v)) ::
      (v, .idTy A x y) :: (u, .idTy A x y) :: Γ
    have hwk : ∀ t T, Derives Γ t T → Derives Γ₃ t T := fun _ _ h ↦ h.mono fun _ hm ↦
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    have hu : Derives Γ₃ (.fvar u) (.idTy A x y) := ⟨.var (by simp [Γ₃]) ⟨hlcA, hlcx, hlcy⟩⟩
    have hv : Derives Γ₃ (.fvar v) (.idTy A x y) := ⟨.var (by simp [Γ₃]) ⟨hlcA, hlcx, hlcy⟩⟩
    have hγ : Derives Γ₃ (.fvar γ) (.idTy (.idTy A x y) (.fvar u) (.fvar v)) :=
      ⟨.var (by simp [Γ₃]) ⟨⟨hlcA, hlcx, hlcy⟩, trivial, trivial⟩⟩
    have h2ty := deriv_idForm_ty (hwk _ _ hIdxz)
      (derives_pathComp (hwk _ _ hA) (hwk _ _ hx) (hwk _ _ hy) (hwk _ _ hz) hu (hwk _ _ hq))
      (derives_pathComp (hwk _ _ hA) (hwk _ _ hx) (hwk _ _ hy) (hwk _ _ hz) hv (hwk _ _ hq'))
    have hhc := derives_horizPathComp (hwk _ _ hA) (hwk _ _ hx) (hwk _ _ hy) (hwk _ _ hz)
      hu hv (hwk _ _ hq) (hwk _ _ hq') hγ (hwk _ _ hβ)
    have hhc' := derives_horizPathComp' (hwk _ _ hA) (hwk _ _ hx) (hwk _ _ hy) (hwk _ _ hz)
      hu hv (hwk _ _ hq) (hwk _ _ hq') hγ (hwk _ _ hβ)
    have hres := deriv_idForm_ty h2ty hhc hhc'
    simpa [unfold_open3, outerMotive, openBVar_pathComp hlcA,
      openBVar_horizPathComp hlcA hlcx hlcy hlcz,
      openBVar_horizPathComp' hlcA hlcx hlcy hlcz, openBVar_lc hlcA, openBVar_lc hlcx,
        openBVar_lc hlcy, openBVar_lc hlcz, openBVar_lc hlcq, openBVar_lc hlcq',
          openBVar_lc hlcβ] using hres
  have hd : ∀ u, u ∉ (∅ : Finset ℕ) →
      Derives ((u, .idTy A x y) :: Γ) (Term.open0 (.fvar u) outerBase)
        (Term.open3 (.fvar u) (.fvar u) (.refl (.idTy A x y) (.fvar u)) outerMotive) := by
    intro u _
    let Γ₁ : Ctx := (u, .idTy A x y) :: Γ
    have hwk1 : ∀ t T, Derives Γ t T → Derives Γ₁ t T :=
      fun _ _ h ↦ h.mono fun _ hm ↦ List.mem_cons_of_mem _ hm
    have hu₁ : Derives Γ₁ (.fvar u) (.idTy A x y) := ⟨.var (by simp [Γ₁]) ⟨hlcA, hlcx, hlcy⟩⟩
    have hru₁ : Derives Γ₁ (.refl (.idTy A x y) (.fvar u))
        (.idTy (.idTy A x y) (.fvar u) (.fvar u)) := deriv_idIntro_ty (hwk1 _ _ hIdxy) hu₁
    have dIdyz₁ := toDeriv (hwk1 _ _ hIdyz)
    have dq₁ := toDeriv (hwk1 _ _ hq); have dq'₁ := toDeriv (hwk1 _ _ hq')
    have dβ₁ := toDeriv (hwk1 _ _ hβ)
    let iMot : Term :=
      .idTy (.idTy (.idTy A x z) (pathComp A x y z (.fvar u) (.bvar 2))
          (pathComp A x y z (.fvar u) (.bvar 1)))
        (horizPathComp A x y z (.fvar u) (.fvar u) (.bvar 2) (.bvar 1)
          (.refl (.idTy A x y) (.fvar u)) (.bvar 0))
        (horizPathComp' A x y z (.fvar u) (.fvar u) (.bvar 2) (.bvar 1)
          (.refl (.idTy A x y) (.fvar u)) (.bvar 0))
    let iBase : Term :=
      .refl (.idTy (.idTy A x z) (pathComp A x y z (.fvar u) (.bvar 0))
          (pathComp A x y z (.fvar u) (.bvar 0)))
        (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.bvar 0)))
    have hCi : ∀ s, s ∉ (∅ : Finset ℕ) → ∀ t, t ∉ insert s (∅ : Finset ℕ) →
        ∀ δ, δ ∉ insert t (insert s (∅ : Finset ℕ)) →
        Derives ((δ, .idTy (.idTy A y z) (.fvar s) (.fvar t)) ::
            (t, .idTy A y z) :: (s, .idTy A y z) :: Γ₁)
          (Term.open3 (.fvar s) (.fvar t) (.fvar δ) iMot) (.univ i) := by
      intro s _ t _ δ _
      let Γ₄ : Ctx := (δ, .idTy (.idTy A y z) (.fvar s) (.fvar t)) ::
        (t, .idTy A y z) :: (s, .idTy A y z) :: Γ₁
      have hwk4 : ∀ a T, Derives Γ₁ a T → Derives Γ₄ a T := fun _ _ h ↦ h.mono fun _ hm ↦
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      have hs : Derives Γ₄ (.fvar s) (.idTy A y z) := ⟨.var (by simp [Γ₄]) ⟨hlcA, hlcy, hlcz⟩⟩
      have ht : Derives Γ₄ (.fvar t) (.idTy A y z) := ⟨.var (by simp [Γ₄]) ⟨hlcA, hlcy, hlcz⟩⟩
      have hδ : Derives Γ₄ (.fvar δ) (.idTy (.idTy A y z) (.fvar s) (.fvar t)) :=
        ⟨.var (by simp [Γ₄]) ⟨⟨hlcA, hlcy, hlcz⟩, trivial, trivial⟩⟩
      have h2ty := deriv_idForm_ty (hwk4 _ _ (hwk1 _ _ hIdxz))
        (derives_pathComp (hwk4 _ _ (hwk1 _ _ hA)) (hwk4 _ _ (hwk1 _ _ hx))
          (hwk4 _ _ (hwk1 _ _ hy)) (hwk4 _ _ (hwk1 _ _ hz)) (hwk4 _ _ hu₁) hs)
        (derives_pathComp (hwk4 _ _ (hwk1 _ _ hA)) (hwk4 _ _ (hwk1 _ _ hx))
          (hwk4 _ _ (hwk1 _ _ hy)) (hwk4 _ _ (hwk1 _ _ hz)) (hwk4 _ _ hu₁) ht)
      have hhc := derives_horizPathComp (hwk4 _ _ (hwk1 _ _ hA)) (hwk4 _ _ (hwk1 _ _ hx))
        (hwk4 _ _ (hwk1 _ _ hy)) (hwk4 _ _ (hwk1 _ _ hz))
        (hwk4 _ _ hu₁) (hwk4 _ _ hu₁) hs ht (hwk4 _ _ hru₁) hδ
      have hhc' := derives_horizPathComp' (hwk4 _ _ (hwk1 _ _ hA)) (hwk4 _ _ (hwk1 _ _ hx))
        (hwk4 _ _ (hwk1 _ _ hy)) (hwk4 _ _ (hwk1 _ _ hz))
        (hwk4 _ _ hu₁) (hwk4 _ _ hu₁) hs ht (hwk4 _ _ hru₁) hδ
      have hres := deriv_idForm_ty h2ty hhc hhc'
      simpa [unfold_open3, iMot, openBVar_pathComp hlcA,
        openBVar_horizPathComp hlcA hlcx hlcy hlcz,
        openBVar_horizPathComp' hlcA hlcx hlcy hlcz, openBVar_lc hlcA, openBVar_lc hlcx,
          openBVar_lc hlcy, openBVar_lc hlcz] using hres
    have hdi : ∀ s, s ∉ (∅ : Finset ℕ) →
        Derives ((s, .idTy A y z) :: Γ₁) (Term.open0 (.fvar s) iBase)
          (Term.open3 (.fvar s) (.fvar s) (.refl (.idTy A y z) (.fvar s)) iMot) := by
      intro s _
      let Γ₂ : Ctx := (s, .idTy A y z) :: Γ₁
      have hwk2 : ∀ a T, Derives Γ₁ a T → Derives Γ₂ a T :=
        fun _ _ h ↦ h.mono fun _ hm ↦ List.mem_cons_of_mem _ hm
      have hs : Derives Γ₂ (.fvar s) (.idTy A y z) := ⟨.var (by simp [Γ₂]) ⟨hlcA, hlcy, hlcz⟩⟩
      have hrs : Derives Γ₂ (.refl (.idTy A y z) (.fvar s))
          (.idTy (.idTy A y z) (.fvar s) (.fvar s)) :=
        deriv_idIntro_ty (hwk2 _ _ (hwk1 _ _ hIdyz)) hs
      have hus : Derives Γ₂ (pathComp A x y z (.fvar u) (.fvar s)) (.idTy A x z) :=
        derives_pathComp (hwk2 _ _ (hwk1 _ _ hA)) (hwk2 _ _ (hwk1 _ _ hx))
          (hwk2 _ _ (hwk1 _ _ hy)) (hwk2 _ _ (hwk1 _ _ hz)) (hwk2 _ _ hu₁) hs
      have h2ty : Derives Γ₂
          (.idTy (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))
            (pathComp A x y z (.fvar u) (.fvar s))) (.univ i) :=
        deriv_idForm_ty (hwk2 _ _ (hwk1 _ _ hIdxz)) hus hus
      have hreflus : Derives Γ₂ (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s)))
          (.idTy (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))
            (pathComp A x y z (.fvar u) (.fvar s))) :=
        deriv_idIntro_ty (hwk2 _ _ (hwk1 _ _ hIdxz)) hus
      have hrr : Derives Γ₂
          (.refl (.idTy (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))
              (pathComp A x y z (.fvar u) (.fvar s)))
            (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))))
          (.idTy (.idTy (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))
              (pathComp A x y z (.fvar u) (.fvar s)))
            (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s)))
            (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s)))) :=
        deriv_idIntro_ty h2ty hreflus
      have hTarget : Derives Γ₂
          (.idTy (.idTy (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))
              (pathComp A x y z (.fvar u) (.fvar s)))
            (horizPathComp A x y z (.fvar u) (.fvar u) (.fvar s) (.fvar s)
              (.refl (.idTy A x y) (.fvar u)) (.refl (.idTy A y z) (.fvar s)))
            (horizPathComp' A x y z (.fvar u) (.fvar u) (.fvar s) (.fvar s)
              (.refl (.idTy A x y) (.fvar u)) (.refl (.idTy A y z) (.fvar s)))) (.univ i) :=
        deriv_idForm_ty h2ty
          (derives_horizPathComp (hwk2 _ _ (hwk1 _ _ hA)) (hwk2 _ _ (hwk1 _ _ hx))
            (hwk2 _ _ (hwk1 _ _ hy)) (hwk2 _ _ (hwk1 _ _ hz))
            (hwk2 _ _ hu₁) (hwk2 _ _ hu₁) hs hs (hwk2 _ _ hru₁) hrs)
          (derives_horizPathComp' (hwk2 _ _ (hwk1 _ _ hA)) (hwk2 _ _ (hwk1 _ _ hx))
            (hwk2 _ _ (hwk1 _ _ hy)) (hwk2 _ _ (hwk1 _ _ hz))
            (hwk2 _ _ hu₁) (hwk2 _ _ hu₁) hs hs (hwk2 _ _ hru₁) hrs)
      have hlcIdxz : Term.LocallyClosed (.idTy A x z) := ⟨hlcA, hlcx, hlcz⟩
      have hlcus : Term.LocallyClosed (pathComp A x y z (.fvar u) (.fvar s)) := hus.lc.1
      have hwR := whiskerR_refl (q := .fvar s) hlcA hlcx hlcy hlcz
        (by trivial : Term.LocallyClosed (.fvar u)) (by trivial)
      have hwL := whiskerL_refl (p := .fvar u) hlcA hlcx hlcy hlcz
        (by trivial) (by trivial : Term.LocallyClosed (.fvar s))
      have hleftConv : Conv
          (horizPathComp A x y z (.fvar u) (.fvar u) (.fvar s) (.fvar s)
            (.refl (.idTy A x y) (.fvar u)) (.refl (.idTy A y z) (.fvar s)))
          (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))) := by
        unfold horizPathComp
        have hc1 : Conv
            (pathComp (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))
              (pathComp A x y z (.fvar u) (.fvar s)) (pathComp A x y z (.fvar u) (.fvar s))
              (whiskerR A x y z (.fvar u) (.fvar u) (.refl (.idTy A x y) (.fvar u)) (.fvar s))
              (whiskerL A x y z (.fvar u) (.fvar s) (.fvar s) (.refl (.idTy A y z) (.fvar s))))
            (pathComp (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))
              (pathComp A x y z (.fvar u) (.fvar s)) (pathComp A x y z (.fvar u) (.fvar s))
              (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s)))
              (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s)))) :=
          .congApp (.congApp (.congIdInd (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) hwR)
            (.refl _)) hwL
        exact .trans hc1 (pathComp_refl_left hlcIdxz hlcus hlcus ⟨hlcIdxz, hlcus⟩)
      have hrightConv : Conv
          (horizPathComp' A x y z (.fvar u) (.fvar u) (.fvar s) (.fvar s)
            (.refl (.idTy A x y) (.fvar u)) (.refl (.idTy A y z) (.fvar s)))
          (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))) := by
        unfold horizPathComp'
        have hc1 : Conv
            (pathComp (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))
              (pathComp A x y z (.fvar u) (.fvar s)) (pathComp A x y z (.fvar u) (.fvar s))
              (whiskerL A x y z (.fvar u) (.fvar s) (.fvar s) (.refl (.idTy A y z) (.fvar s)))
              (whiskerR A x y z (.fvar u) (.fvar u) (.refl (.idTy A x y) (.fvar u)) (.fvar s)))
            (pathComp (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s))
              (pathComp A x y z (.fvar u) (.fvar s)) (pathComp A x y z (.fvar u) (.fvar s))
              (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s)))
              (.refl (.idTy A x z) (pathComp A x y z (.fvar u) (.fvar s)))) :=
          .congApp (.congApp (.congIdInd (.refl _) (.refl _) (.refl _) (.refl _) (.refl _) hwL)
            (.refl _)) hwR
        exact .trans hc1 (pathComp_refl_left hlcIdxz hlcus hlcus ⟨hlcIdxz, hlcus⟩)
      have hcast :=
        deriv_conv hrr (.congIdTy (.refl _) (.symm hleftConv) (.symm hrightConv)) hTarget
      simpa [unfold_open3, iBase, iMot, openBVar_pathComp hlcA,
        openBVar_horizPathComp hlcA hlcx hlcy hlcz,
        openBVar_horizPathComp' hlcA hlcx hlcy hlcz, openBVar_lc hlcA, openBVar_lc hlcx,
          openBVar_lc hlcy, openBVar_lc hlcz] using hcast
    have hinner := Deriv.idElim ∅ dIdyz₁
      (fun s hs t ht δ hδ ↦ Classical.choice (hCi s hs t ht δ hδ))
      (fun s hs ↦ Classical.choice (hdi s hs)) dq₁ dq'₁ dβ₁
    have hopenBase : Term.open0 (.fvar u) outerBase = .idInd (.idTy A y z) iMot iBase q q' β := by
      simp [outerBase, innerMotive, innerBase, iMot, iBase,
        openBVar_pathComp hlcA, openBVar_horizPathComp hlcA hlcx hlcy hlcz,
        openBVar_horizPathComp' hlcA hlcx hlcy hlcz,
        openBVar_lc hlcA, openBVar_lc hlcx, openBVar_lc hlcy, openBVar_lc hlcz,
        openBVar_lc hlcq, openBVar_lc hlcq', openBVar_lc hlcβ]
    rw [hopenBase]
    simpa [unfold_open3, iMot, outerMotive, openBVar_pathComp hlcA,
      openBVar_horizPathComp hlcA hlcx hlcy hlcz,
      openBVar_horizPathComp' hlcA hlcx hlcy hlcz, openBVar_lc hlcA, openBVar_lc hlcx,
        openBVar_lc hlcy, openBVar_lc hlcz, openBVar_lc hlcq, openBVar_lc hlcq',
          openBVar_lc hlcβ] using ofDeriv hinner
  have helim := Deriv.idElim ∅ dIdxy
    (fun u hu v hv γ hγ ↦ Classical.choice (hC u hu v hv γ hγ))
    (fun u hu ↦ Classical.choice (hd u hu)) dp dp' dα
  simpa [unfold_open3, horizPathCompEqTerm, outerMotive, outerBase, innerMotive, innerBase,
    openBVar_pathComp hlcA, openBVar_horizPathComp hlcA hlcx hlcy hlcz,
      openBVar_horizPathComp' hlcA hlcx hlcy hlcz, openBVar_lc hlcA, openBVar_lc hlcx,
        openBVar_lc hlcy, openBVar_lc hlcz, openBVar_lc hlcp, openBVar_lc hlcp', openBVar_lc hlcq,
          openBVar_lc hlcq', openBVar_lc hlcα, openBVar_lc hlcβ] using ofDeriv helim

end Papers.arxiv_2002_09282
