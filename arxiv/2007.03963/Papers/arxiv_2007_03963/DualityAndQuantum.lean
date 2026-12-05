module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjie Lv, Xian Lian, Ruihu Li, Hanxu Hou,
   "Additive Conjucyclic Codes over $\F_{q^2}$: Trace Correspondence and Applications to Quantum
   Codes", arXiv:2007.03963v3, https://arxiv.org/abs/2007.03963. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2007_03963.TraceIsomorphism

/-!
# Duality Preservation, Quantum Stabilizer Codes, and Subfield Cyclic Subcodes

Formalizes Section 4 duality and quantum stabilizer results (Proposition 4.3, Theorem 4.5,
Lemma 4.12, and Theorem 4.13) of `arXiv:2007.03963v3` (`Template-AIMS_Mathematics.tex`),
together with supplementary `v1`-origin characterizations of the largest $q$-ary cyclic subcode
$\mathcal{H}(\mathscr{C})$.

## Main declarations

* `symplecticForm_traceInterleaveEquiv` and `symplecticInnerFlat_traceFlatEquiv`: Proposition 4.3,
  showing that under Equation (2.3), Equation (3.4), and Equation (4.1), the symplectic inner
  product on $\Phi(\vec{u}), \Phi(\vec{v})$ (and $\Psi_\beta(\vec{u}), \Psi_\beta(\vec{v})$)
  equals $-\langle \vec{u}, \vec{v}\rangle_{a,\beta}$ (which agrees with
  $+\langle \vec{u}, \vec{v}\rangle_{a,\beta}$ in characteristic $2$ and induces the exact same
  orthogonality relation in all characteristics).
* `alternatingDual_eq_comap_symplecticDual`, `map_alternatingDual_eq_symplecticDual`, and
  `alternatingDual_le_iff_symplecticDual_le`: Theorem 4.5,
  $\mathscr{C}^{\perp_{a,\beta}} = \Psi_\beta^{-1}(\mathscr{D}^{\perp_s})$ and
  $\mathscr{C}^{\perp_{a,\beta}} \subseteq \mathscr{C} \iff
    \mathscr{D}^{\perp_s} \subseteq \mathscr{D}$.
* `stabilizerCode_of_symplecticDual_le` and `stabilizerCode_of_alternatingDual_le`: Lemma 4.12 and
  Theorem 4.13, constructing pure $[[n, k - n, \ge w_h(\mathscr{C})]]_q$ quantum stabilizer codes
  from alternating dual-containing additive conjucyclic codes.
* `embeddedSubfieldCyclicSubcode_le_and_coset_subset`, `mem_embeddedSubfieldCyclicSubcode_iff`, and
  `embeddedSubfieldCyclicSubcode_eq`: supplementary characterizations (present in an earlier
  preprint draft, omitted in `v3`) of $\Psi_\beta(\mathcal{H}(\mathscr{C}))$ as the subcode
  of $\mathscr{D} = \Psi_\beta(\mathscr{C})$ consisting of codewords $d \in \mathscr{D}$ with
  $d_i = d_{n+i}$ for $0 \le i < n$.

## Source correspondence

* Equation (2.3) (`Template-AIMS_Mathematics.tex`, lines 155–157)
* Proposition 4.3 & Theorem 4.5 (`Template-AIMS_Mathematics.tex`, lines 554–603)
* Lemma 4.12 & Theorem 4.13 (`Template-AIMS_Mathematics.tex`, lines 706–716)
-/

public section

namespace Papers.arxiv_2007_03963

open TauCeti

/-! ### Proposition 4.3 and Theorem 4.5: Orthogonality and duality -/

section SymplecticDuality

/-- The standard symplectic inner product on $\mathbb{F}_q^{2n}$ in flat coordinates, defined by
$\langle x, y \rangle_s = \sum_{i=0}^{n-1} (x_i y_{n+i} - x_{n+i} y_i)$
(Equation (2.3), lines 155–157). -/
def symplecticInnerFlat (Fq : Type*) [CommRing Fq] (n : ℕ) (x y : Fin (2 * n) → Fq) : Fq :=
  ∑ i : Fin n, (x ⟨i, by omega⟩ * y ⟨n + i, by omega⟩ - x ⟨n + i, by omega⟩ * y ⟨i, by omega⟩)

/-- Evaluation of `symplecticInnerFlat`. -/
@[simp]
theorem symplecticInnerFlat_apply (Fq : Type*) [CommRing Fq] (n : ℕ) (x y : Fin (2 * n) → Fq) :
    symplecticInnerFlat Fq n x y =
      ∑ i : Fin n,
        (x ⟨i, by omega⟩ * y ⟨n + i, by omega⟩ - x ⟨n + i, by omega⟩ * y ⟨i, by omega⟩) := by
  simp [symplecticInnerFlat]

/-- `splitHalfEquiv` identifies `TauCeti.symplecticForm` on $\mathbb{F}_q^n \times \mathbb{F}_q^n$
with `symplecticInnerFlat` on $\mathbb{F}_q^{2n}$. -/
theorem symplecticInnerFlat_splitHalfEquiv (Fq : Type*) [Field Fq] (n : ℕ)
    (p q : (Fin n → Fq) × (Fin n → Fq)) :
    symplecticInnerFlat Fq n (splitHalfEquiv Fq n p) (splitHalfEquiv Fq n q) =
      TauCeti.symplecticForm p q := by
  simp [symplecticInnerFlat_apply, TauCeti.symplecticForm_apply, dotProduct, Finset.sum_sub_distrib]

/-- Proposition 4.3 (interleaved phase space): Under Equation (2.3), Equation (3.4), and
Equation (4.1), `TauCeti.symplecticForm` on $\Phi(u), \Phi(v)$ equals
$-\langle u, v \rangle_{a,\beta}$
(so orthogonality $\langle \Phi(u), \Phi(v) \rangle_s = 0 \iff \langle u, v \rangle_{a,\beta} = 0$
holds identically in every characteristic). -/
theorem symplecticForm_traceInterleaveEquiv {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (u v : Fin n → Fq2) :
    TauCeti.symplecticForm (traceInterleaveEquiv hq2 hβ n u) (traceInterleaveEquiv hq2 hβ n v) =
      -alternatingInner hq2 β u v := by
  apply (algebraMap Fq Fq2).injective
  simp only [TauCeti.symplecticForm_apply, dotProduct, traceInterleaveEquiv_apply_fst,
    traceInterleaveEquiv_apply_snd, map_sub, map_sum, map_mul, map_neg, algebraMap_trace hq2,
    algebraMap_alternatingInner, conj_conj hq2]
  rw [← Finset.sum_sub_distrib, ← neg_mul, Finset.mul_sum]
  congr 1
  ext i
  ring

/-- Proposition 4.3 (swapped order): reversing the two arguments yields
$\langle \Phi(v), \Phi(u) \rangle_s = \langle u, v \rangle_{a,\beta}$. -/
theorem symplecticForm_traceInterleaveEquiv_swap {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (u v : Fin n → Fq2) :
    TauCeti.symplecticForm (traceInterleaveEquiv hq2 hβ n v) (traceInterleaveEquiv hq2 hβ n u) =
      alternatingInner hq2 β u v := by
  rw [symplecticForm_traceInterleaveEquiv hq2 hβ n v u, alternatingInner_skew hq2 β u v, neg_neg]

/-- Proposition 4.3 (orthogonality equivalence): $\Phi(u)$ and $\Phi(v)$ are symplectically
orthogonal if and only if $\langle u, v \rangle_{a,\beta} = 0$. -/
theorem symplecticForm_traceInterleaveEquiv_eq_zero_iff {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (u v : Fin n → Fq2) :
    TauCeti.symplecticForm (traceInterleaveEquiv hq2 hβ n u) (traceInterleaveEquiv hq2 hβ n v) = 0 ↔
      alternatingInner hq2 β u v = 0 := by
  rw [symplecticForm_traceInterleaveEquiv hq2 hβ n u v, neg_eq_zero]

/-- Proposition 4.3 (flat coordinates): `symplecticInnerFlat` on $\Psi_\beta(u)$ and
$\Psi_\beta(v)$ equals $-\langle u, v \rangle_{a,\beta}$. -/
theorem symplecticInnerFlat_traceFlatEquiv {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) (n : ℕ) (u v : Fin n → Fq2) :
    symplecticInnerFlat Fq n (traceFlatEquiv hq2 hβ n u) (traceFlatEquiv hq2 hβ n v) =
      -alternatingInner hq2 β u v := by
  have heq :
      symplecticInnerFlat Fq n (traceFlatEquiv hq2 hβ n u) (traceFlatEquiv hq2 hβ n v) =
        TauCeti.symplecticForm
          (traceInterleaveEquiv hq2 hβ n u) (traceInterleaveEquiv hq2 hβ n v) := by
    simp [symplecticInnerFlat_apply, traceFlatEquiv_apply_left, traceFlatEquiv_apply_right,
      TauCeti.symplecticForm_apply, dotProduct, Finset.sum_sub_distrib]
  rw [heq, symplecticForm_traceInterleaveEquiv]

/-- Theorem 4.5: For any $\mathbb{F}_q$-linear code $\mathscr{C} \le \mathbb{F}_{q^2}^n$ with
interleaved image $\mathscr{D} = \Phi(\mathscr{C}) \le \mathbb{F}_q^n \times \mathbb{F}_q^n$,
$\mathscr{C}^{\perp_{a,\beta}} = \Phi^{-1}(\mathscr{D}^{\perp_s})$. -/
theorem alternatingDual_eq_comap_symplecticDual {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) :
    alternatingDual hq2 β C =
      (TauCeti.symplecticDual (C.map (traceInterleaveEquiv hq2 hβ n).toLinearMap)).comap
        (traceInterleaveEquiv hq2 hβ n).toLinearMap := by
  ext v
  simp only [mem_alternatingDual, Submodule.mem_comap, LinearEquiv.coe_coe,
    TauCeti.mem_symplecticDual, Submodule.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, symplecticForm_traceInterleaveEquiv_eq_zero_iff]

/-- Theorem 4.5 (image form): $\Phi(\mathscr{C}^{\perp_{a,\beta}}) =
\Phi(\mathscr{C})^{\perp_s}$. -/
theorem map_alternatingDual_eq_symplecticDual {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) :
    (alternatingDual hq2 β C).map (traceInterleaveEquiv hq2 hβ n).toLinearMap =
      TauCeti.symplecticDual (C.map (traceInterleaveEquiv hq2 hβ n).toLinearMap) := by
  rw [alternatingDual_eq_comap_symplecticDual hq2 hβ C,
    Submodule.map_comap_eq_of_surjective (traceInterleaveEquiv hq2 hβ n).surjective]

/-- Theorem 4.5 (dual-containment equivalence): $\mathscr{C}$ is alternating dual-containing
($\mathscr{C}^{\perp_{a,\beta}} \le \mathscr{C}$) if and only if $\Phi(\mathscr{C})$ is symplectic
dual-containing ($\Phi(\mathscr{C})^{\perp_s} \le \Phi(\mathscr{C})$). -/
theorem alternatingDual_le_iff_symplecticDual_le {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) :
    alternatingDual hq2 β C ≤ C ↔
      TauCeti.symplecticDual (C.map (traceInterleaveEquiv hq2 hβ n).toLinearMap) ≤
        C.map (traceInterleaveEquiv hq2 hβ n).toLinearMap := by
  rw [← map_alternatingDual_eq_symplecticDual hq2 hβ C]
  exact (Submodule.map_le_map_iff_of_injective (traceInterleaveEquiv hq2 hβ n).injective
    (p := alternatingDual hq2 β C) (q := C)).symm

end SymplecticDuality

/-! ### Lemma 4.12 and Theorem 4.13: Quantum stabilizer codes -/

section QuantumStabilizer

/-- The quantum stabilizer minimum distance $d_Q(S)$ of a stabilizer submodule
$S \le \mathbb{F}_q^n \times \mathbb{F}_q^n$, defined as the minimum symplectic weight of an
element in $S^{\perp_s} \setminus S$. -/
noncomputable def stabilizerMinDist {Fq : Type*} [Field Fq] [DecidableEq Fq] {n : ℕ}
    (S : Submodule Fq ((Fin n → Fq) × (Fin n → Fq))) : ℕ :=
  sInf {d : ℕ | ∃ v ∈ TauCeti.symplecticDual S, v ∉ S ∧ TauCeti.symplecticWeight v = d}

/-- Definitional unfolding of `stabilizerMinDist`. -/
theorem stabilizerMinDist_def {Fq : Type*} [Field Fq] [DecidableEq Fq] {n : ℕ}
    (S : Submodule Fq ((Fin n → Fq) × (Fin n → Fq))) :
    stabilizerMinDist S =
      sInf {d : ℕ | ∃ v ∈ TauCeti.symplecticDual S, v ∉ S ∧ TauCeti.symplecticWeight v = d} := by
  unfold stabilizerMinDist
  rfl

/-- The minimum symplectic weight $w_s(D)$ of a phase-space linear code
$D \le \mathbb{F}_q^n \times \mathbb{F}_q^n$. -/
noncomputable def symplecticCodeMinWeight {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {n : ℕ} (D : Submodule Fq ((Fin n → Fq) × (Fin n → Fq))) : ℕ :=
  Set.hammingMinDist
    ((fun u : (Fin n → Fq) × (Fin n → Fq) ↦ fun i : Fin n ↦ (u.1 i, u.2 i)) ''
      (D : Set ((Fin n → Fq) × (Fin n → Fq))))

/-- Definitional unfolding of `symplecticCodeMinWeight`. -/
theorem symplecticCodeMinWeight_def {Fq : Type*} [Field Fq] [DecidableEq Fq] {n : ℕ}
    (D : Submodule Fq ((Fin n → Fq) × (Fin n → Fq))) :
    symplecticCodeMinWeight D =
      Set.hammingMinDist
        ((fun u : (Fin n → Fq) × (Fin n → Fq) ↦ fun i : Fin n ↦ (u.1 i, u.2 i)) ''
          (D : Set ((Fin n → Fq) × (Fin n → Fq)))) := by
  unfold symplecticCodeMinWeight
  rfl

private lemma symplecticCodeMinWeight_le_symplecticWeight_of_mem {Fq : Type*} [Field Fq]
    [DecidableEq Fq] {n : ℕ} {D : Submodule Fq ((Fin n → Fq) × (Fin n → Fq))}
    {v : (Fin n → Fq) × (Fin n → Fq)} (hv : v ∈ D) (hv0 : v ≠ 0) :
    symplecticCodeMinWeight D ≤ TauCeti.symplecticWeight v := by
  rw [symplecticCodeMinWeight_def, TauCeti.symplecticWeight_def]
  let φ : ((Fin n → Fq) × (Fin n → Fq)) → (Fin n → Fq × Fq) :=
    fun u i ↦ (u.1 i, u.2 i)
  have h0 : (0 : Fin n → Fq × Fq) ∈ φ '' (D : Set ((Fin n → Fq) × (Fin n → Fq))) :=
    ⟨0, D.zero_mem, rfl⟩
  have hmem : φ v ∈ φ '' (D : Set ((Fin n → Fq) × (Fin n → Fq))) := ⟨v, hv, rfl⟩
  have hne : φ v ≠ 0 := by
    intro h
    apply hv0
    ext i
    · exact congrArg Prod.fst (congrFun h i)
    · exact congrArg Prod.snd (congrFun h i)
  exact Set.hammingMinDist_le_hammingNorm h0 hmem hne

/-- Lemma 4.12 (Ashikhmin–Knill): If $D \le \mathbb{F}_q^n \times \mathbb{F}_q^n$ is a symplectic
dual-containing $[2n, k]_q$ linear code ($D^{\perp_s} \le D$), then $S = D^{\perp_s}$ defines an
$[[n, k - n, \ge w_s(D)]]_q$ quantum stabilizer code ($S \le S^{\perp_s}$, zero ebits, logical
dimension $k - n$) that is pure to $w_s(D)$. -/
theorem stabilizerCode_of_symplecticDual_le {Fq : Type*} [Field Fq] [DecidableEq Fq]
    {n : ℕ} {D : Submodule Fq ((Fin n → Fq) × (Fin n → Fq))}
    (hD : TauCeti.symplecticDual D ≤ D) :
    let S := TauCeti.symplecticDual D
    S ≤ TauCeti.symplecticDual S ∧
      (Module.finrank Fq S - Module.finrank Fq (TauCeti.symplecticHull S)) / 2 = 0 ∧
      (Module.finrank Fq (TauCeti.symplecticDual S) -
        Module.finrank Fq (TauCeti.symplecticHull S)) / 2 = Module.finrank Fq D - n ∧
      (∀ v ∈ S, v ≠ 0 → symplecticCodeMinWeight D ≤ TauCeti.symplecticWeight v) ∧
      (∀ v ∈ TauCeti.symplecticDual S, v ∉ S →
        symplecticCodeMinWeight D ≤ TauCeti.symplecticWeight v) ∧
      (S < TauCeti.symplecticDual S → symplecticCodeMinWeight D ≤ stabilizerMinDist S) := by
  intro S
  have hSS : TauCeti.symplecticDual S = D := TauCeti.symplecticDual_symplecticDual D
  have hS_le : S ≤ TauCeti.symplecticDual S := by
    rw [hSS]
    exact hD
  have hhull : TauCeti.symplecticHull S = S := by
    rw [TauCeti.symplecticHull_def]
    exact inf_of_le_left hS_le
  have hebits : (Module.finrank Fq S - Module.finrank Fq (TauCeti.symplecticHull S)) / 2 = 0 := by
    rw [hhull, Nat.sub_self, Nat.zero_div]
  have hfin_amb : Module.finrank Fq ((Fin n → Fq) × (Fin n → Fq)) = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, two_mul]
  have horth : S =
      (TauCeti.symplecticForm :
        LinearMap.BilinForm Fq ((Fin n → Fq) × (Fin n → Fq))).orthogonal D := by
    ext v
    simp [S, TauCeti.mem_symplecticDual]
  have hfin_S : Module.finrank Fq S = 2 * n - Module.finrank Fq D := by
    rw [horth, LinearMap.BilinForm.finrank_orthogonal TauCeti.nondegenerate_symplecticForm D,
      hfin_amb]
  set k := Module.finrank Fq D
  have hk_le : k ≤ 2 * n := hfin_amb ▸ Submodule.finrank_le D
  have hfin_le : Module.finrank Fq S ≤ k := Submodule.finrank_mono hD
  rw [hfin_S] at hfin_le
  have hk : 2 * n - k ≤ k := hfin_le
  have hdim :
      (Module.finrank Fq (TauCeti.symplecticDual S) -
        Module.finrank Fq (TauCeti.symplecticHull S)) / 2 = k - n := by
    rw [hSS, hhull, hfin_S]
    change (k - (2 * n - k)) / 2 = k - n
    omega
  have hpure : ∀ v ∈ S, v ≠ 0 → symplecticCodeMinWeight D ≤ TauCeti.symplecticWeight v :=
    fun v hv hv0 ↦ symplecticCodeMinWeight_le_symplecticWeight_of_mem (hD hv) hv0
  have herr : ∀ v ∈ TauCeti.symplecticDual S, v ∉ S →
      symplecticCodeMinWeight D ≤ TauCeti.symplecticWeight v := by
    intro v hv hvS
    have hvD : v ∈ D := hSS ▸ hv
    have hv0 : v ≠ 0 := fun h0 ↦ hvS (h0 ▸ S.zero_mem)
    exact symplecticCodeMinWeight_le_symplecticWeight_of_mem hvD hv0
  have hdist : S < TauCeti.symplecticDual S → symplecticCodeMinWeight D ≤ stabilizerMinDist S := by
    intro hlt
    obtain ⟨v, hvDS, hvS⟩ := IsConcreteLE.exists_of_lt hlt
    refine le_csInf ⟨TauCeti.symplecticWeight v, v, hvDS, hvS, rfl⟩ ?_
    rintro d ⟨w, hwDS, hwS, rfl⟩
    exact herr w hwDS hwS
  exact ⟨hS_le, hebits, hdim, hpure, herr, hdist⟩

/-- Theorem 4.13: If $\mathscr{C} \le \mathbb{F}_{q^2}^n$ is an alternating dual-containing
$\mathbb{F}_q$-linear code ($\mathscr{C}^{\perp_{a,\beta}} \le \mathscr{C}$) of
$\mathbb{F}_q$-dimension
$k = \mathrm{finrank}_{\mathbb{F}_q}(\mathscr{C})$, then $S = \Phi(\mathscr{C})^{\perp_s}$
defines a pure $[[n, k - n, \ge w_h(\mathscr{C})]]_q$ quantum stabilizer code. -/
theorem stabilizerCode_of_alternatingDual_le {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Field Fq2] [Fintype Fq2] [DecidableEq Fq2] [Algebra Fq Fq2]
    (hq2 : Module.finrank Fq Fq2 = 2) {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1))
    {n : ℕ} {C : Submodule Fq (Fin n → Fq2)} (hC : alternatingDual hq2 β C ≤ C) :
    let D := C.map (traceInterleaveEquiv hq2 hβ n).toLinearMap
    let S := TauCeti.symplecticDual D
    S ≤ TauCeti.symplecticDual S ∧
      (Module.finrank Fq S - Module.finrank Fq (TauCeti.symplecticHull S)) / 2 = 0 ∧
      (Module.finrank Fq (TauCeti.symplecticDual S) -
        Module.finrank Fq (TauCeti.symplecticHull S)) / 2 = Module.finrank Fq C - n ∧
      (∀ v ∈ S, v ≠ 0 →
        Set.hammingMinDist (C : Set (Fin n → Fq2)) ≤ TauCeti.symplecticWeight v) ∧
      (∀ v ∈ TauCeti.symplecticDual S, v ∉ S →
        Set.hammingMinDist (C : Set (Fin n → Fq2)) ≤ TauCeti.symplecticWeight v) ∧
      (S < TauCeti.symplecticDual S →
        Set.hammingMinDist (C : Set (Fin n → Fq2)) ≤ stabilizerMinDist S) := by
  intro D S
  have hD : TauCeti.symplecticDual D ≤ D :=
    (alternatingDual_le_iff_symplecticDual_le hq2 hβ C).mp hC
  have hfin : Module.finrank Fq D = Module.finrank Fq C :=
    (traceInterleaveEquiv hq2 hβ n).finrank_map_eq C
  have hwt : symplecticCodeMinWeight D = Set.hammingMinDist (C : Set (Fin n → Fq2)) :=
    (hammingMinDist_eq_symplecticMinWeight hq2 hβ C).symm
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := stabilizerCode_of_symplecticDual_le hD
  exact ⟨h1, h2, hfin ▸ h3, fun v hv hv0 ↦ hwt ▸ h4 v hv hv0,
    fun v hv hvS ↦ hwt ▸ h5 v hv hvS, fun hlt ↦ hwt ▸ h6 hlt⟩

end QuantumStabilizer

/-! ### Supplementary (`v1`-origin) section: Subfield cyclic subcode $\mathcal{H}(\mathscr{C})$ -/

section SubfieldSubcode

/-- The image $\Psi(\mathcal{H}(\mathscr{C})) \le \mathbb{F}_q^{2n}$ of the largest $q$-ary
cyclic subcode $\mathcal{H}(\mathscr{C})$ inside $\mathscr{C}$. -/
noncomputable def embeddedSubfieldCyclicSubcode {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) : Submodule Fq (Fin (2 * n) → Fq) :=
  ((largestSubfieldCyclicSubcode C).map (subfieldCodeEmbed Fq Fq2 n)).map
    (traceFlatEquiv hq2 hβ n).toLinearMap

/-- Definitional unfolding of `embeddedSubfieldCyclicSubcode`. -/
theorem embeddedSubfieldCyclicSubcode_def {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) :
    embeddedSubfieldCyclicSubcode hq2 hβ C =
      ((largestSubfieldCyclicSubcode C).map (subfieldCodeEmbed Fq Fq2 n)).map
        (traceFlatEquiv hq2 hβ n).toLinearMap := by
  unfold embeddedSubfieldCyclicSubcode
  rfl

private lemma exists_smul_subfieldCodeEmbed {Fq Fq2 : Type*} [Field Fq] [Field Fq2]
    [Algebra Fq Fq2] {n : ℕ} (u : Fin n → Fq) :
    ∃ b : Fq, b ≠ 0 ∧
      subfieldCodeEmbed Fq Fq2 n u = b • (fun i ↦ algebraMap Fq Fq2 (u i)) := by
  by_cases hu : u = 0
  · subst hu
    refine ⟨1, one_ne_zero, ?_⟩
    simp
    rfl
  · let E : Submodule Fq (Fin n → Fq) := Submodule.span Fq ({u} : Set (Fin n → Fq))
    have hE : u ∈ largestSubfieldCyclicSubcode (E.map (subfieldCodeEmbed Fq Fq2 n)) :=
      le_largestSubfieldCyclicSubcode le_rfl (Submodule.mem_span_singleton_self u)
    have hmem : (fun i ↦ algebraMap Fq Fq2 (u i)) ∈ E.map (subfieldCodeEmbed Fq Fq2 n) :=
      mem_largestSubfieldCyclicSubcode.mp hE
    rcases Submodule.mem_map.mp hmem with ⟨w, hw, hweq⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨a, rfl⟩
    rw [map_smul] at hweq
    have ha : a ≠ 0 := by
      intro ha0
      rw [ha0, zero_smul] at hweq
      apply hu
      ext i
      have hi : algebraMap Fq Fq2 (u i) = 0 := by simpa using (congrFun hweq i).symm
      exact (map_eq_zero_iff (algebraMap Fq Fq2) (algebraMap Fq Fq2).injective).mp hi
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    rw [← hweq, inv_smul_smul₀ ha]

/-- Evaluation of `traceFlatEquiv` on a coordinatewise embedded subfield vector
$i \mapsto \mathrm{algebraMap}(u_i)$ on the first $n$ coordinates. -/
theorem traceFlatEquiv_algebraMap_left {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (u : Fin n → Fq) (i : Fin n) :
    traceFlatEquiv hq2 hβ n (fun j ↦ algebraMap Fq Fq2 (u j)) ⟨i, by omega⟩ =
      u i * Algebra.trace Fq Fq2 β := by
  rw [traceFlatEquiv_apply_left, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Evaluation of `traceFlatEquiv` on a coordinatewise embedded subfield vector
$i \mapsto \mathrm{algebraMap}(u_i)$ on the last $n$ coordinates. -/
theorem traceFlatEquiv_algebraMap_right {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (u : Fin n → Fq) (i : Fin n) :
    traceFlatEquiv hq2 hβ n (fun j ↦ algebraMap Fq Fq2 (u j)) ⟨n + i, by omega⟩ =
      u i * Algebra.trace Fq Fq2 β := by
  rw [traceFlatEquiv_apply_right, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul,
    trace_conj hq2]

/-- Supplementary (`v1`-origin extension, omitted in `v3`): $\Psi_\beta(\mathcal{H}(\mathscr{C}))$
is an $\mathbb{F}_q$-linear subcode of $\mathscr{D} = \Psi_\beta(\mathscr{C})$, and every coset
$d + \Psi_\beta(\mathcal{H}(\mathscr{C}))$ with $d \in \mathscr{D}$ lies in $\mathscr{D}$. -/
theorem embeddedSubfieldCyclicSubcode_le_and_coset_subset {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) :
    embeddedSubfieldCyclicSubcode hq2 hβ C ≤ C.map (traceFlatEquiv hq2 hβ n).toLinearMap ∧
      ∀ d ∈ C.map (traceFlatEquiv hq2 hβ n).toLinearMap,
        ∀ h ∈ embeddedSubfieldCyclicSubcode hq2 hβ C,
          d + h ∈ C.map (traceFlatEquiv hq2 hβ n).toLinearMap := by
  have hsub : (largestSubfieldCyclicSubcode C).map (subfieldCodeEmbed Fq Fq2 n) ≤ C := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨b, _, hb⟩ := exists_smul_subfieldCodeEmbed (Fq := Fq) (Fq2 := Fq2) u
    rw [hb]
    exact C.smul_mem b (mem_largestSubfieldCyclicSubcode.mp hu)
  have hle :
      embeddedSubfieldCyclicSubcode hq2 hβ C ≤ C.map (traceFlatEquiv hq2 hβ n).toLinearMap := by
    rw [embeddedSubfieldCyclicSubcode_def]
    exact Submodule.map_mono hsub
  exact ⟨hle, fun d hd h hh ↦ (C.map (traceFlatEquiv hq2 hβ n).toLinearMap).add_mem hd (hle hh)⟩

/-- Supplementary (`v1`-origin extension, omitted in `v3`): For any codeword
$d = (d_0, \dots, d_{2n-1}) \in \mathscr{D} = \Psi_\beta(\mathscr{C})$,
$d \in \Psi_\beta(\mathcal{H}(\mathscr{C}))$ if and only if $d_i = d_{n+i}$ for all
$0 \le i < n$. -/
theorem mem_embeddedSubfieldCyclicSubcode_iff {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    {C : Submodule Fq (Fin n → Fq2)} {d : Fin (2 * n) → Fq}
    (hd : d ∈ C.map (traceFlatEquiv hq2 hβ n).toLinearMap) :
    d ∈ embeddedSubfieldCyclicSubcode hq2 hβ C ↔
      ∀ i : Fin n, d ⟨i, by omega⟩ = d ⟨n + i, by omega⟩ := by
  rw [embeddedSubfieldCyclicSubcode_def]
  constructor
  · intro hmem i
    rcases Submodule.mem_map.mp hmem with ⟨_, ⟨u, _, rfl⟩, rfl⟩
    obtain ⟨b, _, hb⟩ := exists_smul_subfieldCodeEmbed (Fq := Fq) (Fq2 := Fq2) u
    simp only [LinearEquiv.coe_coe, hb, map_smul, Pi.smul_apply, smul_eq_mul,
      traceFlatEquiv_algebraMap_left hq2 hβ, traceFlatEquiv_algebraMap_right hq2 hβ]
  · intro heq
    rcases Submodule.mem_map.mp hd with ⟨c, hc, rfl⟩
    have hconj : ∀ i : Fin n, conj Fq Fq2 (c i) = c i := by
      intro i
      have hi := heq i
      simp only [LinearEquiv.coe_coe, traceFlatEquiv_apply_left, traceFlatEquiv_apply_right] at hi
      have halg :
          algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (β * c i)) =
            algebraMap Fq Fq2 (Algebra.trace Fq Fq2 (conj Fq Fq2 β * c i)) :=
        congrArg (algebraMap Fq Fq2) hi
      simp only [algebraMap_trace hq2, map_mul, conj_conj hq2] at halg
      have hprod : (β - conj Fq Fq2 β) * (c i - conj Fq Fq2 (c i)) = 0 := by
        calc (β - conj Fq Fq2 β) * (c i - conj Fq Fq2 (c i))
            = (β * c i + conj Fq Fq2 β * conj Fq Fq2 (c i)) -
                (conj Fq Fq2 β * c i + β * conj Fq Fq2 (c i)) := by ring
          _ = 0 := sub_eq_zero.mpr halg
      have hsub0 : c i - conj Fq Fq2 (c i) = 0 :=
        (mul_eq_zero.mp hprod).resolve_left (primitive_sub_conj_ne_zero hq2 hβ)
      exact (sub_eq_zero.mp hsub0).symm
    let u : Fin n → Fq := fun i ↦ Classical.choose (exists_algebraMap_eq_of_conj_eq (hconj i))
    have hu_emb : (fun i ↦ algebraMap Fq Fq2 (u i)) = c := by
      ext i
      exact Classical.choose_spec (exists_algebraMap_eq_of_conj_eq (hconj i))
    have hu_mem : u ∈ largestSubfieldCyclicSubcode C := by
      rw [mem_largestSubfieldCyclicSubcode, hu_emb]
      exact hc
    obtain ⟨b, hb0, hb⟩ := exists_smul_subfieldCodeEmbed (Fq := Fq) (Fq2 := Fq2) u
    have hbu_mem : b⁻¹ • u ∈ largestSubfieldCyclicSubcode C :=
      (largestSubfieldCyclicSubcode C).smul_mem b⁻¹ hu_mem
    have hbu_eq : subfieldCodeEmbed Fq Fq2 n (b⁻¹ • u) = c := by
      rw [map_smul, hb, hu_emb, inv_smul_smul₀ hb0]
    exact ⟨subfieldCodeEmbed Fq Fq2 n (b⁻¹ • u), Submodule.mem_map_of_mem hbu_mem,
      by simp [hbu_eq]⟩

/-- The $\mathbb{F}_q$-submodule of $\mathbb{F}_q^{2n}$ consisting of vectors whose first $n$
coordinates equal their last $n$ coordinates. -/
def repeatHalfSubmodule (Fq : Type*) [Semiring Fq] (n : ℕ) : Submodule Fq (Fin (2 * n) → Fq) where
  carrier := {d : Fin (2 * n) → Fq | ∀ i : Fin n, d ⟨i, by omega⟩ = d ⟨n + i, by omega⟩}
  zero_mem' _ := rfl
  add_mem' {d₁ d₂} h₁ h₂ i := by simp [h₁ i, h₂ i]
  smul_mem' c {d} hd i := by simp [hd i]

/-- Membership in `repeatHalfSubmodule`. -/
@[simp, grind =]
theorem mem_repeatHalfSubmodule {Fq : Type*} [Semiring Fq] {n : ℕ} {d : Fin (2 * n) → Fq} :
    d ∈ repeatHalfSubmodule Fq n ↔ ∀ i : Fin n, d ⟨i, by omega⟩ = d ⟨n + i, by omega⟩ :=
  Iff.rfl

/-- Supplementary (`v1`-origin extension, omitted in `v3`):
$\Psi_\beta(\mathcal{H}(\mathscr{C}))$ is the subcode of $\mathscr{D} = \Psi_\beta(\mathscr{C})$
consisting of all codewords $d \in \mathscr{D}$ with $d_i = d_{n+i}$ for $0 \le i < n$. -/
theorem embeddedSubfieldCyclicSubcode_eq {Fq Fq2 : Type*} [Field Fq] [Fintype Fq]
    [Field Fq2] [Fintype Fq2] [Algebra Fq Fq2] (hq2 : Module.finrank Fq Fq2 = 2)
    {β : Fq2} (hβ : IsPrimitiveRoot β (Fintype.card Fq2 - 1)) {n : ℕ}
    (C : Submodule Fq (Fin n → Fq2)) :
    embeddedSubfieldCyclicSubcode hq2 hβ C =
      C.map (traceFlatEquiv hq2 hβ n).toLinearMap ⊓ repeatHalfSubmodule Fq n := by
  ext d
  simp only [Submodule.mem_inf, mem_repeatHalfSubmodule]
  constructor
  · intro hd
    have hdD : d ∈ C.map (traceFlatEquiv hq2 hβ n).toLinearMap :=
      (embeddedSubfieldCyclicSubcode_le_and_coset_subset hq2 hβ C).1 hd
    exact ⟨hdD, (mem_embeddedSubfieldCyclicSubcode_iff hq2 hβ hdD).mp hd⟩
  · rintro ⟨hdD, heq⟩
    exact (mem_embeddedSubfieldCyclicSubcode_iff hq2 hβ hdD).mpr heq

end SubfieldSubcode

end Papers.arxiv_2007_03963
