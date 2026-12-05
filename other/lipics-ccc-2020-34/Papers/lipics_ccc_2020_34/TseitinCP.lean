module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Dadush, Samarth Tiwari, "On the
   Complexity of Branching Proofs", lipics-ccc-2020-34, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2020.34. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2020_34.Defs
import Papers.lipics_ccc_2020_34.CGLifting
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Quasi-Polynomial Cutting Planes Refutations for Tseitin Formulas

This module formalizes Section 4.1 (Theorem 3) of Dadush and Tiwari (LIPIcs CCC 2020):
constructing Beame et al.'s enumerative branching proof for the Tseitin SAT-LP polytope and
converting it via Theorem 4 (`enumBranching_to_cgCutList`) into a Cutting Planes refutation of
length `2^(Δ + 2) * (n * Δ + 2)^(2 * ⌈log₂ n⌉)`. It also provides unconditional non-vacuity
witnesses on `K₃`.
-/

namespace Papers.lipics_ccc_2020_34

public section

/-! ### Chvátal-Gomory Cuts on Finitely Indexed Coordinate Spaces -/

/-- Support function `h_K(a) = sup_{x ∈ K} ∑ᵢ aᵢ xᵢ` on a finitely indexed space `ι → ℝ`. -/
noncomputable def supportFunOn {ι : Type*} [Fintype ι]
    (K : Set (ι → ℝ)) (a : ι → ℝ) : ℝ :=
  sSup ((fun x : ι → ℝ ↦ ∑ i : ι, a i * x i) '' K)

/-- Chvátal-Gomory halfspace `H_K^{cg}(a)` on `ι → ℝ` induced by `a : ι → ℤ`. -/
noncomputable def cgHalfspaceOn {ι : Type*} [Fintype ι]
    (K : Set (ι → ℝ)) (a : ι → ℤ) : Set (ι → ℝ) :=
  let _ : Decidable (K = ∅) := Classical.propDecidable (K = ∅)
  if K = ∅ then ∅
  else {x | ∑ i : ι, (a i : ℝ) * x i ≤ (⌊supportFunOn K (fun i ↦ (a i : ℝ))⌋ : ℝ)}

/-- Single Chvátal-Gomory cut `CG(K, a) = K ∩ H_K^{cg}(a)` on `ι → ℝ`. -/
noncomputable def cgCutOn {ι : Type*} [Fintype ι]
    (K : Set (ι → ℝ)) (a : ι → ℤ) : Set (ι → ℝ) :=
  K ∩ cgHalfspaceOn K a

/-- Iterated Chvátal-Gomory cut sequence `CG(K, L)` on `ι → ℝ`. -/
@[expose] noncomputable def cgCutListOn {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) :
    List (ι → ℤ) → Set (ι → ℝ)
  | [] => K
  | a :: rest => cgCutListOn (cgCutOn K a) rest

@[simp]
theorem cgCutListOn_nil {ι : Type*} [Fintype ι] (K : Set (ι → ℝ)) :
    cgCutListOn K [] = K := rfl

@[simp]
theorem cgCutListOn_cons {ι : Type*} [Fintype ι] (K : Set (ι → ℝ))
    (a : ι → ℤ) (rest : List (ι → ℤ)) :
    cgCutListOn K (a :: rest) = cgCutListOn (cgCutOn K a) rest := rfl

/-- Coordinate transport from `ι → ℝ` to `Fin n → ℝ` induced by `e : ι ≃ Fin n`. -/
private def toFin {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (x : ι → ℝ) : Fin n → ℝ :=
  fun j ↦ x (e.symm j)

private def ofFin {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (y : Fin n → ℝ) : ι → ℝ :=
  fun i ↦ y (e i)

private def ofFinInt {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (a : Fin n → ℤ) : ι → ℤ :=
  fun i ↦ a (e i)

private theorem toFin_ofFin {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (y : Fin n → ℝ) :
    toFin e (ofFin e y) = y := by
  ext j; simp [toFin, ofFin]

private theorem ofFin_toFin {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) (x : ι → ℝ) :
    ofFin e (toFin e x) = x := by
  ext i; simp [toFin, ofFin]

private theorem toFin_injective {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) :
    Function.Injective (toFin e) :=
  Function.LeftInverse.injective (ofFin_toFin e)

private theorem continuous_toFin {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) :
    Continuous (toFin e) :=
  continuous_pi fun j ↦ continuous_apply (e.symm j)

private theorem dotProduct_toFin {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (a : Fin n → ℝ) (x : ι → ℝ) :
    a ⬝ᵥ toFin e x = ∑ i : ι, a (e i) * x i := by
  change ∑ j : Fin n, a j * x (e.symm j) = ∑ i : ι, a (e i) * x i
  exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp

private theorem supportFun_toFin_image {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (K : Set (ι → ℝ)) (a : Fin n → ℝ) :
    supportFun (toFin e '' K) a = supportFunOn K (fun i ↦ a (e i)) := by
  rw [supportFun_def]
  unfold supportFunOn
  congr 1
  ext r
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, (dotProduct_toFin e a x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨toFin e x, ⟨x, hx, rfl⟩, dotProduct_toFin e a x⟩

private theorem cgCut_toFin_image {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (K : Set (ι → ℝ)) (a : Fin n → ℤ) :
    cgCut (toFin e '' K) a = toFin e '' cgCutOn K (ofFinInt e a) := by
  by_cases hK : K = ∅
  · subst hK
    simp only [Set.image_empty, cgCut_empty]
    unfold cgCutOn
    simp
  · have hKne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK
    have hKne' : (toFin e '' K).Nonempty := hKne.image _
    ext y
    rw [cgCut_def, cgHalfspace_of_nonempty hKne', Set.mem_inter_iff, mem_halfspace_iff]
    constructor
    · rintro ⟨⟨x, hxK, rfl⟩, hle⟩
      refine ⟨x, ?_, rfl⟩
      unfold cgCutOn cgHalfspaceOn
      simp only [hK, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq]
      refine ⟨hxK, ?_⟩
      rw [dotProduct_toFin, supportFun_toFin_image] at hle
      simpa [intVec_apply, ofFinInt] using hle
    · rintro ⟨x, hx, rfl⟩
      unfold cgCutOn cgHalfspaceOn at hx
      simp only [hK, ↓reduceIte, Set.mem_inter_iff, Set.mem_ofPred_eq] at hx
      refine ⟨⟨x, hx.1, rfl⟩, ?_⟩
      rw [dotProduct_toFin, supportFun_toFin_image]
      simpa [intVec_apply, ofFinInt] using hx.2

private theorem cgCutList_toFin_image {ι : Type*} [Fintype ι] {n : ℕ} (e : ι ≃ Fin n)
    (K : Set (ι → ℝ)) (L : List (Fin n → ℤ)) :
    cgCutList (toFin e '' K) L = toFin e '' cgCutListOn K (L.map (ofFinInt e)) := by
  induction L generalizing K with
  | nil => rfl
  | cons a rest ih =>
    simp only [cgCutList_cons, List.map_cons, cgCutListOn_cons, cgCut_toFin_image]
    exact ih (cgCutOn K (ofFinInt e a))

/-- On `Fin n → ℝ`, `cgCutListOn` coincides with `cgCutList`. -/
theorem cgCutListOn_eq_cgCutList {n : ℕ} (K : Set (Fin n → ℝ)) (L : List (Fin n → ℤ)) :
    cgCutListOn K L = cgCutList K L := by
  have h := cgCutList_toFin_image (Equiv.refl (Fin n)) K L
  have hto : toFin (Equiv.refl (Fin n)) = id := by ext x j; rfl
  have hof : ofFinInt (Equiv.refl (Fin n)) = id := by ext a i; rfl
  simpa [hto, hof] using h.symm

/-! ### Compactness and Convexity of the Tseitin Polytope -/

/-- Maximum vertex degree `Δ = max_{v ∈ V} |δ(v)|` of a Tseitin instance. -/
@[expose] def maxDegree {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] : ℕ :=
  Finset.univ.sup fun v : V ↦ (incidentEdges inst v).card

private theorem continuous_finset_sum_eval {E : Type*} (S : Finset E)
    (f : E → (E → ℝ) → ℝ) (hf : ∀ e ∈ S, Continuous (f e)) :
    Continuous (fun x : E → ℝ ↦ ∑ e ∈ S, f e x) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfn : (fun x : E → ℝ ↦ ∑ e ∈ insert a s, f e x) =
        fun x ↦ f a x + ∑ e ∈ s, f e x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun e he ↦ hf e (Finset.mem_insert_of_mem he))

/-- The Tseitin SAT-LP polytope is compact. -/
theorem isCompact_tseitinPolytope {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] :
    IsCompact (tseitinPolytope inst) := by
  let box : Set (inst.graph.edgeSet → ℝ) :=
    Set.univ.pi fun _ : inst.graph.edgeSet ↦ Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : tseitinPolytope inst ⊆ box := by
    intro x hx e _
    exact ((mem_tseitinPolytope_iff inst).mp hx).1 e
  have hclosed : IsClosed (tseitinPolytope inst) := by
    have heq : tseitinPolytope inst =
        (⋂ e : inst.graph.edgeSet, {x : inst.graph.edgeSet → ℝ | 0 ≤ x e} ∩
          {x : inst.graph.edgeSet → ℝ | x e ≤ 1}) ∩
        (⋂ v : V, ⋂ S : Finset inst.graph.edgeSet, ⋂ (_ : S ⊆ incidentEdges inst v),
          ⋂ (_ : S.card % 2 = if inst.parities v then 0 else 1),
            {x : inst.graph.edgeSet → ℝ |
              1 ≤ (∑ e ∈ S, (1 - x e)) + (∑ e ∈ incidentEdges inst v \ S, x e)}) := by
      ext x
      simp only [mem_tseitinPolytope_iff inst, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun e ↦
        (isClosed_le continuous_const (continuous_apply e)).inter
          (isClosed_le (continuous_apply e) continuous_const)
    · refine isClosed_iInter fun v ↦ isClosed_iInter fun S ↦
        isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ ?_
      have hcont₁ : Continuous (fun x : inst.graph.edgeSet → ℝ ↦ ∑ e ∈ S, (1 - x e)) :=
        continuous_finset_sum_eval S _ fun e _ ↦ continuous_const.sub (continuous_apply e)
      have hcont₂ : Continuous (fun x : inst.graph.edgeSet → ℝ ↦
          ∑ e ∈ incidentEdges inst v \ S, x e) :=
        continuous_finset_sum_eval _ _ fun e _ ↦ continuous_apply e
      exact isClosed_le continuous_const (hcont₁.add hcont₂)
  exact hbox.of_isClosed_subset hclosed hsub

/-- The Tseitin SAT-LP polytope is convex. -/
theorem convex_tseitinPolytope {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] :
    Convex ℝ (tseitinPolytope inst) := by
  intro x hx y hy a b ha hb hab
  rw [mem_tseitinPolytope_iff inst] at hx hy ⊢
  refine ⟨fun e ↦ ?_, fun v S hS hpar ↦ ?_⟩
  · have hxe := hx.1 e
    have hye := hy.1 e
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  · have hxv := hx.2 v S hS hpar
    have hyv := hy.2 v S hS hpar
    have hsum₁ : ∑ e ∈ S, (1 - (a • x + b • y) e) =
        a * (∑ e ∈ S, (1 - x e)) + b * (∑ e ∈ S, (1 - y e)) := by
      have hpt : ∀ e ∈ S, 1 - (a • x + b • y) e = a * (1 - x e) + b * (1 - y e) := by
        intro e _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum₂ : ∑ e ∈ incidentEdges inst v \ S, (a • x + b • y) e =
        a * (∑ e ∈ incidentEdges inst v \ S, x e) +
          b * (∑ e ∈ incidentEdges inst v \ S, y e) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
    rw [hsum₁, hsum₂]
    nlinarith

private theorem convex_toFin_image {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    {K : Set (ι → ℝ)} (hK : Convex ℝ K) : Convex ℝ (toFin e '' K) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y, hK hx hy ha hb hab, ?_⟩
  ext j
  simp [toFin]

/-! ### Graph Cut Combinatorics -/

private def cutEdges {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] (U : Finset V) :
    Finset inst.graph.edgeSet :=
  Finset.univ.filter fun e ↦ (∃ v ∈ U, v ∈ (e : Sym2 V)) ∧ (∃ w ∉ U, w ∈ (e : Sym2 V))

private def cutEdgesBetween {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] (U₁ U₂ : Finset V) :
    Finset inst.graph.edgeSet :=
  Finset.univ.filter fun e ↦ (∃ v ∈ U₁, v ∈ (e : Sym2 V)) ∧ (∃ w ∈ U₂, w ∈ (e : Sym2 V))

private def parityCount {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) (U : Finset V) : ℕ :=
  (U.filter fun v ↦ inst.parities v = true).card

private theorem cutEdges_univ {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] :
    cutEdges inst Finset.univ = ∅ := by
  ext e
  simp [cutEdges]

private theorem cutEdges_empty {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] :
    cutEdges inst ∅ = ∅ := by
  ext e
  simp [cutEdges]

private theorem mem_incidentEdges_iff {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] (v : V) (e : inst.graph.edgeSet) :
    e ∈ incidentEdges inst v ↔ v ∈ (e : Sym2 V) := by
  change e ∈ Finset.univ.filter (fun e' : inst.graph.edgeSet ↦ v ∈ (e' : Sym2 V)) ↔ _
  simp

private theorem cutEdges_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] (v : V) :
    cutEdges inst {v} = incidentEdges inst v := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hne : x ≠ y := inst.graph.ne_of_adj he
    rw [mem_incidentEdges_iff]
    simp only [cutEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Sym2.mem_iff]
    constructor
    · rintro ⟨⟨u, rfl, hu⟩, _⟩; exact hu
    · intro hv
      refine ⟨⟨v, rfl, hv⟩, ?_⟩
      rcases hv with rfl | rfl
      · exact ⟨y, hne.symm, Or.inr rfl⟩
      · exact ⟨x, hne, Or.inl rfl⟩

private theorem cutEdgesBetween_comm {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] (U₁ U₂ : Finset V) :
    cutEdgesBetween inst U₁ U₂ = cutEdgesBetween inst U₂ U₁ := by
  ext e
  simp only [cutEdgesBetween, Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_comm

private theorem cutEdgesBetween_disjoint_right {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] {A B C : Finset V}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Disjoint (cutEdgesBetween inst A B) (cutEdgesBetween inst A C) := by
  rw [Finset.disjoint_left]
  rintro ⟨e, he⟩ h1 h2
  induction e using Sym2.ind with
  | _ x y =>
    simp only [cutEdgesBetween, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at h1 h2
    rcases h1 with ⟨⟨u₁, hu₁A, hu₁⟩, ⟨v₁, hv₁B, hv₁⟩⟩
    rcases h2 with ⟨⟨u₂, _hu₂A, hu₂⟩, ⟨v₂, hv₂C, hv₂⟩⟩
    rcases hu₁ with rfl | rfl <;> rcases hv₁ with rfl | rfl
    · exact Finset.disjoint_left.mp hAB hu₁A hv₁B
    · rcases hv₂ with rfl | rfl
      · exact Finset.disjoint_left.mp hAC hu₁A hv₂C
      · exact Finset.disjoint_left.mp hBC hv₁B hv₂C
    · rcases hv₂ with rfl | rfl
      · exact Finset.disjoint_left.mp hBC hv₁B hv₂C
      · exact Finset.disjoint_left.mp hAC hu₁A hv₂C
    · exact Finset.disjoint_left.mp hAB hu₁A hv₁B

private theorem cutEdges_left_union {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] {U₁ U₂ : Finset V}
    (hdisj : Disjoint U₁ U₂) :
    cutEdges inst U₁ =
      cutEdgesBetween inst U₁ U₂ ∪ cutEdgesBetween inst U₁ (Finset.univ \ (U₁ ∪ U₂)) := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [cutEdges, cutEdgesBetween, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff, Sym2.mem_iff]
    constructor
    · rintro ⟨⟨v, hv₁, hv⟩, ⟨w, hw₁, hw⟩⟩
      by_cases hw₂ : w ∈ U₂
      · exact Or.inl ⟨⟨v, hv₁, hv⟩, ⟨w, hw₂, hw⟩⟩
      · exact Or.inr ⟨⟨v, hv₁, hv⟩, ⟨w, by simp [hw₁, hw₂], hw⟩⟩
    · rintro (⟨⟨v, hv₁, hv⟩, ⟨w, hw₂, hw⟩⟩ | ⟨⟨v, hv₁, hv⟩, ⟨w, hw, hw'⟩⟩)
      · exact ⟨⟨v, hv₁, hv⟩, ⟨w, fun hw₁ ↦ Finset.disjoint_left.mp hdisj hw₁ hw₂, hw⟩⟩
      · exact ⟨⟨v, hv₁, hv⟩, ⟨w, fun hw₁ ↦ hw (Or.inl hw₁), hw'⟩⟩

private theorem cutEdges_union_eq {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] {U₁ U₂ : Finset V} :
    cutEdges inst (U₁ ∪ U₂) =
      cutEdgesBetween inst U₁ (Finset.univ \ (U₁ ∪ U₂)) ∪
        cutEdgesBetween inst U₂ (Finset.univ \ (U₁ ∪ U₂)) := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    simp only [cutEdges, cutEdgesBetween, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_sdiff, Sym2.mem_iff]
    constructor
    · rintro ⟨⟨v, hv, hve⟩, ⟨w, hw, hwe⟩⟩
      rcases hv with hv₁ | hv₂
      · exact Or.inl ⟨⟨v, hv₁, hve⟩, ⟨w, hw, hwe⟩⟩
      · exact Or.inr ⟨⟨v, hv₂, hve⟩, ⟨w, hw, hwe⟩⟩
    · rintro (⟨⟨v, hv₁, hve⟩, ⟨w, hw, hwe⟩⟩ | ⟨⟨v, hv₂, hve⟩, ⟨w, hw, hwe⟩⟩)
      · exact ⟨⟨v, Or.inl hv₁, hve⟩, ⟨w, hw, hwe⟩⟩
      · exact ⟨⟨v, Or.inr hv₂, hve⟩, ⟨w, hw, hwe⟩⟩

private theorem cutEdgesBetween_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] (A B : Finset V) :
    (cutEdgesBetween inst A B).card ≤ A.card * maxDegree inst := by
  have hsub : cutEdgesBetween inst A B ⊆ A.biUnion (incidentEdges inst) := by
    intro e he
    simp only [cutEdgesBetween, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he.1 with ⟨v, hvA, hve⟩
    exact Finset.mem_biUnion.mpr ⟨v, hvA, (mem_incidentEdges_iff inst v e).mpr hve⟩
  calc
    (cutEdgesBetween inst A B).card ≤ (A.biUnion (incidentEdges inst)).card :=
      Finset.card_le_card hsub
    _ ≤ ∑ v ∈ A, (incidentEdges inst v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ A, maxDegree inst :=
      Finset.sum_le_sum fun v _ ↦
        Finset.le_sup (f := fun u : V ↦ (incidentEdges inst u).card) (Finset.mem_univ v)
    _ = A.card * maxDegree inst := by simp

private theorem parityCount_union {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) {U₁ U₂ : Finset V} (hdisj : Disjoint U₁ U₂) :
    parityCount inst (U₁ ∪ U₂) = parityCount inst U₁ + parityCount inst U₂ := by
  unfold parityCount
  rw [Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter hdisj

/-! ### Beame et al. Enumerative Branching Tree Construction -/

private def indVec {E : Type*} {m : ℕ} [DecidableEq E]
    (eEquiv : E ≃ Fin m) (S : Finset E) : Fin m → ℤ :=
  fun j ↦ if eEquiv.symm j ∈ S then 1 else 0

private theorem dotProduct_indVec {E : Type*} [DecidableEq E] {m : ℕ}
    (eEquiv : E ≃ Fin m) (S : Finset E) (y : Fin m → ℝ) :
    intVec (indVec eEquiv S) ⬝ᵥ y = ∑ e ∈ S, y (eEquiv e) := by
  let _ : Fintype E := Fintype.ofEquiv (Fin m) eEquiv.symm
  have hsum : intVec (indVec eEquiv S) ⬝ᵥ y =
      ∑ e : E, (if e ∈ S then (1 : ℝ) else 0) * y (eEquiv e) := by
    change ∑ j : Fin m, ((if eEquiv.symm j ∈ S then (1 : ℤ) else 0 : ℤ) : ℝ) * y j = _
    refine Fintype.sum_equiv eEquiv.symm _ _ fun j ↦ ?_
    simp only [Equiv.apply_symm_apply]
    split_ifs <;> simp
  rw [hsum]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

private theorem sum_bounds_of_unitBox {E : Type*} {m : ℕ} (eEquiv : E ≃ Fin m)
    {y : Fin m → ℝ} (hy : ∀ j : Fin m, 0 ≤ y j ∧ y j ≤ 1) (S : Finset E) :
    0 ≤ ∑ e ∈ S, y (eEquiv e) ∧ ∑ e ∈ S, y (eEquiv e) ≤ (S.card : ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun e _ ↦ (hy (eEquiv e)).1
  · calc
      ∑ e ∈ S, y (eEquiv e) ≤ ∑ _e ∈ S, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (hy (eEquiv e)).2
      _ = (S.card : ℝ) := by simp

private theorem int_ceil_zero_rat : ⌈(0 : ℚ)⌉ = 0 := by simp

private theorem int_floor_natCast_rat (k : ℕ) : ⌊(k : ℚ)⌋ = (k : ℤ) := by
  exact_mod_cast Int.floor_intCast (k : ℤ)

/-- Branching helper over integer values `b ∈ [0, |S|]` of `∑_{e ∈ S} x_e`, skipping empty cuts. -/
private def branchOnCut {E : Type*} [DecidableEq E] {m : ℕ} (eEquiv : E ≃ Fin m)
    (S : Finset E) (child : ℤ → EnumerativeBranchingTree m) : EnumerativeBranchingTree m :=
  if S = ∅ then child 0
  else .node (indVec eEquiv S) 0 (S.card : ℚ) fun b _ ↦ child b

private theorem enumNodeCount_leaf {m : ℕ} :
    (EnumerativeBranchingTree.leaf : EnumerativeBranchingTree m).nodeCount = 1 := rfl

private theorem enumNodeCount_node {m : ℕ} (a : Fin m → ℤ) (l u : ℚ)
    (children : ∀ b ∈ Finset.Icc ⌈l⌉ ⌊u⌋, EnumerativeBranchingTree m) :
    (EnumerativeBranchingTree.node a l u children).nodeCount =
      1 + ∑ b : Finset.Icc ⌈l⌉ ⌊u⌋, (children b.1 b.2).nodeCount := rfl

private theorem branchOnCut_nodeCount_le {E : Type*} [DecidableEq E] {m : ℕ}
    (eEquiv : E ≃ Fin m) (S : Finset E) (child : ℤ → EnumerativeBranchingTree m) {C : ℕ}
    (hC : ∀ b ∈ Finset.Icc (0 : ℤ) (S.card : ℤ), (child b).nodeCount ≤ C) :
    (branchOnCut eEquiv S child).nodeCount ≤ 1 + (S.card + 1) * C := by
  unfold branchOnCut
  split_ifs with hS
  · have h0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (S.card : ℤ) := by simp
    have hle := hC 0 h0
    calc
      (child 0).nodeCount ≤ C := hle
      _ ≤ 1 + (S.card + 1) * C := by nlinarith
  · rw [enumNodeCount_node]
    have hcard : (Finset.Icc ⌈(0 : ℚ)⌉ ⌊(S.card : ℚ)⌋).card = S.card + 1 := by
      rw [int_ceil_zero_rat, int_floor_natCast_rat, Int.card_Icc]
      omega
    have hsum : ∑ b : Finset.Icc ⌈(0 : ℚ)⌉ ⌊(S.card : ℚ)⌋, (child b.1).nodeCount ≤
        (Finset.Icc ⌈(0 : ℚ)⌉ ⌊(S.card : ℚ)⌋).card * C := by
      calc
        ∑ b : Finset.Icc ⌈(0 : ℚ)⌉ ⌊(S.card : ℚ)⌋, (child b.1).nodeCount
            ≤ ∑ _b : Finset.Icc ⌈(0 : ℚ)⌉ ⌊(S.card : ℚ)⌋, C := by
              refine Finset.sum_le_sum fun b _ ↦ hC b.1 ?_
              simpa [int_ceil_zero_rat, int_floor_natCast_rat] using b.2
        _ = (Finset.Icc ⌈(0 : ℚ)⌉ ⌊(S.card : ℚ)⌋).card * C := by simp
    rw [hcard] at hsum
    omega

private theorem isEnumerativeBranchingProof_branchOnCut {E : Type*} [DecidableEq E]
    {m : ℕ} (eEquiv : E ≃ Fin m) (S : Finset E)
    (child : ℤ → EnumerativeBranchingTree m) {K_cur : Set (Fin m → ℝ)}
    (hbox : ∀ y ∈ K_cur, ∀ j : Fin m, 0 ≤ y j ∧ y j ≤ 1)
    (hchild : ∀ b ∈ Finset.Icc (0 : ℤ) (S.card : ℤ),
      IsEnumerativeBranchingProof (child b)
        {y ∈ K_cur | ∑ e ∈ S, y (eEquiv e) = (b : ℝ)}) :
    IsEnumerativeBranchingProof (branchOnCut eEquiv S child) K_cur := by
  unfold branchOnCut
  split_ifs with hS
  · subst hS
    have hset : {y ∈ K_cur | ∑ e ∈ (∅ : Finset E), y (eEquiv e) = ((0 : ℤ) : ℝ)} = K_cur := by
      ext y; simp
    rw [← hset]
    exact hchild 0 (by simp)
  · rw [isEnumerativeBranchingProof_node]
    refine ⟨fun y hy ↦ ?_, fun b hb ↦ ?_⟩
    · rw [dotProduct_indVec]
      simpa using sum_bounds_of_unitBox eEquiv (hbox y hy) S
    · have hb' : b ∈ Finset.Icc (0 : ℤ) (S.card : ℤ) := by
        rwa [int_ceil_zero_rat, int_floor_natCast_rat] at hb
      have hset : K_cur ∩ hyperplane (intVec (indVec eEquiv S)) (b : ℝ) =
          {y ∈ K_cur | ∑ e ∈ S, y (eEquiv e) = (b : ℝ)} := by
        ext y
        simp only [Set.mem_inter_iff, mem_hyperplane_iff, dotProduct_indVec, Set.mem_ofPred_eq]
      rw [hset]
      exact hchild b hb'

/-- Complete binary enumerative branching tree over a list of edges `es`. -/
private def buildEdgeBranchTree {E : Type*} [DecidableEq E] {m : ℕ}
    (eEquiv : E ≃ Fin m) : List E → EnumerativeBranchingTree m
  | [] => .leaf
  | e :: rest =>
    .node (indVec eEquiv {e}) 0 1 fun _ _ ↦ buildEdgeBranchTree eEquiv rest

private theorem buildEdgeBranchTree_nodeCount_le {E : Type*} [DecidableEq E] {m : ℕ}
    (eEquiv : E ≃ Fin m) (es : List E) :
    (buildEdgeBranchTree eEquiv es).nodeCount ≤ 2 ^ (es.length + 1) - 1 := by
  induction es with
  | nil => simp [buildEdgeBranchTree, enumNodeCount_leaf]
  | cons e rest ih =>
    simp only [buildEdgeBranchTree, enumNodeCount_node, List.length_cons]
    have hcard : (Finset.Icc ⌈(0 : ℚ)⌉ ⌊(1 : ℚ)⌋).card = 2 := by
      rw [int_ceil_zero_rat]
      have h1 : ⌊(1 : ℚ)⌋ = 1 := by exact_mod_cast Int.floor_intCast (1 : ℤ)
      rw [h1, Int.card_Icc]
      omega
    have hsum : ∑ _b : Finset.Icc ⌈(0 : ℚ)⌉ ⌊(1 : ℚ)⌋,
        (buildEdgeBranchTree eEquiv rest).nodeCount =
        2 * (buildEdgeBranchTree eEquiv rest).nodeCount := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard, smul_eq_mul]
    rw [hsum]
    have _hpow : 2 ^ (rest.length + 1 + 1) = 2 * 2 ^ (rest.length + 1) := by ring
    have hpos : 1 ≤ 2 ^ (rest.length + 1) := Nat.one_le_pow _ _ (by decide)
    omega

private theorem isEnumerativeBranchingProof_buildEdgeBranchTree {V : Type*} [Fintype V]
    [DecidableEq V] (inst : TseitinInstance V) [DecidableRel inst.graph.Adj]
    {m : ℕ} (eEquiv : inst.graph.edgeSet ≃ Fin m) (v : V) (B : ℤ)
    (hBpar : B % 2 ≠ (if inst.parities v then 1 else 0)) :
    ∀ (es : List inst.graph.edgeSet) {K_cur : Set (Fin m → ℝ)},
      K_cur ⊆ toFin eEquiv '' tseitinPolytope inst →
      (∀ y ∈ K_cur, ∑ e ∈ incidentEdges inst v, y (eEquiv e) = (B : ℝ)) →
      (∀ y ∈ K_cur, ∀ e ∈ incidentEdges inst v, e ∉ es → y (eEquiv e) = 0 ∨ y (eEquiv e) = 1) →
      IsEnumerativeBranchingProof (buildEdgeBranchTree eEquiv es) K_cur := by
  intro es
  induction es with
  | nil =>
    intro K_cur hsub hsum hbin
    rw [buildEdgeBranchTree, isEnumerativeBranchingProof_leaf]
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨x, hxP, rfl⟩ := hsub hy
    have hsumx : ∑ e ∈ incidentEdges inst v, x e = (B : ℝ) := by
      simpa [toFin] using hsum (toFin eEquiv x) hy
    have hbinx : ∀ e ∈ incidentEdges inst v, x e = 0 ∨ x e = 1 := by
      intro e he
      simpa [toFin] using hbin (toFin eEquiv x) hy e he (by simp)
    let S : Finset inst.graph.edgeSet := (incidentEdges inst v).filter fun e ↦ x e = 1
    have hSsub : S ⊆ incidentEdges inst v := Finset.filter_subset _ _
    have hS1 : ∑ e ∈ S, x e = (S.card : ℝ) := by
      have hpt : ∀ e ∈ S, x e = 1 := fun e he ↦ (Finset.mem_filter.mp he).2
      rw [Finset.sum_congr rfl hpt]
      simp
    have hS0 : ∑ e ∈ incidentEdges inst v \ S, x e = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [Finset.mem_sdiff] at he
      rcases hbinx e he.1 with h0 | h1
      · exact h0
      · exact absurd (Finset.mem_filter.mpr ⟨he.1, h1⟩) he.2
    have hScard_eq : (S.card : ℝ) = (B : ℝ) := by
      have hsplit := (Finset.sum_sdiff hSsub (f := x)).symm
      rw [hS1, hS0, zero_add] at hsplit
      linarith
    have hScard_int : (S.card : ℤ) = B := by exact_mod_cast hScard_eq
    have hpar_eq : S.card % 2 = if inst.parities v then 0 else 1 := by
      cases hp : inst.parities v <;>
        simp only [hp, ↓reduceIte, Bool.false_eq_true] at hBpar ⊢ <;> omega
    have hineq := ((mem_tseitinPolytope_iff inst).mp hxP).2 v S hSsub hpar_eq
    have h1minus : ∑ e ∈ S, (1 - x e) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [(Finset.mem_filter.mp he).2, sub_self]
    rw [h1minus, hS0, add_zero] at hineq
    linarith
  | cons e₀ rest ih =>
    intro K_cur hsub hsum hbin
    rw [buildEdgeBranchTree, isEnumerativeBranchingProof_node]
    refine ⟨fun y hy ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨x, hxP, rfl⟩ := hsub hy
      have hx01 := ((mem_tseitinPolytope_iff inst).mp hxP).1 e₀
      rw [dotProduct_indVec]
      simpa [toFin] using hx01
    · have hb01 : b = 0 ∨ b = 1 := by
        rw [Finset.mem_Icc, int_ceil_zero_rat] at hb
        have h1 : ⌊(1 : ℚ)⌋ = 1 := by exact_mod_cast Int.floor_intCast (1 : ℤ)
        rw [h1] at hb
        omega
      refine ih (Set.inter_subset_left.trans hsub) (fun y hy ↦ hsum y hy.1)
        (fun y hy e he hnot ↦ ?_)
      by_cases he0 : e = e₀
      · subst he0
        have hyb : y (eEquiv e) = (b : ℝ) := by
          have := hy.2
          rw [mem_hyperplane_iff, dotProduct_indVec, Finset.sum_singleton] at this
          exact this
        rcases hb01 with rfl | rfl <;> simp [hyb]
      · exact hbin y hy.1 e he (by simp [he0, hnot])

/-- Recursive Beame et al. enumerative branching tree for vertex subset `U` with cut sum `B`. -/
private noncomputable def buildTseitinTreeAux {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj]
    {m : ℕ} (eEquiv : inst.graph.edgeSet ≃ Fin m) :
    ℕ → Finset V → ℤ → EnumerativeBranchingTree m
  | d, U, B =>
    if _ : U.card ≤ 1 then
      if hne : U.Nonempty then
        buildEdgeBranchTree eEquiv (incidentEdges inst hne.choose).toList
      else
        .leaf
    else
      match d with
      | 0 => .leaf
      | d' + 1 =>
        let U₁ := (Finset.exists_subset_card_eq (Nat.div_le_self U.card 2)).choose
        let U₂ := U \ U₁
        let E₁₂ := cutEdgesBetween inst U₁ U₂
        let E₁c := cutEdgesBetween inst U₁ (Finset.univ \ U)
        branchOnCut eEquiv E₁₂ fun b₁ ↦
          branchOnCut eEquiv E₁c fun b₂ ↦
            if (b₁ + b₂) % 2 ≠ (parityCount inst U₁ : ℤ) % 2 then
              buildTseitinTreeAux inst eEquiv d' U₁ (b₁ + b₂)
            else
              buildTseitinTreeAux inst eEquiv d' U₂ (b₁ + (B - b₂))

private theorem buildTseitinTreeAux_nodeCount_le {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj]
    {m : ℕ} (eEquiv : inst.graph.edgeSet ≃ Fin m) :
    ∀ (d : ℕ) (U : Finset V) (B : ℤ),
      (buildTseitinTreeAux inst eEquiv d U B).nodeCount ≤
        2 ^ (maxDegree inst + 1) *
          (Fintype.card V * maxDegree inst + 2) ^ (2 * d) := by
  have hleaf : ∀ (v : V),
      (buildEdgeBranchTree eEquiv (incidentEdges inst v).toList).nodeCount ≤
        2 ^ (maxDegree inst + 1) := by
    intro v
    have hlen : ((incidentEdges inst v).toList).length ≤ maxDegree inst := by
      rw [Finset.length_toList]
      exact Finset.le_sup (f := fun u : V ↦ (incidentEdges inst u).card) (Finset.mem_univ v)
    have h1 := (buildEdgeBranchTree_nodeCount_le eEquiv (incidentEdges inst v).toList).trans
      (Nat.sub_le _ 1)
    have h2 : 2 ^ (((incidentEdges inst v).toList).length + 1) ≤ 2 ^ (maxDegree inst + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hlen 1)
    exact h1.trans h2
  intro d
  induction d with
  | zero =>
    intro U B
    unfold buildTseitinTreeAux
    split_ifs with hle hne
    · simpa using hleaf hne.choose
    · simp only [enumNodeCount_leaf, mul_zero, pow_zero, mul_one]
      exact Nat.one_le_pow _ _ (by decide)
    · simp only [enumNodeCount_leaf, mul_zero, pow_zero, mul_one]
      exact Nat.one_le_pow _ _ (by decide)
  | succ d' ih =>
    intro U B
    unfold buildTseitinTreeAux
    split_ifs with hle hne
    · have h3 : 1 ≤ (Fintype.card V * maxDegree inst + 2) ^ (2 * (d' + 1)) :=
        Nat.one_le_pow _ _ (by omega)
      exact (hleaf hne.choose).trans (Nat.le_mul_of_pos_right _ h3)
    · rw [enumNodeCount_leaf]
      exact Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by omega))
    · dsimp only
      set U₁ := (Finset.exists_subset_card_eq (Nat.div_le_self U.card 2)).choose
      set U₂ := U \ U₁
      set E₁₂ := cutEdgesBetween inst U₁ U₂
      set E₁c := cutEdgesBetween inst U₁ (Finset.univ \ U)
      set M : ℕ := Fintype.card V * maxDegree inst + 1
      set C : ℕ := 2 ^ (maxDegree inst + 1) * (M + 1) ^ (2 * d')
      have hC_pos : 1 ≤ C :=
        Nat.mul_pos (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by omega))
      have hU₁_card : U₁.card ≤ Fintype.card V := Finset.card_le_univ U₁
      have hE₁₂_le : E₁₂.card + 1 ≤ M := by
        have h1 : E₁₂.card ≤ U₁.card * maxDegree inst := cutEdgesBetween_card_le inst U₁ U₂
        have h2 : U₁.card * maxDegree inst ≤ Fintype.card V * maxDegree inst :=
          Nat.mul_le_mul_right _ hU₁_card
        omega
      have hE₁c_le : E₁c.card + 1 ≤ M := by
        have h1 : E₁c.card ≤ U₁.card * maxDegree inst :=
          cutEdgesBetween_card_le inst U₁ (Finset.univ \ U)
        have h2 : U₁.card * maxDegree inst ≤ Fintype.card V * maxDegree inst :=
          Nat.mul_le_mul_right _ hU₁_card
        omega
      have hinner : ∀ b₁ : ℤ,
          (branchOnCut eEquiv E₁c fun b₂ ↦
            if (b₁ + b₂) % 2 ≠ (parityCount inst U₁ : ℤ) % 2 then
              buildTseitinTreeAux inst eEquiv d' U₁ (b₁ + b₂)
            else
              buildTseitinTreeAux inst eEquiv d' U₂ (b₁ + (B - b₂))).nodeCount ≤ 1 + M * C := by
        intro b₁
        have hstep := branchOnCut_nodeCount_le eEquiv E₁c
          (fun b₂ ↦ if (b₁ + b₂) % 2 ≠ (parityCount inst U₁ : ℤ) % 2 then
            buildTseitinTreeAux inst eEquiv d' U₁ (b₁ + b₂)
          else
            buildTseitinTreeAux inst eEquiv d' U₂ (b₁ + (B - b₂)))
          (C := C) fun b₂ _ ↦ by
            split_ifs
            · exact ih U₁ (b₁ + b₂)
            · exact ih U₂ (b₁ + (B - b₂))
        have hmul : (E₁c.card + 1) * C ≤ M * C := Nat.mul_le_mul_right C hE₁c_le
        omega
      have houter := branchOnCut_nodeCount_le eEquiv E₁₂ _ (C := 1 + M * C) fun b₁ _ ↦ hinner b₁
      have hmul2 : (E₁₂.card + 1) * (1 + M * C) ≤ M * (1 + M * C) :=
        Nat.mul_le_mul_right _ hE₁₂_le
      have hpow_eq : (M + 1) ^ (2 * (d' + 1)) = (M + 1) ^ 2 * (M + 1) ^ (2 * d') := by
        rw [Nat.mul_add, Nat.mul_one, pow_add, mul_comm]
      have hgoal_eq : 2 ^ (maxDegree inst + 1) * (M + 1) ^ (2 * (d' + 1)) =
          (M + 1) ^ 2 * C := by
        rw [hpow_eq]; ring
      have hM2 : 1 + M * (1 + M * C) ≤ (M + 1) ^ 2 * C := by nlinarith
      calc
        (branchOnCut eEquiv E₁₂ _).nodeCount ≤ 1 + (E₁₂.card + 1) * (1 + M * C) := houter
        _ ≤ 1 + M * (1 + M * C) := by omega
        _ ≤ (M + 1) ^ 2 * C := hM2
        _ = 2 ^ (maxDegree inst + 1) *
              (Fintype.card V * maxDegree inst + 2) ^ (2 * (d' + 1)) := hgoal_eq.symm

private theorem isEnumerativeBranchingProof_base {V : Type*} [Fintype V]
    [DecidableEq V] (inst : TseitinInstance V) [DecidableRel inst.graph.Adj]
    {m : ℕ} (eEquiv : inst.graph.edgeSet ≃ Fin m)
    {U : Finset V} {B : ℤ} {K_cur : Set (Fin m → ℝ)}
    (hle : U.card ≤ 1)
    (hsub : K_cur ⊆ toFin eEquiv '' tseitinPolytope inst)
    (hsum : ∀ y ∈ K_cur, ∑ e ∈ cutEdges inst U, y (eEquiv e) = (B : ℝ))
    (hpar : B % 2 ≠ (parityCount inst U : ℤ) % 2) :
    IsEnumerativeBranchingProof
      (if hne : U.Nonempty then
        buildEdgeBranchTree eEquiv (incidentEdges inst hne.choose).toList
      else .leaf) K_cur := by
  split_ifs with hne
  · set v : V := hne.choose
    have hv : v ∈ U := hne.choose_spec
    have hUeq : U = {v} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun _ hw ↦ Finset.card_le_one.mp hle _ hw _ hv⟩
    have hcut : cutEdges inst U = incidentEdges inst v := by
      rw [hUeq, cutEdges_singleton]
    have hpar_v : (parityCount inst U : ℤ) % 2 = if inst.parities v then 1 else 0 := by
      rw [hUeq]
      unfold parityCount
      rw [Finset.filter_singleton]
      cases inst.parities v <;> simp
    rw [hpar_v] at hpar
    rw [hcut] at hsum
    exact isEnumerativeBranchingProof_buildEdgeBranchTree inst eEquiv v B hpar
      (incidentEdges inst v).toList hsub hsum fun _ _ e he hnot ↦
        absurd (Finset.mem_toList.mpr he) hnot
  · rw [isEnumerativeBranchingProof_leaf]
    have hUempty : U = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    subst hUempty
    apply Set.eq_empty_of_forall_notMem
    intro y hy
    have h0 := hsum y hy
    rw [cutEdges_empty, Finset.sum_empty] at h0
    have hB0 : B = 0 := by exact_mod_cast h0.symm
    rw [hB0] at hpar
    simp [parityCount] at hpar

private theorem isEnumerativeBranchingProof_buildTseitinTreeAux {V : Type*} [Fintype V]
    [DecidableEq V] (inst : TseitinInstance V) [DecidableRel inst.graph.Adj]
    {m : ℕ} (eEquiv : inst.graph.edgeSet ≃ Fin m) :
    ∀ (d : ℕ) (U : Finset V) (B : ℤ) {K_cur : Set (Fin m → ℝ)},
      U.card ≤ 2 ^ d →
      K_cur ⊆ toFin eEquiv '' tseitinPolytope inst →
      (∀ y ∈ K_cur, ∑ e ∈ cutEdges inst U, y (eEquiv e) = (B : ℝ)) →
      B % 2 ≠ (parityCount inst U : ℤ) % 2 →
      IsEnumerativeBranchingProof (buildTseitinTreeAux inst eEquiv d U B) K_cur := by
  intro d
  induction d with
  | zero =>
    intro U B K_cur hcard hsub hsum hpar
    have hle : U.card ≤ 1 := by simpa using hcard
    unfold buildTseitinTreeAux
    rw [dite_eq_left_iff.mpr fun h ↦ absurd hle h]
    exact isEnumerativeBranchingProof_base inst eEquiv hle hsub hsum hpar
  | succ d' ih =>
    intro U B K_cur hcard hsub hsum hpar
    unfold buildTseitinTreeAux
    by_cases hle : U.card ≤ 1
    · rw [dite_eq_left_iff.mpr fun h ↦ absurd hle h]
      exact isEnumerativeBranchingProof_base inst eEquiv hle hsub hsum hpar
    · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hle]
      dsimp only
      have hex := (Finset.exists_subset_card_eq (Nat.div_le_self U.card 2)).choose_spec
      set U₁ := (Finset.exists_subset_card_eq (Nat.div_le_self U.card 2)).choose
      set U₂ := U \ U₁
      have hU₁sub : U₁ ⊆ U := hex.1
      have hU₁card_eq : U₁.card = U.card / 2 := hex.2
      have hdisj : Disjoint U₁ U₂ := Finset.disjoint_sdiff
      have hunion : U₁ ∪ U₂ = U := Finset.union_sdiff_of_subset hU₁sub
      have hU₂card_eq : U₂.card = U.card - U.card / 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU₁sub, hU₁card_eq]
      have hU₁_le : U₁.card ≤ 2 ^ d' := by
        have _hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by ring
        omega
      have hU₂_le : U₂.card ≤ 2 ^ d' := by
        have _hpow : 2 ^ (d' + 1) = 2 * 2 ^ d' := by ring
        omega
      set E₁₂ := cutEdgesBetween inst U₁ U₂
      set E₁c := cutEdgesBetween inst U₁ (Finset.univ \ U)
      set E₂c := cutEdgesBetween inst U₂ (Finset.univ \ U)
      have hdisj₁c : Disjoint U₁ (Finset.univ \ U) :=
        Finset.disjoint_left.mpr fun v hv₁ hvc ↦ (Finset.mem_sdiff.mp hvc).2 (hU₁sub hv₁)
      have hdisj₂c : Disjoint U₂ (Finset.univ \ U) :=
        Finset.disjoint_left.mpr fun v hv₂ hvc ↦
          (Finset.mem_sdiff.mp hvc).2 (Finset.sdiff_subset hv₂)
      have hbox_K : ∀ {K' : Set (Fin m → ℝ)}, K' ⊆ K_cur →
          ∀ y ∈ K', ∀ j : Fin m, 0 ≤ y j ∧ y j ≤ 1 := by
        intro K' hK' y hy j
        obtain ⟨x, hxP, rfl⟩ := hsub (hK' hy)
        exact ((mem_tseitinPolytope_iff inst).mp hxP).1 (eEquiv.symm j)
      refine isEnumerativeBranchingProof_branchOnCut eEquiv E₁₂ _ (hbox_K Set.Subset.rfl)
        fun b₁ _ ↦ ?_
      refine isEnumerativeBranchingProof_branchOnCut eEquiv E₁c _
        (hbox_K fun _ hy ↦ hy.1) fun b₂ _ ↦ ?_
      set K₂ : Set (Fin m → ℝ) :=
        {y ∈ {y ∈ K_cur | ∑ e ∈ E₁₂, y (eEquiv e) = (b₁ : ℝ)} |
          ∑ e ∈ E₁c, y (eEquiv e) = (b₂ : ℝ)}
      have hK₂_sub : K₂ ⊆ K_cur := fun _ hy ↦ hy.1.1
      have hpar_union : parityCount inst U = parityCount inst U₁ + parityCount inst U₂ := by
        rw [← hunion]; exact parityCount_union inst hdisj
      split_ifs with hpar₁
      · refine ih U₁ (b₁ + b₂) hU₁_le (hK₂_sub.trans hsub) (fun y hy ↦ ?_) hpar₁
        have hcut₁ : cutEdges inst U₁ = E₁₂ ∪ E₁c := by
          rw [cutEdges_left_union inst hdisj, hunion]
        have hdisj_e : Disjoint E₁₂ E₁c :=
          cutEdgesBetween_disjoint_right inst hdisj hdisj₁c hdisj₂c
        rw [hcut₁, Finset.sum_union hdisj_e, hy.1.2, hy.2]
        push_cast; ring
      · have hpar₂ : (b₁ + (B - b₂)) % 2 ≠ (parityCount inst U₂ : ℤ) % 2 := by
          rw [hpar_union] at hpar
          push_cast at hpar
          omega
        refine ih U₂ (b₁ + (B - b₂)) hU₂_le (hK₂_sub.trans hsub) (fun y hy ↦ ?_) hpar₂
        have hcut₂ : cutEdges inst U₂ = E₁₂ ∪ E₂c := by
          rw [cutEdges_left_union inst hdisj.symm, Finset.union_comm U₂ U₁, hunion,
            cutEdgesBetween_comm inst U₂ U₁]
        have hdisj_e₂ : Disjoint E₁₂ E₂c := by
          change Disjoint (cutEdgesBetween inst U₁ U₂) (cutEdgesBetween inst U₂ (Finset.univ \ U))
          rw [cutEdgesBetween_comm inst U₁ U₂]
          exact cutEdgesBetween_disjoint_right inst hdisj.symm hdisj₂c hdisj₁c
        have hcutU : cutEdges inst U = E₁c ∪ E₂c := by
          conv_lhs => rw [← hunion]
          rw [cutEdges_union_eq inst, hunion]
        have hdisj_eU : Disjoint E₁c E₂c := by
          change Disjoint (cutEdgesBetween inst U₁ (Finset.univ \ U))
            (cutEdgesBetween inst U₂ (Finset.univ \ U))
          rw [cutEdgesBetween_comm inst U₁ _, cutEdgesBetween_comm inst U₂ _]
          exact cutEdgesBetween_disjoint_right inst hdisj₁c.symm hdisj₂c.symm hdisj
        have hsumU : ∑ e ∈ E₁c, y (eEquiv e) + ∑ e ∈ E₂c, y (eEquiv e) = (B : ℝ) := by
          rw [← Finset.sum_union hdisj_eU, ← hcutU]
          exact hsum y (hK₂_sub hy)
        rw [hcut₂, Finset.sum_union hdisj_e₂, hy.1.2]
        have hsum₁c : ∑ e ∈ E₁c, y (eEquiv e) = (b₂ : ℝ) := hy.2
        push_cast
        linarith

/-! ### Theorem 3: Quasi-Polynomial Cutting Planes Upper Bound for Tseitin Formulas -/

/-- Beame et al.'s enumerative branching proof for the Tseitin polytope transported to
`Fin |E| → ℝ`, with node count at most `2^(Δ + 1) * (n * Δ + 2)^(2 * ⌈log₂ n⌉)`. -/
theorem tseitin_enumerative_branching_proof {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] :
    ∃ T : EnumerativeBranchingTree (Fintype.card inst.graph.edgeSet),
      IsEnumerativeBranchingProof T
        ((fun x : inst.graph.edgeSet → ℝ ↦
          fun j ↦ x ((Fintype.equivFin inst.graph.edgeSet).symm j)) '' tseitinPolytope inst) ∧
      T.nodeCount ≤
        2 ^ (maxDegree inst + 1) *
          (Fintype.card V * maxDegree inst + 2) ^ (2 * Nat.clog 2 (Fintype.card V)) := by
  let eEquiv := Fintype.equivFin inst.graph.edgeSet
  let d := Nat.clog 2 (Fintype.card V)
  refine ⟨buildTseitinTreeAux inst eEquiv d Finset.univ 0, ?_,
    buildTseitinTreeAux_nodeCount_le inst eEquiv d Finset.univ 0⟩
  have hcard : (Finset.univ : Finset V).card ≤ 2 ^ d := by
    rw [Finset.card_univ]
    exact Nat.le_pow_clog (by decide) (Fintype.card V)
  have hpar : (0 : ℤ) % 2 ≠ (parityCount inst Finset.univ : ℤ) % 2 := by
    obtain ⟨k, hk⟩ := inst.odd_total
    change (0 : ℤ) % 2 ≠ ((Finset.univ.filter fun v ↦ inst.parities v = true).card : ℤ) % 2
    rw [hk]
    omega
  exact isEnumerativeBranchingProof_buildTseitinTreeAux inst eEquiv d Finset.univ 0 hcard
    Set.Subset.rfl (fun _ _ ↦ by simp [cutEdges_univ]) hpar

/-- **Theorem 3** (coordinate-indexed form): Every Tseitin instance on an `n`-vertex graph of
maximum degree `Δ` admits a Cutting Planes refutation of length
`2^(Δ + 2) * (n * Δ + 2)^(2 * ⌈log₂ n⌉)` on `Fin |E| → ℝ`. -/
theorem tseitin_cp_upper_bound_fin {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] :
    ∃ L : List (Fin (Fintype.card inst.graph.edgeSet) → ℤ),
      cgCutList
        ((fun x : inst.graph.edgeSet → ℝ ↦
          fun j ↦ x ((Fintype.equivFin inst.graph.edgeSet).symm j)) '' tseitinPolytope inst)
        L = ∅ ∧
      L.length ≤
        2 ^ (maxDegree inst + 2) *
          (Fintype.card V * maxDegree inst + 2) ^ (2 * Nat.clog 2 (Fintype.card V)) := by
  let eEquiv := Fintype.equivFin inst.graph.edgeSet
  obtain ⟨T, hT, hT_count⟩ := tseitin_enumerative_branching_proof inst
  have hKc : IsCompact (toFin eEquiv '' tseitinPolytope inst) :=
    (isCompact_tseitinPolytope inst).image (continuous_toFin eEquiv)
  have hKconv : Convex ℝ (toFin eEquiv '' tseitinPolytope inst) :=
    convex_toFin_image eEquiv (convex_tseitinPolytope inst)
  obtain ⟨L, hL_empty, hL_len⟩ := enumBranching_to_cgCutList hKc hKconv hT
  refine ⟨L, hL_empty, ?_⟩
  have hpow : 2 ^ (maxDegree inst + 2) = 2 * 2 ^ (maxDegree inst + 1) := by ring
  calc
    L.length ≤ 2 * T.nodeCount - 1 := hL_len
    _ ≤ 2 * T.nodeCount := Nat.sub_le _ _
    _ ≤ 2 * (2 ^ (maxDegree inst + 1) *
          (Fintype.card V * maxDegree inst + 2) ^ (2 * Nat.clog 2 (Fintype.card V))) :=
        Nat.mul_le_mul_left 2 hT_count
    _ = 2 ^ (maxDegree inst + 2) *
          (Fintype.card V * maxDegree inst + 2) ^ (2 * Nat.clog 2 (Fintype.card V)) := by
        rw [hpow, mul_assoc]

/-- **Theorem 3**: Every Tseitin instance on an `n`-vertex graph of maximum degree `Δ` admits a
Cutting Planes refutation `L` of length at most `2^(Δ + 2) * (n * Δ + 2)^(2 * ⌈log₂ n⌉)` directly
on `tseitinPolytope inst ⊆ ℝ^E`. -/
theorem tseitin_cp_upper_bound {V : Type*} [Fintype V] [DecidableEq V]
    (inst : TseitinInstance V) [DecidableRel inst.graph.Adj] :
    ∃ L : List (inst.graph.edgeSet → ℤ),
      cgCutListOn (tseitinPolytope inst) L = ∅ ∧
      L.length ≤
        2 ^ (maxDegree inst + 2) *
          (Fintype.card V * maxDegree inst + 2) ^ (2 * Nat.clog 2 (Fintype.card V)) := by
  let eEquiv := Fintype.equivFin inst.graph.edgeSet
  obtain ⟨L_fin, hL_empty, hL_len⟩ := tseitin_cp_upper_bound_fin inst
  refine ⟨L_fin.map (ofFinInt eEquiv), ?_, ?_⟩
  · have himg : toFin eEquiv '' cgCutListOn (tseitinPolytope inst) (L_fin.map (ofFinInt eEquiv)) =
        ∅ := by
      rw [← cgCutList_toFin_image]
      exact hL_empty
    exact Set.image_eq_empty.mp himg
  · simpa [List.length_map] using hL_len

/-! ### Unconditional Non-Vacuity Witness on `K₃` -/

/-- Concrete Tseitin instance on the triangle `K₃` (`Fin 3`) with all vertex parities `true`. -/
abbrev k3TseitinInstance : TseitinInstance (Fin 3) where
  graph := ⊤
  parities := fun _ ↦ true
  odd_total := ⟨1, by decide⟩

private theorem k3_incidentEdges_card (v : Fin 3) :
    (incidentEdges k3TseitinInstance v).card = 2 := by
  fin_cases v <;> decide

/-- Unconditional non-vacuity witness: the Tseitin polytope of `k3TseitinInstance` is nonempty
(containing the fractional midpoint `1/2`), compact, convex, and admits a valid Cutting Planes
refutation via `tseitin_cp_upper_bound`. -/
theorem tseitin_nonvacuity :
    (tseitinPolytope k3TseitinInstance).Nonempty ∧
      IsCompact (tseitinPolytope k3TseitinInstance) ∧
      Convex ℝ (tseitinPolytope k3TseitinInstance) ∧
      ∃ L : List (k3TseitinInstance.graph.edgeSet → ℤ),
        cgCutListOn (tseitinPolytope k3TseitinInstance) L = ∅ ∧
        L.length ≤
          2 ^ (maxDegree k3TseitinInstance + 2) *
            (Fintype.card (Fin 3) * maxDegree k3TseitinInstance + 2) ^
              (2 * Nat.clog 2 (Fintype.card (Fin 3))) := by
  refine ⟨⟨fun _ ↦ (1 / 2 : ℝ), ?_⟩, isCompact_tseitinPolytope k3TseitinInstance,
    convex_tseitinPolytope k3TseitinInstance, tseitin_cp_upper_bound k3TseitinInstance⟩
  rw [mem_tseitinPolytope_iff k3TseitinInstance]
  refine ⟨fun _ ↦ by constructor <;> norm_num, fun v S hS _ ↦ ?_⟩
  have h1 : ∑ _e ∈ S, (1 - (1 / 2 : ℝ)) = (S.card : ℝ) * (1 / 2) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  have h2 : ∑ _e ∈ incidentEdges k3TseitinInstance v \ S, (1 / 2 : ℝ) =
      ((incidentEdges k3TseitinInstance v \ S).card : ℝ) * (1 / 2) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2]
  have hcard : S.card + (incidentEdges k3TseitinInstance v \ S).card =
      (incidentEdges k3TseitinInstance v).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS]
    exact Nat.add_sub_of_le (Finset.card_le_card hS)
  have hdeg : (incidentEdges k3TseitinInstance v).card = 2 := k3_incidentEdges_card v
  have hcard_real : (S.card : ℝ) + ((incidentEdges k3TseitinInstance v \ S).card : ℝ) = 2 := by
    exact_mod_cast hcard.trans hdeg
  linarith

end

end Papers.lipics_ccc_2020_34
