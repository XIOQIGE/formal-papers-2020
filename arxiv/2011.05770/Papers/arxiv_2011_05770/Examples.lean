module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Avni, Jonathan Breuer, Gil Kalai, Barry
   Simon, "Periodic Boundary Conditions for Periodic Jacobi Matrices on Trees",
   arXiv:2011.05770v1, https://arxiv.org/abs/2011.05770. Original paper copyright (c) 2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2011_05770.HomogeneousBC
public import Papers.arxiv_2011_05770.Lego
public import Papers.arxiv_2011_05770.RandomBC

import Mathlib.Tactic.FinCases

/-!
# Lego Transfer Corollaries and Non-Degenerate Graph/Block Benchmarks

Combines the lego block representation (`Lego.lean`) with the random centered boundary condition
theorem (`RandomBC.lean`) and homogeneous cover theorems (`HomogeneousBC.lean`) of
`arXiv:2011.05770v1`, and provides concrete non-degenerate intended-domain benchmarks:

## Main declarations

* `tendsto_graphEigenvalueCountingMeasure_ae_pairingSeqMeasure`: almost-sure weak convergence of
  normalized eigenvalue counting measures of random lego covers `legoCover ... (pairingPerm (ω r))`
  of any finite connected Serre graph with `2 ≤ ℓ` chords to `graphDOSMeasure`.
* `tendsto_graphEigenvalueCountingMeasure_cosetPerm`,
  `exists_lego_tower_tendsto_graphDOSMeasure`: weak convergence to `graphDOSMeasure` for arbitrary
  sequences of finite-index normal subgroups converging to infinity, and existence of decreasing
  towers of finite homogeneous lego covers for any finite connected Serre graph.
* `isCovering_cosetCoverIncl`: verification that subgroup inclusion `H₂ ≤ H₁` induces a Serre
  graph covering morphism `cosetCoverIncl ℓ hH`.
* `asymGraph`, `asymOrientation`, `asymSpanningTree`, `asymChordEquiv`, `asymJacobiParams`,
  `asymGraph_connected`, `asymGraph_isLeafless`, `isTree_asymUniversalCover`,
  `asymLego_convergence_witness`: explicit non-regular finite connected leafless Serre graph on 2
  vertices (outgoing degrees 5 and 3, 3 chords) with non-constant Jacobi parameters, verifying
  universal-cover tree structure and both random and homogeneous lego convergence.
* `sampleBlockParams`, `sampleBlockDOS_compl_Icc_eq_zero`, `sampleBlock_randomBC_ae`,
  `sanovCongSubgroup`, `sampleBlock_congTower_tendsto`, `isCovering_sanovCongCover_incl`:
  explicit non-diagonal complex Hermitian `2 × 2` block Jacobi matrix parameters, random BC
  convergence, homogeneous congruence tower convergence via Sanov's embedding, and covering-map
  verification along tower steps.

## Source correspondence

* Section 1: lego block transfer of periodic Jacobi convergence results to general finite leafless
  graphs (`tendsto_graphEigenvalueCountingMeasure_ae_pairingSeqMeasure`,
  `tendsto_graphEigenvalueCountingMeasure_cosetPerm`, `exists_lego_tower_tendsto_graphDOSMeasure`).
* Section 2: random centered boundary conditions on `asymGraph` and `sampleBlockParams`.
* Section 3: homogeneous covers, `cosetCoverIncl`, and the Sanov/congruence tower.

## Formalization notes

None in the results and examples below.
-/

public section

open MeasureTheory Filter Topology TauCeti
open scoped ENNReal MatrixGroups

namespace Papers.arxiv_2011_05770

section LegoTransferCorollaries

/-- Random boundary conditions transfer via the lego representation: for any finite Serre graph
`Γ` with spanning tree `T`, orientation `O`, and `ℓ ≥ 2` chords `ch`, the normalized eigenvalue
counting measures of the random lego covers `legoCover Γ T O hO ch (pairingPerm (ω r))` converge
weakly almost surely under `pairingSeqMeasure ℓ` to `graphDOSMeasure Γ T O hO ch J`. -/
theorem tendsto_graphEigenvalueCountingMeasure_ae_pairingSeqMeasure
    (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (hℓ : 2 ≤ ℓ) (J : GraphJacobiParams Γ) :
    have _ := nonempty_of_spanningTree Γ T
    ∀ᵐ ω ∂pairingSeqMeasure ℓ,
      Tendsto (fun r ↦ graphEigenvalueCountingMeasure
          (legoCover Γ T O hO ch (pairingPerm (ω r)))
          (J.pullback (legoCoverProj Γ T O hO ch (pairingPerm (ω r)))))
        atTop (𝓝 (graphDOSMeasure Γ T O hO ch J)) := by
  have _ := nonempty_of_spanningTree Γ T
  have _ : NeZero (Fintype.card Γ.V) := ⟨Fintype.card_ne_zero⟩
  let eV := Fintype.equivFin Γ.V
  let P := legoBlockParams Γ T hO ch eV J
  filter_upwards [tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure hℓ P] with ω hω
  convert hω using 2
  · exact graphEigenvalueCountingMeasure_legoCover Γ T O hO ch eV J (pairingPerm (ω _))
  · exact graphDOSMeasure_eq_dosMeasure Γ T O hO ch eV J

/-- Homogeneous cover convergence transfer via the lego representation: for any finite Serre graph
`Γ` with spanning tree `T`, orientation `O`, chord bijection `ch`, and any sequence of finite-index
normal subgroups `H n` of `FreeGroup (Fin ℓ)` converging to infinity, the normalized eigenvalue
counting measures of `legoCover ... (cosetPerm (H n))` converge weakly to `graphDOSMeasure`. -/
theorem tendsto_graphEigenvalueCountingMeasure_cosetPerm
    (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (J : GraphJacobiParams Γ)
    {H : ℕ → Subgroup (FreeGroup (Fin ℓ))}
    (hN : ∀ n, (H n).Normal) (hK : ConvergesToInfinity H)
    [∀ n, Fintype (Quotient (QuotientGroup.rightRel (H n)))]
    [∀ n, DecidableEq (Quotient (QuotientGroup.rightRel (H n)))] :
    have _ := nonempty_of_spanningTree Γ T
    Tendsto (fun n ↦ graphEigenvalueCountingMeasure
        (legoCover Γ T O hO ch (cosetPerm (H n)))
        (J.pullback (legoCoverProj Γ T O hO ch (cosetPerm (H n)))))
      atTop (𝓝 (graphDOSMeasure Γ T O hO ch J)) :=
  tendsto_graphEigenvalueCountingMeasure_of_tendsto_block Γ T O hO ch J
    (fun n ↦ cosetPerm (H n))
    fun _ _ P ↦ tendsto_eigenvalueCountingMeasure_cosetPerm P hN hK

/-- Existence of a decreasing tower of finite homogeneous lego covers of any finite connected
Serre graph `Γ` whose normalized eigenvalue counting measures converge weakly to
`graphDOSMeasure Γ T O hO ch J`. -/
theorem exists_lego_tower_tendsto_graphDOSMeasure
    (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    (T : Γ.SpanningTree) (O : Set Γ.E) (hO : Γ.IsOrientation O)
    {ℓ : ℕ} (ch : ↥(O \ T.darts) ≃ Fin ℓ) (J : GraphJacobiParams Γ) :
    have _ := nonempty_of_spanningTree Γ T
    ∃ H : ℕ → Subgroup (FreeGroup (Fin ℓ)),
      (∀ n, (H n).Normal) ∧ (∀ n, (H n).FiniteIndex) ∧
        Antitone H ∧ ConvergesToInfinity H ∧
        ∀ [∀ n, Fintype (Quotient (QuotientGroup.rightRel (H n)))]
          [∀ n, DecidableEq (Quotient (QuotientGroup.rightRel (H n)))],
          Tendsto (fun n ↦ graphEigenvalueCountingMeasure
              (legoCover Γ T O hO ch (cosetPerm (H n)))
              (J.pullback (legoCoverProj Γ T O hO ch (cosetPerm (H n)))))
            atTop (𝓝 (graphDOSMeasure Γ T O hO ch J)) := by
  obtain ⟨H, hN, hfin, hanti, _, hK⟩ := exists_tower_normal_finiteIndex ℓ
  refine ⟨H, hN, hfin, hanti, hK, ?_⟩
  intro _ _
  exact tendsto_graphEigenvalueCountingMeasure_cosetPerm Γ T O hO ch J hN hK

end LegoTransferCorollaries

section CoverStructureVerification

/-- Inclusion of subgroups `H₂ ≤ H₁` induces a Serre covering morphism
`cosetCoverIncl ℓ hH : cosetCover ℓ H₂ → cosetCover ℓ H₁`. -/
theorem isCovering_cosetCoverIncl (ℓ : ℕ) {H₁ H₂ : Subgroup (FreeGroup (Fin ℓ))} (hH : H₂ ≤ H₁) :
    IsCovering (cosetCoverIncl ℓ hH) := by
  rw [isCovering_iff]
  intro x
  refine ⟨fun d₁ d₂ h ↦ Subtype.ext ?_, fun e ↦ ?_⟩
  · have h1 : d₁.1.1 = x := d₁.2
    have h2 : d₂.1.1 = x := d₂.2
    have hE : (cosetCoverIncl ℓ hH).mapE d₁.1 = (cosetCoverIncl ℓ hH).mapE d₂.1 :=
      congrArg Subtype.val h
    have hsnd : d₁.1.2 = d₂.1.2 :=
      congrArg (fun (e : Quotient (QuotientGroup.rightRel H₁) × (Fin ℓ × Bool)) ↦ e.2) hE
    exact Prod.ext (h1.trans h2.symm) hsnd
  · exact ⟨⟨(x, e.1.2), rfl⟩, Subtype.ext (Prod.ext e.2.symm rfl)⟩

end CoverStructureVerification

section AsymmetricGraphBenchmark

/-- Explicit non-regular finite connected leafless Serre graph on `Fin 2`:
geometric edge `0` bridges `0` and `1`, geometric edges `1` and `2` are self-loops at `0`,
and geometric edge `3` is a self-loop at `1` (giving outgoing degrees `5` and `3`). -/
@[expose, instance_reducible] def asymGraph : SerreGraph where
  V := Fin 2
  E := Fin 4 × Bool
  src e :=
    if e.1 = 0 then (if e.2 then (0 : Fin 2) else 1)
    else if e.1 = 3 then (1 : Fin 2) else 0
  rev e := (e.1, !e.2)
  rev_rev e := by rcases e with ⟨_, b⟩; cases b <;> rfl
  rev_ne e hd := by rcases e with ⟨_, b⟩; cases b <;> simp at hd

instance asymGraph_fintypeV : Fintype asymGraph.V := inferInstanceAs (Fintype (Fin 2))
instance asymGraph_fintypeE : Fintype asymGraph.E := inferInstanceAs (Fintype (Fin 4 × Bool))
instance asymGraph_decidableEqV : DecidableEq asymGraph.V := inferInstanceAs (DecidableEq (Fin 2))
instance asymGraph_decidableEqE : DecidableEq asymGraph.E :=
  inferInstanceAs (DecidableEq (Fin 4 × Bool))
instance asymGraph_nonemptyV : Nonempty asymGraph.V := inferInstanceAs (Nonempty (Fin 2))

@[simp] theorem asymGraph_src (e : Fin 4 × Bool) :
    asymGraph.src e =
      if e.1 = 0 then (if e.2 then (0 : Fin 2) else 1)
      else if e.1 = 3 then (1 : Fin 2) else 0 := rfl

@[simp] theorem asymGraph_rev (e : Fin 4 × Bool) :
    asymGraph.rev e = (e.1, !e.2) := rfl

@[simp] theorem asymGraph_tgt (e : Fin 4 × Bool) :
    asymGraph.tgt e =
      if e.1 = 0 then (if !e.2 then (0 : Fin 2) else 1)
      else if e.1 = 3 then (1 : Fin 2) else 0 := rfl

/-- Orientation of `asymGraph` selecting the `true` dart of each geometric edge. -/
@[expose] def asymOrientation : Set asymGraph.E := {e | e.2 = true}

/-- `asymOrientation` is a valid orientation of `asymGraph`. -/
theorem asymOrientation_isOrientation : asymGraph.IsOrientation asymOrientation := by
  rw [SerreGraph.isOrientation_iff]
  intro ⟨k, b⟩
  change (b = true) ↔ ¬(asymGraph.rev (k, b)).2 = true
  rw [asymGraph_rev]
  cases b <;> simp

/-- Spanning-tree darts of `asymGraph`: the single bridge edge `e.1 = 0` between `0` and `1`. -/
@[expose] def asymTreeDarts : Set asymGraph.E := {e | e.1 = 0}

/-- `asymTreeDarts` is closed under dart reversal. -/
theorem asymTreeDarts_rev_mem :
    ∀ e ∈ asymTreeDarts, asymGraph.rev e ∈ asymTreeDarts := by
  rintro ⟨k, b⟩ hk
  exact hk

private def asymTreeToSegment :
    (asymGraph.restrict asymTreeDarts asymTreeDarts_rev_mem).Hom SerreGraph.segment where
  mapV := fun (v : Fin 2) ↦ decide (v = 0)
  mapE e := e.1.2
  map_src e := by
    rcases e with ⟨⟨k, b⟩, hk⟩
    have hk0 : k = 0 := hk
    subst hk0
    rw [SerreGraph.segment_src, SerreGraph.restrict_src, asymGraph_src]
    cases b <;> rfl
  map_rev e := by
    rw [SerreGraph.segment_rev, SerreGraph.restrict_rev_val, asymGraph_rev]

private lemma asymTreeToSegment_mapE_injective :
    Function.Injective asymTreeToSegment.mapE := by
  rintro ⟨⟨k₁, b₁⟩, hk₁⟩ ⟨⟨k₂, b₂⟩, hk₂⟩ heq
  have hk10 : k₁ = 0 := hk₁
  have hk20 : k₂ = 0 := hk₂
  change b₁ = b₂ at heq
  subst hk10 hk20 heq
  rfl

private lemma fin_two_cases (v : Fin 2) : v = 0 ∨ v = 1 := by
  fin_cases v <;> simp

/-- Explicit single-bridge spanning tree of `asymGraph`. -/
@[expose] def asymSpanningTree : asymGraph.SpanningTree where
  darts := asymTreeDarts
  rev_mem := asymTreeDarts_rev_mem
  isTree := by
    rw [SerreGraph.isTree_iff]
    refine ⟨(SerreGraph.connected_iff _).mpr ⟨⟨(0 : Fin 2)⟩, ?_⟩, ?_⟩
    · refine SerreGraph.preconnected_of_forall_nonempty_path _ (0 : Fin 2) fun v ↦ ?_
      rcases fin_two_cases v with rfl | rfl
      · exact ⟨.nil⟩
      · have he : ((0, true) : asymGraph.E) ∈ asymTreeDarts := rfl
        exact ⟨Quiver.Hom.toPath ⟨⟨(0, true), he⟩, rfl, rfl⟩⟩
    · rw [SerreGraph.isAcyclic_iff]
      intro u p hp
      have hseg : SerreGraph.Path.IsReduced SerreGraph.segment
          (asymTreeToSegment.toPrefunctor.mapPath p) :=
        ((SerreGraph.Hom.isReduced_mapPath_iff _ asymTreeToSegment
          (fun _ _ _ h ↦ asymTreeToSegment_mapE_injective h) p).mpr hp)
      have hnil := (SerreGraph.isAcyclic_iff SerreGraph.segment).mp
        SerreGraph.segment_isTree.isAcyclic _ _ hseg
      exact Quiver.Path.eq_nil_of_length_zero p
        ((Prefunctor.length_mapPath _ p).symm.trans (congrArg Quiver.Path.length hnil))

@[simp] theorem asymSpanningTree_darts : asymSpanningTree.darts = asymTreeDarts := rfl

/-- Explicit bijection between the 3 positive chord darts of `asymGraph` and `Fin 3`. -/
@[expose] def asymChordEquiv :
    ↥(asymOrientation \ asymSpanningTree.darts) ≃ Fin 3 where
  toFun e := ⟨e.1.1.val - 1, by
    have hne : e.1.1 ≠ 0 := e.2.2
    have hpos : 0 < e.1.1.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
    have hlt : e.1.1.val < 4 := e.1.1.isLt
    omega⟩
  invFun i := ⟨(⟨i.val + 1, by omega⟩, true), rfl, by
    intro hmem
    change (⟨i.val + 1, by omega⟩ : Fin 4) = 0 at hmem
    have h0 := congrArg Fin.val hmem
    simp at h0⟩
  left_inv e := by
    rcases e with ⟨⟨k, b⟩, hb, hk⟩
    have hb' : b = true := hb
    have hne : k ≠ 0 := hk
    have hpos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
    apply Subtype.ext
    refine Prod.ext (Fin.ext ?_) hb'.symm
    dsimp only
    omega
  right_inv i := by
    ext
    dsimp only
    omega

/-- Non-constant Jacobi parameters on `asymGraph`: vertex potential `b 0 = 1`, `b 1 = -2` and
distinct strictly positive geometric-edge weights `1, 2, 3, 4`. -/
@[expose] noncomputable def asymJacobiParams : GraphJacobiParams asymGraph where
  b := fun (v : Fin 2) ↦ if v = 0 then 1 else -2
  a := SerreGraph.GeomEdge.lift asymGraph (fun e : asymGraph.E ↦ (e.1.val : ℝ) + 1)
    fun e ↦ by rw [asymGraph_rev]
  ha e := by
    obtain ⟨d, rfl⟩ := asymGraph.toGeomEdge_surjective e
    rw [SerreGraph.GeomEdge.lift_toGeomEdge]
    positivity

@[simp] theorem asymJacobiParams_b_zero : asymJacobiParams.b (0 : Fin 2) = 1 := by
  simp [asymJacobiParams]

@[simp] theorem asymJacobiParams_b_one : asymJacobiParams.b (1 : Fin 2) = -2 := by
  simp [asymJacobiParams]

@[simp] theorem asymJacobiParams_a_toGeomEdge (e : asymGraph.E) :
    asymJacobiParams.a (asymGraph.toGeomEdge e) = (e.1.val : ℝ) + 1 :=
  SerreGraph.GeomEdge.lift_toGeomEdge asymGraph _ _ e

/-- `asymGraph` is connected. -/
theorem asymGraph_connected : asymGraph.Connected :=
  asymGraph.nonempty_spanningTree_iff.mp ⟨asymSpanningTree⟩

/-- Vertex `0` of `asymGraph` has outgoing dart degree `5`. -/
theorem asymGraph_deg_zero :
    Fintype.card {e : asymGraph.E // asymGraph.src e = (0 : Fin 2)} = 5 := by
  decide

/-- Vertex `1` of `asymGraph` has outgoing dart degree `3`. -/
theorem asymGraph_deg_one :
    Fintype.card {e : asymGraph.E // asymGraph.src e = (1 : Fin 2)} = 3 := by
  decide

/-- `asymGraph` is leafless (outgoing degrees `5` and `3` are both at least `2`). -/
theorem asymGraph_isLeafless : IsLeafless asymGraph := by
  rw [isLeafless_iff_fintype]
  intro v
  rcases fin_two_cases v with rfl | rfl
  · rw [asymGraph_deg_zero]; omega
  · rw [asymGraph_deg_one]; omega

/-- `asymGraph` is genuinely non-regular (`5 ≠ 3`). -/
theorem asymGraph_not_regular :
    Fintype.card {e : asymGraph.E // asymGraph.src e = (0 : Fin 2)} ≠
      Fintype.card {e : asymGraph.E // asymGraph.src e = (1 : Fin 2)} := by
  rw [asymGraph_deg_zero, asymGraph_deg_one]
  omega

/-- `asymJacobiParams` has non-constant potential and pairwise distinct edge weights. -/
theorem asymJacobiParams_nonconstant :
    asymJacobiParams.b (0 : Fin 2) ≠ asymJacobiParams.b (1 : Fin 2) ∧
      ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ →
        asymJacobiParams.a (asymGraph.toGeomEdge (k₁, true)) ≠
          asymJacobiParams.a (asymGraph.toGeomEdge (k₂, true)) := by
  refine ⟨by norm_num, fun k₁ k₂ hne heq ↦ hne ?_⟩
  simp only [asymJacobiParams_a_toGeomEdge] at heq
  exact Fin.ext (Nat.cast_injective (add_right_cancel heq))

/-- The universal lego cover of `asymGraph` is an infinite Serre tree. -/
theorem isTree_asymUniversalCover :
    (legoCover asymGraph asymSpanningTree asymOrientation
      asymOrientation_isOrientation asymChordEquiv (cayleyPerm 3)).IsTree :=
  isTree_legoCover_cayleyPerm asymGraph asymSpanningTree asymOrientation
    asymOrientation_isOrientation asymChordEquiv

/-- Both random boundary condition convergence (`2 ≤ 3`) and homogeneous tower convergence
apply to `(asymGraph, asymJacobiParams)`. -/
theorem asymLego_convergence_witness :
    (∀ᵐ ω ∂pairingSeqMeasure 3,
      Tendsto (fun r ↦ graphEigenvalueCountingMeasure
          (legoCover asymGraph asymSpanningTree asymOrientation
            asymOrientation_isOrientation asymChordEquiv (pairingPerm (ω r)))
          (asymJacobiParams.pullback
            (legoCoverProj asymGraph asymSpanningTree asymOrientation
              asymOrientation_isOrientation asymChordEquiv (pairingPerm (ω r)))))
        atTop (𝓝 (graphDOSMeasure asymGraph asymSpanningTree asymOrientation
          asymOrientation_isOrientation asymChordEquiv asymJacobiParams))) ∧
    (∃ H : ℕ → Subgroup (FreeGroup (Fin 3)),
      (∀ n, (H n).Normal) ∧ (∀ n, (H n).FiniteIndex) ∧
        Antitone H ∧ ConvergesToInfinity H ∧
        ∀ [∀ n, Fintype (Quotient (QuotientGroup.rightRel (H n)))]
          [∀ n, DecidableEq (Quotient (QuotientGroup.rightRel (H n)))],
          Tendsto (fun n ↦ graphEigenvalueCountingMeasure
              (legoCover asymGraph asymSpanningTree asymOrientation
                asymOrientation_isOrientation asymChordEquiv (cosetPerm (H n)))
              (asymJacobiParams.pullback
                (legoCoverProj asymGraph asymSpanningTree asymOrientation
                  asymOrientation_isOrientation asymChordEquiv (cosetPerm (H n)))))
            atTop (𝓝 (graphDOSMeasure asymGraph asymSpanningTree asymOrientation
              asymOrientation_isOrientation asymChordEquiv asymJacobiParams))) :=
  ⟨tendsto_graphEigenvalueCountingMeasure_ae_pairingSeqMeasure asymGraph asymSpanningTree
      asymOrientation asymOrientation_isOrientation asymChordEquiv (by omega) asymJacobiParams,
    exists_lego_tower_tendsto_graphDOSMeasure asymGraph asymSpanningTree asymOrientation
      asymOrientation_isOrientation asymChordEquiv asymJacobiParams⟩

end AsymmetricGraphBenchmark

section BlockJacobiAndSanovTowerBenchmark

/-- Concrete non-diagonal `2 × 2` block Jacobi parameters on the 2-petal rose (`ℓ = 2, p = 2`):
complex Hermitian diagonal block `b` with `b 0 1 = i` and non-diagonal hopping matrices
`a 0, a 1`. -/
@[expose] def sampleBlockParams : BlockJacobiParams 2 2 where
  b := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1
    | 0, 1 => Complex.I
    | 1, 0 => -Complex.I
    | _, _ => -2
  hb := by
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp
  a k :=
    if k = 0 then
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 2
        | 0, 1 => 1
        | 1, 0 => 0
        | _, _ => 3
    else
      Matrix.of fun i j ↦
        match i.val, j.val with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => -1
        | _, _ => 2

/-- Verification that `sampleBlockParams` has genuinely non-diagonal `b`, `a 0`, and `a 1`. -/
theorem sampleBlockParams_nondiagonal :
    sampleBlockParams.b 0 1 ≠ 0 ∧
      sampleBlockParams.a 0 0 1 ≠ 0 ∧
      sampleBlockParams.a 1 1 0 ≠ 0 := by
  dsimp only [sampleBlockParams]
  simp

/-- The tree density of states `dosMeasure 2 2 sampleBlockParams` is compactly supported on
`[-Γ, Γ]`. -/
theorem sampleBlockDOS_compl_Icc_eq_zero :
    (dosMeasure 2 2 sampleBlockParams : Measure ℝ)
      (Set.Icc (-blockJacobiNormBound sampleBlockParams)
        (blockJacobiNormBound sampleBlockParams))ᶜ = 0 :=
  dosMeasure_compl_Icc_eq_zero sampleBlockParams

/-- Almost-sure weak convergence of random centered boundary conditions for `sampleBlockParams`
(`ℓ = 2`, `p = 2`). -/
theorem sampleBlock_randomBC_ae :
    ∀ᵐ ω ∂pairingSeqMeasure 2,
      Tendsto (fun r ↦ eigenvalueCountingMeasure (pairingPerm (ω r)) sampleBlockParams)
        atTop (𝓝 (dosMeasure 2 2 sampleBlockParams)) :=
  tendsto_eigenvalueCountingMeasure_ae_pairingSeqMeasure (by omega : 2 ≤ 2) sampleBlockParams

/-- Pullback of the `2^n`-congruence subgroup tower `congSubgroup` along Sanov's embedding
`sanovHom : FreeGroup (Fin 2) →* SL(2, ℤ)`. -/
@[expose] def sanovCongSubgroup (n : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  (congSubgroup n).comap sanovHom

instance sanovCongSubgroup_normal (n : ℕ) : (sanovCongSubgroup n).Normal :=
  let _ := congSubgroup_normal n
  inferInstanceAs ((congSubgroup n).comap sanovHom).Normal

instance sanovCongSubgroup_finiteIndex (n : ℕ) : (sanovCongSubgroup n).FiniteIndex :=
  let _ := congSubgroup_finiteIndex n
  inferInstanceAs ((congSubgroup n).comap sanovHom).FiniteIndex

/-- `sanovCongSubgroup` is antitone (decreasing in `n`). -/
theorem sanovCongSubgroup_antitone : Antitone sanovCongSubgroup :=
  comap_antitone sanovHom congSubgroup_antitone

/-- `sanovCongSubgroup` converges to infinity in `FreeGroup (Fin 2)`. -/
theorem sanovCongSubgroup_convergesToInfinity : ConvergesToInfinity sanovCongSubgroup :=
  comap_convergesToInfinity sanovHom sanovHom_injective congSubgroup_convergesToInfinity

/-- Weak convergence of the normalized eigenvalue counting measures along the Sanov congruence
tower `sanovCongSubgroup` for `sampleBlockParams`. -/
theorem sampleBlock_congTower_tendsto :
    Tendsto (fun n ↦ cosetEigenvalueCountingMeasure (sanovCongSubgroup n) sampleBlockParams)
      atTop (𝓝 (dosMeasure 2 2 sampleBlockParams)) :=
  tendsto_cosetEigenvalueCountingMeasure sampleBlockParams
    sanovCongSubgroup_normal sanovCongSubgroup_finiteIndex sanovCongSubgroup_convergesToInfinity

/-- Each step `n + 1 → n` of the `sanovCongSubgroup` tower induces a Serre covering morphism
via `isCovering_cosetCoverIncl` and `congSubgroup_antitone`. -/
theorem isCovering_sanovCongCover_incl (n : ℕ) :
    IsCovering (cosetCoverIncl 2 (comap_antitone sanovHom congSubgroup_antitone (Nat.le_succ n))) :=
  isCovering_cosetCoverIncl 2 (comap_antitone sanovHom congSubgroup_antitone (Nat.le_succ n))

/-- Explicit level `2 → 1` covering-map verification for `cosetCoverIncl` via
`congSubgroup_antitone`. -/
theorem isCovering_sanovCongCover_incl_one :
    IsCovering (cosetCoverIncl 2
      (comap_antitone sanovHom congSubgroup_antitone (by decide : 1 ≤ 2))) :=
  isCovering_cosetCoverIncl 2 (comap_antitone sanovHom congSubgroup_antitone (by decide : 1 ≤ 2))

end BlockJacobiAndSanovTowerBenchmark

end Papers.arxiv_2011_05770
