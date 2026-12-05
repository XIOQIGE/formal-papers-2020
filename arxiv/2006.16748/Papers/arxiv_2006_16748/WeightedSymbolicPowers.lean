module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mousumi Mandal, Dipak Kumar Pradhan,
   "Symbolic powers in weighted oriented graphs", arXiv:2006.16748v1,
   https://arxiv.org/abs/2006.16748. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2006_16748.AssociatedSymbolicPower
public import Papers.arxiv_2006_16748.StrongVertexCover

/-!
# Weighted Symbolic Powers, Strong Cover Intersections, and the Weight-Substitution Homomorphism

This module formalizes the core structural theorems on symbolic and ordinary powers of weighted edge
ideals of oriented graphs from Section 3 of `arXiv:2006.16748v1` under standard Lean axioms.

First, we establish equality between symbolic and ordinary powers $I(D)^{(k)} = I(D)^k$ whenever
the full vertex set forms a strong vertex cover, and deduce the sufficient conditions for partitions
into naturally oriented unicyclic subdigraphs and for orientations of complete graphs admitting a
directed Hamiltonian cycle with non-unit vertex weights.

Second, when every vertex in $V^+(D) = \{x \mid w(x) \neq 1\}$ is a sink of $D$, we prove that the
ideals $I_C$ associated to strong vertex covers are meet-irreducible, their radicals $(C)$ are
minimal primes of $I(D)$, and the $m$-th symbolic power decomposes as
$I(D)^{(m)} = \bigcap_{C} I_C^m$. From this decomposition we derive the quotient-sum membership
criterion $x^\beta \in I(D)^{(m)} \iff \forall C,\; \sum_{x \in C} \lfloor \beta(x) / w(x) \rfloor
\geq m$ and the characterization of minimal monomial generators of $I(D)^{(m)}$ via sink-weighted
exponents.

Third, we construct the injective $R$-algebra endomorphism $\Phi : R[V] \to R[V]$ sending
$X_j \mapsto X_j$ for $j \notin V^+$ and $X_j \mapsto X_j^{w(j)}$ for $j \in V^+$, and prove that
when all elements of $V^+$ are sinks and $G$ is the underlying simple graph of $D$, $\Phi$
transports both ordinary powers and symbolic powers of $I(G)$ onto those of $I(D)$:
$\Phi(I(G)^k) = I(D)^k$ and $\Phi(I(G)^{(k)}) = I(D)^{(k)}$.

## Main declarations

- `symbolicPower_weightedEdgeIdeal_eq_pow_of_isStrongVertexCover_univ`,
  `symbolicPower_weightedEdgeIdeal_eq_pow_of_naturallyOrientedUnicyclic_partition`,
  `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle`,
  `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_fin_directedCycle`:
  equality $I(D)^{(k)} = I(D)^k$ from full-vertex-set strong covers, naturally oriented unicyclic
  partitions, and Hamiltonian-cycle tournaments with non-unit weights.
- `infIrred_strongCoverIdeal`,
  `isStrongVertexCover_iff_isMinimalVertexCoverD_of_sinks`,
  `isStrongVertexCover_iff_isMinimalVertexCover_of_sinks`,
  `coordVarIdeal_mem_minimalPrimes_weightedEdgeIdeal_of_sinks`,
  `symbolicPower_weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal_pow_of_sinks`,
  `symbolicPower_weightedEdgeIdeal_eq_iInf_strongCoverIdeal_pow_of_sinks`,
  `symbolicPower_weightedEdgeIdeal_eq_iInf_span_pow_of_sinks`:
  meet-irreducibility (`InfIrred`) of $I_C$, minimal-prime property of $(C)$, and intersection
  formula $I(D)^{(m)} = \bigcap_C I_C^m$ when $V^+(D)$ consists of sinks.
- `sinkWeightedExponent`,
  `monomial_sinkWeightedExponent_eq_prod`,
  `monomial_mem_strongCoverIdeal_pow_iff_of_sinks`,
  `monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks`,
  `mem_minimalMonomialExponents_symbolicPower_weightedEdgeIdeal_iff_of_sinks`,
  `exists_eq_sinkWeightedExponent_of_mem_minimalMonomialExponents_symbolicPower_of_sinks`:
  sink-weighted exponent scaling, quotient-sum membership in $I_C^m$ and $I(D)^{(m)}$, and explicit
  form of minimal monomial generators of $I(D)^{(m)}$.
- `weightSubstitutionAlgHom`,
  `weightSubstitutionAlgHom_monomial`,
  `weightSubstitutionAlgHom_injective`,
  `map_weightSubstitutionAlgHom_coordVarIdeal_of_sinks`,
  `map_weightSubstitutionAlgHom_edgeIdeal`,
  `map_weightSubstitutionAlgHom_edgeIdeal_pow`,
  `map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal`:
  the injective weight-substitution algebra endomorphism $\Phi$ and its transport of ordinary and
  symbolic powers from $I(G)$ to $I(D)$.

## Source correspondence

Corresponds to Section 3 (lines 308–379) of `main.tex`
(`arXiv:2006.16748v1`):

- `\label{sym.lemma.1}` (`main.tex` line 311):
  `symbolicPower_weightedEdgeIdeal_eq_pow_of_isStrongVertexCover_univ`.
- `\label{unicycle}` (`main.tex` line 318):
  `symbolicPower_weightedEdgeIdeal_eq_pow_of_naturallyOrientedUnicyclic_partition`.
- `\label{tournament}` (`main.tex` line 326):
  `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle`,
  `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_fin_directedCycle`.
- `\label{sym.lemma.2}` (`main.tex` line 335):
  `infIrred_strongCoverIdeal`,
  `coordVarIdeal_mem_minimalPrimes_weightedEdgeIdeal_of_sinks`,
  `symbolicPower_weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal_pow_of_sinks`,
  `symbolicPower_weightedEdgeIdeal_eq_iInf_strongCoverIdeal_pow_of_sinks`,
  `symbolicPower_weightedEdgeIdeal_eq_iInf_span_pow_of_sinks`.
- `\label{sym.cor.1}` (`main.tex` line 345):
  `sinkWeightedExponent`, `monomial_sinkWeightedExponent_eq_prod`,
  `monomial_mem_strongCoverIdeal_pow_iff_of_sinks`,
  `monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks`,
  `mem_minimalMonomialExponents_symbolicPower_weightedEdgeIdeal_iff_of_sinks`,
  `exists_eq_sinkWeightedExponent_of_mem_minimalMonomialExponents_symbolicPower_of_sinks`.
- `\label{phi}` (`main.tex` line 358):
  `weightSubstitutionAlgHom`, `weightSubstitutionAlgHom_def`,
  `weightSubstitutionAlgHom_X_of_notMem`, `weightSubstitutionAlgHom_X_of_mem`,
  `weightSubstitutionAlgHom_X`, `weightSubstitutionAlgHom_monomial`,
  `weightSubstitutionAlgHom_injective`.
- `\label{sym.theorem.1}` (`main.tex` line 366):
  `map_weightSubstitutionAlgHom_coordVarIdeal_of_sinks`,
  `map_weightSubstitutionAlgHom_edgeIdeal_toSimpleGraphInclusive`,
  `map_weightSubstitutionAlgHom_edgeIdeal`,
  `map_weightSubstitutionAlgHom_edgeIdeal_pow_toSimpleGraphInclusive`,
  `map_weightSubstitutionAlgHom_edgeIdeal_pow`,
  `map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal_toSimpleGraphInclusive`,
  `map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal`.
-/

@[expose] public section

namespace Papers.arxiv_2006_16748

/-! ### 1. Symbolic and ordinary power equality via full-vertex-set strong covers -/

section FullStrongCover

/-- Over a field `K` and a finite loopless digraph `D` with positive vertex weights `1 ≤ w x`, if
the full vertex set `Set.univ` is a strong vertex cover of `(D, w)`, then every symbolic power of
`weightedEdgeIdeal K D w` coincides with its ordinary power. -/
theorem symbolicPower_weightedEdgeIdeal_eq_pow_of_isStrongVertexCover_univ {V K : Type*}
    [Field K] [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (huniv : IsStrongVertexCover D w Set.univ) (k : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ k := by
  have hass : MvPolynomial.idealOfVars V K ∈
      (MvPolynomial.weightedEdgeIdeal K D w).associatedPrimes := by
    rw [← MvPolynomial.coordVarIdeal_univ K,
      mem_associatedPrimes_weightedEdgeIdeal_iff K hD hw]
    exact ⟨Set.univ, huniv, rfl⟩
  exact symbolicPower_eq_pow_of_idealOfVars_mem_associatedPrimes
    (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal K D w) hass k

/-- If the vertex set `V` of a finite loopless digraph `D` with positive weights `1 ≤ w x` is
partitioned into finite subsets `V_part i` (`i ∈ t`) equipped with naturally oriented unicyclic
subdigraphs `D_part i ≤ D.induce (V_part i)` such that every vertex of degree strictly greater than
`1` in `D_part i` has weight different from `1`, then all symbolic and ordinary powers of
`weightedEdgeIdeal K D w` coincide. -/
theorem symbolicPower_weightedEdgeIdeal_eq_pow_of_naturallyOrientedUnicyclic_partition
    {V K ι : Type*} [Field K] [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) {t : Finset ι} {V_part : ι → Set V} [∀ i, Fintype (V_part i)]
    {D_part : ∀ i, Digraph (V_part i)}
    (hpart : (t : Set ι).PairwiseDisjoint V_part ∧ ⋃ i ∈ t, V_part i = Set.univ)
    (hle : ∀ i ∈ t, D_part i ≤ D.induce (V_part i))
    (huni : ∀ i ∈ t, IsNaturallyOrientedUnicyclic (D_part i))
    (hw_deg : ∀ i ∈ t, ∀ x : V_part i, 1 < degreeD (D_part i) x → w x.1 ≠ 1) (k : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ k :=
  symbolicPower_weightedEdgeIdeal_eq_pow_of_isStrongVertexCover_univ hD hw
    (isStrongVertexCover_univ_of_naturallyOrientedUnicyclic_partition hpart hle huni hw_deg) k

private lemma zmod_two_ne_zero_of_three_le {m : ℕ} (hm : 3 ≤ m) : (2 : ZMod m) ≠ 0 := fun h2 ↦ by
  have hle := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 m).mp (by exact_mod_cast h2))
  omega

/-- If `D` is an orientation of the complete graph `⊤ : SimpleGraph V` admitting a directed
Hamiltonian cycle `c : ZMod m ≃ V` (`3 ≤ m`) and every vertex has positive weight different from
`1`, then `symbolicPower (weightedEdgeIdeal K D w) k = (weightedEdgeIdeal K D w) ^ k` for every
`k : ℕ`. -/
theorem symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle {V K : Type*} [Field K]
    {D : Digraph V} (hD : D.IsOrientationOf (⊤ : SimpleGraph V)) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hw_ne : ∀ x, w x ≠ 1) {m : ℕ} (hm : 3 ≤ m) (c : ZMod m ≃ V)
    (hc : ∀ i : ZMod m, D.Adj (c i) (c (i + 1))) (k : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ k := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : Fintype V := Fintype.ofEquiv (ZMod m) c
  let V_part : Unit → Set V := fun _ ↦ Set.univ
  let c' : ZMod m ≃ (V_part ()) := c.trans (Equiv.Set.univ V).symm
  let D₁ : Digraph (V_part ()) := ⟨fun x y ↦ c'.symm y = c'.symm x + 1⟩
  have hD₁_or : D₁.IsOriented := by
    intro x y hxy hyx
    have hsum : c'.symm x = c'.symm x + 2 := by
      calc
        c'.symm x = c'.symm y + 1 := hyx
        _ = (c'.symm x + 1) + 1 := by rw [hxy]
        _ = c'.symm x + 2 := by ring
    have hzero : (2 : ZMod m) = 0 := by
      have hsub := congrArg (fun z : ZMod m ↦ z - c'.symm x) hsum
      ring_nf at hsub
      exact hsub.symm
    exact zmod_two_ne_zero_of_three_le hm hzero
  have hD₁_le : D₁ ≤ D.induce (V_part ()) := by
    intro x y hxy
    rw [Digraph.induce_adj]
    have hx : x.1 = c (c'.symm x) := (c.apply_symm_apply x.1).symm
    have hy : y.1 = c (c'.symm x + 1) := by
      rw [← hxy]
      exact (c.apply_symm_apply y.1).symm
    rw [hx, hy]
    exact hc (c'.symm x)
  have hD₁_graph : D₁.toSimpleGraphInclusive =
      SimpleGraph.fromRel (fun x y ↦ c'.symm y = c'.symm x + 1 ∨ c'.symm x = c'.symm y + 1) := by
    ext x y
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D₁]
    tauto
  have hD₁_uni : IsNaturallyOrientedUnicyclic D₁ :=
    isNaturallyOrientedUnicyclic_of_directedCycle hD₁_or hm c' hD₁_graph (fun i ↦ by simp [D₁])
  have hpart : (({()} : Finset Unit) : Set Unit).PairwiseDisjoint V_part ∧
      ⋃ i ∈ ({()} : Finset Unit), V_part i = Set.univ := by
    refine ⟨?_, ?_⟩
    · rw [Finset.coe_singleton]
      exact Set.pairwiseDisjoint_singleton () V_part
    · ext v
      simp [V_part]
  exact symbolicPower_weightedEdgeIdeal_eq_pow_of_naturallyOrientedUnicyclic_partition
    hD.isLoopless hw hpart (D_part := fun _ ↦ D₁) (by simp [hD₁_le])
    (fun i hi ↦ Finset.mem_singleton.mp hi ▸ hD₁_uni) (by simp [hw_ne]) k

/-- Specialization of `symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle` to
`Fin n` (`3 ≤ n`) with the standard cyclic Hamiltonian cycle `0 → 1 → ⋯ → n - 1 → 0`. -/
theorem symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_fin_directedCycle {K : Type*}
    [Field K] {n : ℕ} (hn : 3 ≤ n) {D : Digraph (Fin n)}
    (hD : D.IsOrientationOf (⊤ : SimpleGraph (Fin n))) {w : Fin n → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hw_ne : ∀ x, w x ≠ 1)
    (hc : ∀ i : Fin n, D.Adj i ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) (k : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k =
      (MvPolynomial.weightedEdgeIdeal K D w) ^ k := by
  let _ : NeZero n := ⟨by omega⟩
  let c : ZMod n ≃ Fin n :=
    { toFun := fun z ↦ ⟨z.val, z.val_lt⟩
      invFun := fun i ↦ (i.val : ZMod n)
      left_inv := fun z ↦ ZMod.natCast_zmod_val z
      right_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt) }
  refine symbolicPower_weightedEdgeIdeal_eq_pow_of_complete_directedCycle hD hw hw_ne hn c
    (fun z ↦ ?_) k
  have hstep : c (z + 1) = ⟨((c z).val + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
    ext
    change (z + 1).val = (z.val + 1) % n
    have hz : z + 1 = ((z.val + 1 : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [hz, ZMod.val_natCast]
  rw [hstep]
  exact hc (c z)

end FullStrongCover

/-! ### 2. Symbolic powers and minimal primes when nontrivial-weight vertices are sinks -/

section SinksSymbolicDecomposition

/-- Over an integral domain `R` and a finite vertex set `V` with positive weights `1 ≤ w x`, every
strong cover ideal `strongCoverIdeal R D w C` is meet-irreducible (`InfIrred`) in the lattice of
ideals of `MvPolynomial V R`. -/
theorem infIrred_strongCoverIdeal (R : Type*) [CommRing R] [IsDomain R] {V : Type*}
    [Finite V] (D : Digraph V) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) (C : Set V) :
    InfIrred (strongCoverIdeal R D w C) := by
  cases nonempty_fintype V
  rw [strongCoverIdeal_eq_purePowerIdeal R D hw C]
  exact infIrred_purePowerIdeal R (strongCoverExponent D w C)

/-- On a loopless digraph `D` whose nontrivial-weight vertices are all sinks, strong vertex covers
of `(D, w)` coincide with minimal vertex covers of `D`. -/
theorem isStrongVertexCover_iff_isMinimalVertexCoverD_of_sinks {V : Type*} {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ} (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    {C : Set V} :
    IsStrongVertexCover D w C ↔ IsMinimalVertexCoverD D C :=
  ⟨fun hC ↦ hasMinimalStrongProperty_iff.mp (hasMinimalStrongProperty_of_sinks hD hsink) hC,
    fun hC ↦ hC.isStrongVertexCover hD⟩

/-- On a loopless digraph `D` whose nontrivial-weight vertices are all sinks, strong vertex covers
of `(D, w)` coincide with minimal vertex covers of `D.toSimpleGraphInclusive`. -/
theorem isStrongVertexCover_iff_isMinimalVertexCover_toSimpleGraphInclusive_of_sinks {V : Type*}
    {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {C : Set V} :
    IsStrongVertexCover D w C ↔ D.toSimpleGraphInclusive.IsMinimalVertexCover C :=
  (isStrongVertexCover_iff_isMinimalVertexCoverD_of_sinks hD hsink).trans
    (isMinimalVertexCoverD_iff_isMinimalVertexCover hD)

/-- When `D` is an orientation of `G` and all nontrivial-weight vertices are sinks of `D`, strong
vertex covers of `(D, w)` coincide with minimal vertex covers of `G`. -/
theorem isStrongVertexCover_iff_isMinimalVertexCover_of_sinks {V : Type*} {D : Digraph V}
    {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {C : Set V} :
    IsStrongVertexCover D w C ↔ G.IsMinimalVertexCover C := by
  rw [← hDG.toSimpleGraphInclusive_eq]
  exact isStrongVertexCover_iff_isMinimalVertexCover_toSimpleGraphInclusive_of_sinks
    hDG.isLoopless hsink

private lemma strongCoverExponent_incomparable_of_sinks {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) :
    ∀ C₁ ∈ strongVertexCoversFinset D w, ∀ C₂ ∈ strongVertexCoversFinset D w, C₁ ≠ C₂ →
      ¬ (((strongCoverExponent D w (C₁ : Set V)).support : Set V) ⊆
          ((strongCoverExponent D w (C₂ : Set V)).support : Set V)) := by
  intro C₁ hC₁ C₂ hC₂ hne hsub
  rw [support_strongCoverExponent D hw (C₁ : Set V),
    support_strongCoverExponent D hw (C₂ : Set V)] at hsub
  have hmin₁ : IsMinimalVertexCoverD D (C₁ : Set V) :=
    (isStrongVertexCover_iff_isMinimalVertexCoverD_of_sinks hD hsink).mp
      (mem_strongVertexCoversFinset_iff.mp hC₁)
  have hmin₂ : IsMinimalVertexCoverD D (C₂ : Set V) :=
    (isStrongVertexCover_iff_isMinimalVertexCoverD_of_sinks hD hsink).mp
      (mem_strongVertexCoversFinset_iff.mp hC₂)
  have heq : (C₁ : Set V) = (C₂ : Set V) :=
    Set.Subset.antisymm hsub ((isMinimalVertexCoverD_iff.mp hmin₂).2 hmin₁.isVertexCoverD hsub)
  exact hne (Finset.coe_inj.mp heq)

/-- Over a field `K` on a finite loopless digraph `D` with positive weights `1 ≤ w x` whose
nontrivial-weight vertices are sinks, the coordinate prime ideal `coordVarIdeal K C` of every
strong vertex cover `C` is a minimal prime of `weightedEdgeIdeal K D w`. -/
theorem coordVarIdeal_mem_minimalPrimes_weightedEdgeIdeal_of_sinks {V K : Type*} [Field K]
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {C : Set V}
    (hC : IsStrongVertexCover D w C) :
    MvPolynomial.coordVarIdeal K C ∈ (MvPolynomial.weightedEdgeIdeal K D w).minimalPrimes := by
  cases nonempty_fintype V
  let C₀ : Finset V := C.toFinite.toFinset
  have hC₀_coe : (C₀ : Set V) = C := Set.Finite.coe_toFinset _
  have hC₀_mem : C₀ ∈ strongVertexCoversFinset D w :=
    mem_strongVertexCoversFinset_iff.mpr (hC₀_coe.symm ▸ hC)
  have hincomp := strongCoverExponent_incomparable_of_sinks hD hw hsink
  have hmin := mem_minimalPrimes_finset_inf_purePowerIdeal (K := K) hincomp hC₀_mem
  have hedge : MvPolynomial.weightedEdgeIdeal K D w =
      (strongVertexCoversFinset D w).inf
        (fun S ↦ MvPolynomial.purePowerIdeal K (strongCoverExponent D w (S : Set V))) := by
    rw [weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal K hD hw]
    exact Finset.inf_congr rfl fun S _ ↦ strongCoverIdeal_eq_purePowerIdeal K D hw (S : Set V)
  rwa [support_strongCoverExponent D hw (C₀ : Set V), hC₀_coe, ← hedge] at hmin

/-- Finite-intersection (`Finset.inf`) symbolic power decomposition of `weightedEdgeIdeal K D w`
when all nontrivial-weight vertices are sinks: for every `m : ℕ`,
`symbolicPower (weightedEdgeIdeal K D w) m` is the intersection over `strongVertexCoversFinset D w`
of `(strongCoverIdeal K D w C) ^ m`. -/
theorem symbolicPower_weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal_pow_of_sinks {V K : Type*}
    [Field K] [Fintype V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (m : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) m =
      (strongVertexCoversFinset D w).inf
        (fun C ↦ (strongCoverIdeal K D w (C : Set V)) ^ m) := by
  have hincomp := strongCoverExponent_incomparable_of_sinks hD hw hsink
  have hedge : MvPolynomial.weightedEdgeIdeal K D w =
      (strongVertexCoversFinset D w).inf
        (fun C ↦ MvPolynomial.purePowerIdeal K (strongCoverExponent D w (C : Set V))) := by
    rw [weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal K hD hw]
    exact Finset.inf_congr rfl fun C _ ↦ strongCoverIdeal_eq_purePowerIdeal K D hw (C : Set V)
  rw [hedge, symbolicPower_eq_finset_inf_purePowerIdeal_pow hincomp m]
  exact Finset.inf_congr rfl fun C _ ↦
    congrArg (· ^ m) (strongCoverIdeal_eq_purePowerIdeal K D hw (C : Set V)).symm

/-- Indexed-infimum (`⨅`) symbolic power decomposition of `weightedEdgeIdeal K D w` over all strong
vertex covers when every nontrivial-weight vertex is a sink of `D`. -/
theorem symbolicPower_weightedEdgeIdeal_eq_iInf_strongCoverIdeal_pow_of_sinks {V K : Type*}
    [Field K] [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (m : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) m =
      ⨅ C ∈ {C : Set V | IsStrongVertexCover D w C}, (strongCoverIdeal K D w C) ^ m := by
  cases nonempty_fintype V
  rw [symbolicPower_weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal_pow_of_sinks hD hw hsink m,
    Finset.inf_eq_iInf]
  refine le_antisymm
    (le_iInf₂ fun C hC ↦ by
      have hmem : C.toFinite.toFinset ∈ strongVertexCoversFinset D w :=
        mem_strongVertexCoversFinset_iff.mpr (by simpa [Set.Finite.coe_toFinset] using hC)
      exact (iInf₂_le C.toFinite.toFinset hmem).trans_eq (by rw [Set.Finite.coe_toFinset]))
    (le_iInf₂ fun C hC ↦ iInf₂_le (C : Set V) (mem_strongVertexCoversFinset_iff.mp hC))

/-- Explicit generator-span form of
`symbolicPower_weightedEdgeIdeal_eq_iInf_strongCoverIdeal_pow_of_sinks`, expressing each component
`strongCoverIdeal K D w C` directly via `C \ nonTrivialVertices w` and `C ∩ nonTrivialVertices w`.
-/
theorem symbolicPower_weightedEdgeIdeal_eq_iInf_span_pow_of_sinks {V K : Type*} [Field K]
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (m : ℕ) :
    symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) m =
      ⨅ C ∈ {C : Set V | IsStrongVertexCover D w C},
        (Ideal.span ((MvPolynomial.X '' (C \ nonTrivialVertices w)) ∪
          {p : MvPolynomial V K |
            ∃ x ∈ C ∩ nonTrivialVertices w, p = MvPolynomial.X x ^ w x})) ^ m := by
  rw [symbolicPower_weightedEdgeIdeal_eq_iInf_strongCoverIdeal_pow_of_sinks hD hw hsink m]
  exact iInf_congr fun C ↦ iInf_congr fun hC ↦
    congrArg (· ^ m) (strongCoverIdeal_eq_of_sinks K hsink hC)

end SinksSymbolicDecomposition

/-! ### 3. Sink-weighted exponents and minimal monomial generators of symbolic powers -/

section SinkWeightedExponents

/-- Coordinatewise exponent scaling sending `x ↦ a x * w x` on `nonTrivialVertices w` and
`x ↦ a x` outside `nonTrivialVertices w`. -/
noncomputable def sinkWeightedExponent {V : Type*} (w : V → ℕ) (a : V →₀ ℕ) : V →₀ ℕ :=
  Finsupp.onFinset a.support
    (fun x ↦ @ite ℕ (x ∈ nonTrivialVertices w) (Classical.propDecidable _) (a x * w x) (a x))
    (fun x hx ↦ Finsupp.mem_support_iff.mpr fun ha0 ↦ hx (by
      split_ifs <;> simp [ha0]))

/-- Definitional unfolding of `sinkWeightedExponent`. -/
lemma sinkWeightedExponent_def {V : Type*} (w : V → ℕ) (a : V →₀ ℕ) :
    sinkWeightedExponent w a =
      Finsupp.onFinset a.support
        (fun x ↦ @ite ℕ (x ∈ nonTrivialVertices w) (Classical.propDecidable _) (a x * w x) (a x))
        (fun x hx ↦ Finsupp.mem_support_iff.mpr fun ha0 ↦ hx (by
          split_ifs <;> simp [ha0])) :=
  rfl

/-- Coordinatewise evaluation of `sinkWeightedExponent w a` at `x : V`. -/
@[simp, grind =]
theorem sinkWeightedExponent_apply {V : Type*} (w : V → ℕ) (a : V →₀ ℕ) (x : V) :
    sinkWeightedExponent w a x =
      @ite ℕ (x ∈ nonTrivialVertices w) (Classical.propDecidable _) (a x * w x) (a x) :=
  rfl

/-- On `x ∈ nonTrivialVertices w`, `sinkWeightedExponent w a x = a x * w x`. -/
theorem sinkWeightedExponent_apply_of_mem {V : Type*} {w : V → ℕ} (a : V →₀ ℕ) {x : V}
    (hx : x ∈ nonTrivialVertices w) :
    sinkWeightedExponent w a x = a x * w x := by
  rw [sinkWeightedExponent_apply, ite_eq_left hx]

/-- On `x ∉ nonTrivialVertices w`, `sinkWeightedExponent w a x = a x`. -/
theorem sinkWeightedExponent_apply_of_notMem {V : Type*} {w : V → ℕ} (a : V →₀ ℕ) {x : V}
    (hx : x ∉ nonTrivialVertices w) :
    sinkWeightedExponent w a x = a x := by
  rw [sinkWeightedExponent_apply, ite_eq_right hx]

/-- Uniform coordinatewise formula `sinkWeightedExponent w a x = a x * w x` (since
`x ∉ nonTrivialVertices w` implies `w x = 1`). -/
theorem sinkWeightedExponent_apply_eq_mul {V : Type*} (w : V → ℕ) (a : V →₀ ℕ) (x : V) :
    sinkWeightedExponent w a x = a x * w x := by
  by_cases hx : x ∈ nonTrivialVertices w
  · exact sinkWeightedExponent_apply_of_mem a hx
  · rw [sinkWeightedExponent_apply_of_notMem a hx]
    have hw1 : w x = 1 := not_not.mp (mt mem_nonTrivialVertices_iff.mpr hx)
    rw [hw1, mul_one]

/-- `sinkWeightedExponent w` preserves `0`. -/
@[simp, grind =]
theorem sinkWeightedExponent_zero {V : Type*} (w : V → ℕ) :
    sinkWeightedExponent w (0 : V →₀ ℕ) = 0 := by
  ext x
  simp

/-- `sinkWeightedExponent w` is additive in the exponent tuple. -/
@[simp, grind =]
theorem sinkWeightedExponent_add {V : Type*} (w : V → ℕ) (a b : V →₀ ℕ) :
    sinkWeightedExponent w (a + b) = sinkWeightedExponent w a + sinkWeightedExponent w b := by
  ext x
  simp only [Finsupp.add_apply, sinkWeightedExponent_apply_eq_mul, add_mul]

/-- Action of `sinkWeightedExponent w` on a single-coordinate exponent `Finsupp.single x k`. -/
@[simp, grind =]
theorem sinkWeightedExponent_single {V : Type*} (w : V → ℕ) (x : V) (k : ℕ) :
    sinkWeightedExponent w (Finsupp.single x k) = Finsupp.single x (k * w x) := by
  classical
  ext y
  rw [sinkWeightedExponent_apply_eq_mul]
  simp only [Finsupp.single_apply]
  split_ifs with hxy
  · subst hxy; rfl
  · exact zero_mul (w y)

/-- Under positive vertex weights `1 ≤ w x`, `sinkWeightedExponent w` is injective. -/
theorem sinkWeightedExponent_injective {V : Type*} {w : V → ℕ} (hw : ∀ x, 1 ≤ w x) :
    Function.Injective (sinkWeightedExponent w) := by
  intro a b hab
  ext x
  have hx := congrArg (· x) hab
  simp only [sinkWeightedExponent_apply_eq_mul] at hx
  exact Nat.eq_of_mul_eq_mul_right (hw x) hx

private lemma support_sinkWeightedExponent_subset {V : Type*} (w : V → ℕ) (a : V →₀ ℕ) :
    (sinkWeightedExponent w a).support ⊆ a.support := by
  intro x hx
  rw [Finsupp.mem_support_iff, sinkWeightedExponent_apply_eq_mul] at hx
  exact Finsupp.mem_support_iff.mpr fun ha0 ↦ hx (by rw [ha0, zero_mul])

/-- Factorization of the monic monomial `monomial (sinkWeightedExponent w a) 1` on a finite vertex
set `V` into variables outside `nonTrivialVertices w` and pure powers `X x ^ w x` on
`nonTrivialVertices w`. -/
theorem monomial_sinkWeightedExponent_eq_prod {V R : Type*} [Fintype V] [CommSemiring R]
    (w : V → ℕ) (a : V →₀ ℕ) [DecidablePred (· ∈ nonTrivialVertices w)] :
    MvPolynomial.monomial (sinkWeightedExponent w a) (1 : R) =
      (∏ x ∈ Finset.univ.filter (fun x ↦ x ∉ nonTrivialVertices w), MvPolynomial.X x ^ a x) *
        (∏ x ∈ Finset.univ.filter (fun x ↦ x ∈ nonTrivialVertices w),
          (MvPolynomial.X x ^ w x) ^ a x) := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  have hsplit := Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ nonTrivialVertices w)
    (fun x : V ↦ (MvPolynomial.X x : MvPolynomial V R) ^ sinkWeightedExponent w a x)
  rw [← hsplit, mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [sinkWeightedExponent_apply_of_notMem a (Finset.mem_filter.mp hx).2]
  · refine Finset.prod_congr rfl fun x hx ↦ ?_
    rw [sinkWeightedExponent_apply_of_mem a (Finset.mem_filter.mp hx).2, mul_comm, pow_mul]

private lemma strongCoverExponent_apply_of_sinks {V : Type*} [Fintype V] {D : Digraph V}
    {w : V → ℕ} (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {C : Set V} {x : V}
    (hx : x ∈ C) :
    strongCoverExponent D w C x = w x := by
  rcases mem_coverLayer1_or_mem_coverLayer2_union_coverLayer3 hx with hx1 | hx23
  · rw [strongCoverExponent_apply_of_mem_coverLayer1 hx1]
    have hnotw : x ∉ nonTrivialVertices w :=
      (coverLayer1_subset_sdiff_nonTrivialVertices_of_sinks hsink C hx1).2
    exact (not_not.mp (mt mem_nonTrivialVertices_iff.mpr hnotw)).symm
  · exact strongCoverExponent_apply_of_mem_coverLayer2_union_coverLayer3 hx23

private lemma monomial_mem_purePowerIdeal_pow_iff {V R : Type*} [CommSemiring R] [Nontrivial R]
    {a : V →₀ ℕ} {m : ℕ} {β : V →₀ ℕ} :
    MvPolynomial.monomial β (1 : R) ∈ (MvPolynomial.purePowerIdeal R a) ^ m ↔
      m ≤ ∑ x ∈ a.support, β x / a x := by
  classical
  have hmon : MvPolynomial.IsMonomialIdeal (MvPolynomial.purePowerIdeal R a) :=
    MvPolynomial.isMonomialIdeal_purePowerIdeal R a
  constructor
  · intro hmem
    obtain ⟨f, hf, hle⟩ :=
      hmon.mem_monomialUpperSet_pow_iff.mp (MvPolynomial.mem_monomialUpperSet_iff.mpr hmem)
    have hex (j : Fin m) : ∃ x ∈ a.support, a x ≤ f j x :=
      MvPolynomial.mem_monomialUpperSet_purePowerIdeal_iff.mp (hf j)
    choose v hv_supp hv_le using hex
    have hcard : m = ∑ x ∈ a.support, (Finset.univ.filter (fun j : Fin m ↦ v j = x)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := v) (s := (Finset.univ : Finset (Fin m))) (t := a.support)
        (fun j _ ↦ hv_supp j)
      simpa using hfib
    rw [hcard]
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have hpos : 0 < a x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
    rw [Nat.le_div_iff_mul_le hpos]
    calc
      (Finset.univ.filter (fun j : Fin m ↦ v j = x)).card * a x
        = ∑ _ ∈ Finset.univ.filter (fun j : Fin m ↦ v j = x), a x := by simp
      _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ v j = x), f j x :=
          Finset.sum_le_sum fun j hj ↦ by
            have hjx : v j = x := (Finset.mem_filter.mp hj).2
            exact hjx ▸ hv_le j
      _ ≤ ∑ j : Fin m, f j x :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = (∑ j : Fin m, f j) x :=
          (map_sum (Finsupp.lapply x : (V →₀ ℕ) →ₗ[ℕ] ℕ) f Finset.univ).symm
      _ ≤ β x := hle x
  · intro hsum
    let q : V →₀ ℕ := a.support.sum fun x ↦ Finsupp.single x (β x / a x)
    have hq_apply (x : V) : q x = if x ∈ a.support then β x / a x else 0 := by
      rw [Finset.sum_apply']
      split_ifs with hx
      · rw [Finset.sum_eq_single x]
        · simp
        · intro u _ hux; exact Finsupp.single_eq_of_ne hux.symm
        · exact fun hnot ↦ False.elim (hnot hx)
      · exact Finset.sum_eq_zero fun u hu ↦ Finsupp.single_eq_of_ne (fun hxu ↦ hx (hxu ▸ hu))
    have hq_deg : m ≤ q.degree := by
      have hdeg_eq : q.degree = ∑ x ∈ a.support, β x / a x := by
        rw [map_sum Finsupp.degree _ a.support]
        exact Finset.sum_congr rfl fun x _ ↦ Finsupp.degree_single x (β x / a x)
      rwa [hdeg_eq]
    obtain ⟨c, hc_le, hc_deg⟩ := Finsupp.exists_le_degree_eq q m hq_deg
    have hc_supp : (c.support : Set V) ⊆ (a.support : Set V) := by
      intro x hx
      by_contra hnot
      have hnot' : x ∉ a.support := Finset.mem_coe.not.mp hnot
      have hcx := hc_le x
      rw [hq_apply, ite_eq_right hnot'] at hcx
      exact Finsupp.mem_support_iff.mp hx (Nat.le_zero.mp hcx)
    let scale : (V →₀ ℕ) →+ (V →₀ ℕ) :=
      Finsupp.liftAddHom fun x ↦
        { toFun := fun k ↦ Finsupp.single x (k * a x)
          map_zero' := by simp
          map_add' := fun k₁ k₂ ↦ by rw [add_mul, Finsupp.single_add] }
    have hscale_apply (u : V →₀ ℕ) (x : V) : scale u x = u x * a x := by
      induction u using Finsupp.induction with
      | zero => simp
      | single_add y k w _ _ ih =>
        rw [map_add, Finsupp.add_apply, ih, Finsupp.add_apply, add_mul,
          Finsupp.liftAddHom_apply_single]
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.single_apply]
        split_ifs with hyx
        · subst hyx; rfl
        · rw [zero_mul]
    have hmem_scale : ∀ u : V →₀ ℕ, (u.support : Set V) ⊆ (a.support : Set V) →
        MvPolynomial.monomial (scale u) (1 : R) ∈ (MvPolynomial.purePowerIdeal R a) ^ u.degree := by
      intro u
      induction u using Finsupp.induction with
      | zero => simp
      | single_add x k w hxw hk ih =>
        intro hu_sub
        have hx_supp : x ∈ a.support := hu_sub (by simp [hk])
        have hw_sub : (w.support : Set V) ⊆ (a.support : Set V) := fun y hy ↦ hu_sub (by
          rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]
          have hyw : w y ≠ 0 := Finsupp.mem_support_iff.mp hy
          omega)
        have hsingle : scale (Finsupp.single x k) = Finsupp.single x (k * a x) :=
          Finsupp.liftAddHom_apply_single _ x k
        rw [map_add, map_add, hsingle, Finsupp.degree_single, pow_add,
          add_comm (Finsupp.single x (k * a x)) (scale w), MvPolynomial.monomial_add_single,
          mul_comm (MvPolynomial.purePowerIdeal R a ^ k)]
        refine Ideal.mul_mem_mul (ih hw_sub) ?_
        have hX_pow : (MvPolynomial.X x : MvPolynomial V R) ^ (k * a x) =
            (MvPolynomial.X x ^ a x) ^ k := by
          rw [mul_comm, pow_mul]
        rw [hX_pow]
        refine Ideal.pow_mem_pow ?_ k
        rw [MvPolynomial.purePowerIdeal_def]
        exact Ideal.subset_span ⟨x, hx_supp, rfl⟩
    have hscale_le : scale c ≤ β := fun x ↦ by
      rw [hscale_apply]
      by_cases hx : x ∈ a.support
      · have hcx := hc_le x
        rw [hq_apply, ite_eq_left hx] at hcx
        exact (Nat.mul_le_mul_right (a x) hcx).trans (Nat.div_mul_le_self (β x) (a x))
      · have hcx := hc_le x
        rw [hq_apply, ite_eq_right hx] at hcx
        rw [Nat.le_zero.mp hcx, zero_mul]
        exact Nat.zero_le _
    exact MvPolynomial.monomial_one_mem_of_le hscale_le (hc_deg ▸ hmem_scale c hc_supp)

/-- Quotient-sum membership criterion for powers of `strongCoverIdeal` when all nontrivial-weight
vertices are sinks: `monomial β 1 ∈ (strongCoverIdeal R D w C) ^ m` if and only if
`m ≤ ∑ x ∈ C, β x / w x`. -/
theorem monomial_mem_strongCoverIdeal_pow_iff_of_sinks {V R : Type*} [CommSemiring R]
    [Nontrivial R] [Finite V] {D : Digraph V} {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {C : Finset V} {m : ℕ} {β : V →₀ ℕ} :
    MvPolynomial.monomial β (1 : R) ∈ (strongCoverIdeal R D w (C : Set V)) ^ m ↔
      m ≤ ∑ x ∈ C, β x / w x := by
  cases nonempty_fintype V
  rw [strongCoverIdeal_eq_purePowerIdeal R D hw (C : Set V), monomial_mem_purePowerIdeal_pow_iff]
  have hsupp : (strongCoverExponent D w (C : Set V)).support = C :=
    Finset.coe_inj.mp (support_strongCoverExponent D hw (C : Set V))
  rw [hsupp]
  refine iff_of_eq (congrArg (m ≤ ·) (Finset.sum_congr rfl fun x hx ↦ ?_))
  rw [strongCoverExponent_apply_of_sinks hsink (Finset.mem_coe.mpr hx)]

/-- Monomial membership criterion for `symbolicPower (weightedEdgeIdeal K D w) m` when all
nontrivial-weight vertices are sinks: `monomial β 1 ∈ symbolicPower (weightedEdgeIdeal K D w) m`
if and only if `m ≤ ∑ x ∈ C, β x / w x` for every strong vertex cover `C`. -/
theorem monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks {V K : Type*} [Field K]
    [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {m : ℕ} {β : V →₀ ℕ} :
    MvPolynomial.monomial β (1 : K) ∈
        symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) m ↔
      ∀ C : Finset V, IsStrongVertexCover D w (C : Set V) → m ≤ ∑ x ∈ C, β x / w x := by
  cases nonempty_fintype V
  rw [symbolicPower_weightedEdgeIdeal_eq_finsetInf_strongCoverIdeal_pow_of_sinks hD hw hsink m,
    Submodule.mem_finsetInf]
  refine forall_congr' fun C ↦ ?_
  rw [mem_strongVertexCoversFinset_iff, monomial_mem_strongCoverIdeal_pow_iff_of_sinks hw hsink]

private noncomputable def divWeightExponent {V : Type*} (w : V → ℕ) (β : V →₀ ℕ) : V →₀ ℕ :=
  Finsupp.onFinset β.support (fun x ↦ β x / w x)
    (fun x hx ↦ Finsupp.mem_support_iff.mpr fun hβ0 ↦ hx (by rw [hβ0, Nat.zero_div]))

private lemma divWeightExponent_apply {V : Type*} (w : V → ℕ) (β : V →₀ ℕ) (x : V) :
    divWeightExponent w β x = β x / w x :=
  rfl

/-- Exact characterization of the minimal monomial exponents of
`symbolicPower (weightedEdgeIdeal K D w) m` when all nontrivial-weight vertices are sinks: an
exponent `β` is a minimal monomial generator of `symbolicPower (weightedEdgeIdeal K D w) m` if and
only if `β = sinkWeightedExponent w a` for an exponent `a` that is minimal among tuples satisfying
`∀ C, IsStrongVertexCover D w C → m ≤ ∑ x ∈ C, a x`. -/
theorem mem_minimalMonomialExponents_symbolicPower_weightedEdgeIdeal_iff_of_sinks {V K : Type*}
    [Field K] [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {m : ℕ} {β : V →₀ ℕ} :
    β ∈ MvPolynomial.minimalMonomialExponents
        (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) m) ↔
      ∃ a : V →₀ ℕ,
        β = sinkWeightedExponent w a ∧
          Minimal (fun a' : V →₀ ℕ ↦
            ∀ C : Finset V, IsStrongVertexCover D w (C : Set V) → m ≤ ∑ x ∈ C, a' x) a := by
  rw [MvPolynomial.mem_minimalMonomialExponents_iff]
  have hmem_iff (γ : V →₀ ℕ) :
      γ ∈ MvPolynomial.monomialUpperSet
          (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) m) ↔
        ∀ C : Finset V, IsStrongVertexCover D w (C : Set V) → m ≤ ∑ x ∈ C, γ x / w x :=
    MvPolynomial.mem_monomialUpperSet_iff.trans
      (monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks hD hw hsink)
  have hdiv_sink (a : V →₀ ℕ) (x : V) : sinkWeightedExponent w a x / w x = a x := by
    rw [sinkWeightedExponent_apply_eq_mul, Nat.mul_div_cancel _ (hw x)]
  constructor
  · intro hβ
    let a : V →₀ ℕ := divWeightExponent w β
    have ha_cov : ∀ C : Finset V, IsStrongVertexCover D w (C : Set V) → m ≤ ∑ x ∈ C, a x :=
      (hmem_iff β).mp hβ.prop
    have hsink_le : sinkWeightedExponent w a ≤ β := fun x ↦ by
      rw [sinkWeightedExponent_apply_eq_mul, divWeightExponent_apply]
      exact Nat.div_mul_le_self (β x) (w x)
    have hsink_mem : sinkWeightedExponent w a ∈ MvPolynomial.monomialUpperSet
        (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) m) := by
      rw [hmem_iff]
      intro C hC
      simpa only [hdiv_sink] using ha_cov C hC
    have hβ_eq : β = sinkWeightedExponent w a :=
      le_antisymm (hβ.2 hsink_mem hsink_le) hsink_le
    refine ⟨a, hβ_eq, ⟨ha_cov, fun a' ha' hle ↦ ?_⟩⟩
    have hsink_a'_mem : sinkWeightedExponent w a' ∈ MvPolynomial.monomialUpperSet
        (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) m) := by
      rw [hmem_iff]
      intro C hC
      simpa only [hdiv_sink] using ha' C hC
    have hsink_a'_le : sinkWeightedExponent w a' ≤ β := by
      rw [hβ_eq]
      intro x
      rw [sinkWeightedExponent_apply_eq_mul, sinkWeightedExponent_apply_eq_mul]
      exact Nat.mul_le_mul_right (w x) (hle x)
    have heq_sink : sinkWeightedExponent w a = sinkWeightedExponent w a' :=
      hβ_eq.symm.trans (le_antisymm (hβ.2 hsink_a'_mem hsink_a'_le) hsink_a'_le)
    exact (sinkWeightedExponent_injective hw heq_sink).le
  · rintro ⟨a, rfl, ha⟩
    refine ⟨(hmem_iff (sinkWeightedExponent w a)).mpr fun C hC ↦ by
        simpa only [hdiv_sink] using ha.prop C hC,
      fun γ hγ hle ↦ ?_⟩
    let a' : V →₀ ℕ := divWeightExponent w γ
    have ha'_cov : ∀ C : Finset V, IsStrongVertexCover D w (C : Set V) → m ≤ ∑ x ∈ C, a' x :=
      (hmem_iff γ).mp hγ
    have ha'_le : a' ≤ a := fun x ↦ by
      have hx := Nat.div_le_div_right (c := w x) (hle x)
      rwa [hdiv_sink] at hx
    have ha_le : a ≤ a' := ha.2 ha'_cov ha'_le
    intro x
    calc
      sinkWeightedExponent w a x = a x * w x := sinkWeightedExponent_apply_eq_mul w a x
      _ ≤ a' x * w x := Nat.mul_le_mul_right (w x) (ha_le x)
      _ = (γ x / w x) * w x := rfl
      _ ≤ γ x := Nat.div_mul_le_self (γ x) (w x)

/-- Every minimal monomial generator `monomial β 1` of
`symbolicPower (weightedEdgeIdeal K D w) m` when `nonTrivialVertices w` consists of sinks has the
product form `(∏_{x ∉ V^+} X x ^ a x) * (∏_{x ∈ V^+} (X x ^ w x) ^ a x)` for an exponent tuple
`a : V →₀ ℕ` satisfying `m ≤ ∑ x ∈ C, a x` on every strong vertex cover `C`. -/
theorem exists_eq_sinkWeightedExponent_of_mem_minimalMonomialExponents_symbolicPower_of_sinks
    {V K : Type*} [Field K] [Fintype V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) {m : ℕ} {β : V →₀ ℕ}
    [DecidablePred (· ∈ nonTrivialVertices w)]
    (hβ : β ∈ MvPolynomial.minimalMonomialExponents
      (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) m)) :
    ∃ a : V →₀ ℕ,
      β = sinkWeightedExponent w a ∧
      MvPolynomial.monomial β (1 : K) =
        (∏ x ∈ Finset.univ.filter (fun x ↦ x ∉ nonTrivialVertices w), MvPolynomial.X x ^ a x) *
          (∏ x ∈ Finset.univ.filter (fun x ↦ x ∈ nonTrivialVertices w),
            (MvPolynomial.X x ^ w x) ^ a x) ∧
      ∀ C : Finset V, IsStrongVertexCover D w (C : Set V) → m ≤ ∑ x ∈ C, a x := by
  obtain ⟨a, rfl, ha⟩ :=
    (mem_minimalMonomialExponents_symbolicPower_weightedEdgeIdeal_iff_of_sinks hD hw hsink).mp hβ
  exact ⟨a, rfl, monomial_sinkWeightedExponent_eq_prod w a, ha.prop⟩

end SinkWeightedExponents

/-! ### 4. Weight-substitution algebra endomorphism and transport of powers -/

section WeightSubstitution

/-- The weight-substitution `R`-algebra endomorphism `Φ : MvPolynomial V R →ₐ[R] MvPolynomial V R`
sending `X j ↦ X j ^ w j` for `j ∈ nonTrivialVertices w` and `X j ↦ X j` for
`j ∉ nonTrivialVertices w`. -/
noncomputable def weightSubstitutionAlgHom (R : Type*) [CommSemiring R] {V : Type*}
    (w : V → ℕ) : MvPolynomial V R →ₐ[R] MvPolynomial V R :=
  MvPolynomial.aeval fun j : V ↦
    @ite (MvPolynomial V R) (j ∈ nonTrivialVertices w) (Classical.propDecidable _)
      (MvPolynomial.X j ^ w j) (MvPolynomial.X j)

/-- Definitional unfolding of `weightSubstitutionAlgHom`. -/
lemma weightSubstitutionAlgHom_def (R : Type*) [CommSemiring R] {V : Type*} (w : V → ℕ) :
    weightSubstitutionAlgHom R w =
      MvPolynomial.aeval (fun j : V ↦
        @ite (MvPolynomial V R) (j ∈ nonTrivialVertices w) (Classical.propDecidable _)
          (MvPolynomial.X j ^ w j) (MvPolynomial.X j)) :=
  rfl

/-- Outside `nonTrivialVertices w`, `weightSubstitutionAlgHom R w` fixes `X j`. -/
theorem weightSubstitutionAlgHom_X_of_notMem (R : Type*) [CommSemiring R] {V : Type*}
    {w : V → ℕ} {j : V} (hj : j ∉ nonTrivialVertices w) :
    weightSubstitutionAlgHom R w (MvPolynomial.X j) = MvPolynomial.X j := by
  rw [weightSubstitutionAlgHom_def, MvPolynomial.aeval_X, ite_eq_right hj]

/-- On `nonTrivialVertices w`, `weightSubstitutionAlgHom R w` sends `X j` to `X j ^ w j`. -/
theorem weightSubstitutionAlgHom_X_of_mem (R : Type*) [CommSemiring R] {V : Type*}
    {w : V → ℕ} {j : V} (hj : j ∈ nonTrivialVertices w) :
    weightSubstitutionAlgHom R w (MvPolynomial.X j) = MvPolynomial.X j ^ w j := by
  rw [weightSubstitutionAlgHom_def, MvPolynomial.aeval_X, ite_eq_left hj]

/-- Uniform evaluation of `weightSubstitutionAlgHom R w` on any coordinate variable `X j`:
`weightSubstitutionAlgHom R w (X j) = X j ^ w j`. -/
theorem weightSubstitutionAlgHom_X (R : Type*) [CommSemiring R] {V : Type*}
    (w : V → ℕ) (j : V) :
    weightSubstitutionAlgHom R w (MvPolynomial.X j) = MvPolynomial.X j ^ w j := by
  by_cases hj : j ∈ nonTrivialVertices w
  · exact weightSubstitutionAlgHom_X_of_mem R hj
  · rw [weightSubstitutionAlgHom_X_of_notMem R hj]
    have hw1 : w j = 1 := not_not.mp (mt mem_nonTrivialVertices_iff.mpr hj)
    rw [hw1, pow_one]

/-- `weightSubstitutionAlgHom R w` maps `monomial a c` to `monomial (sinkWeightedExponent w a) c`.
-/
@[simp, grind =]
theorem weightSubstitutionAlgHom_monomial (R : Type*) [CommSemiring R] {V : Type*} (w : V → ℕ)
    (a : V →₀ ℕ) (c : R) :
    weightSubstitutionAlgHom R w (MvPolynomial.monomial a c) =
      MvPolynomial.monomial (sinkWeightedExponent w a) c := by
  rw [weightSubstitutionAlgHom_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_of_support_subset (sinkWeightedExponent w a)
    (support_sinkWeightedExponent_subset w a) _ (fun _ _ ↦ pow_zero _), Finsupp.prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : @ite (MvPolynomial V R) (j ∈ nonTrivialVertices w) (Classical.propDecidable _)
      (MvPolynomial.X j ^ w j) (MvPolynomial.X j) = MvPolynomial.X j ^ w j := by
    by_cases hjmem : j ∈ nonTrivialVertices w
    · exact ite_eq_left hjmem
    · rw [ite_eq_right hjmem]
      have hw1 : w j = 1 := not_not.mp (mt mem_nonTrivialVertices_iff.mpr hjmem)
      rw [hw1, pow_one]
  rw [hj, ← pow_mul, mul_comm (w j) (a j), ← sinkWeightedExponent_apply_eq_mul]

/-- Under positive weights `1 ≤ w j`, extracting the `sinkWeightedExponent w a` coefficient of
`weightSubstitutionAlgHom R w f` recovers `f.coeff a`. -/
theorem coeff_sinkWeightedExponent_weightSubstitutionAlgHom (R : Type*) [CommSemiring R]
    {V : Type*} {w : V → ℕ} (hw : ∀ j, 1 ≤ w j) (f : MvPolynomial V R) (a : V →₀ ℕ) :
    (weightSubstitutionAlgHom R w f).coeff (sinkWeightedExponent w a) = f.coeff a := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  by_cases ha : a ∈ f.support
  · rw [Finset.sum_eq_single a]
    · rw [weightSubstitutionAlgHom_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro b _ hba
      rw [weightSubstitutionAlgHom_monomial, MvPolynomial.coeff_monomial,
        ite_eq_right (fun heq ↦ hba (sinkWeightedExponent_injective hw heq))]
    · exact fun hnot ↦ False.elim (hnot ha)
  · rw [MvPolynomial.notMem_support_iff.mp ha]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [weightSubstitutionAlgHom_monomial, MvPolynomial.coeff_monomial]
    refine ite_eq_right fun heq ↦ ?_
    have hba : b = a := sinkWeightedExponent_injective hw heq
    exact ha (hba ▸ hb)

/-- Under positive vertex weights `1 ≤ w j`, the weight-substitution endomorphism
`weightSubstitutionAlgHom R w` is injective. -/
theorem weightSubstitutionAlgHom_injective (R : Type*) [CommSemiring R] {V : Type*} {w : V → ℕ}
    (hw : ∀ j, 1 ≤ w j) :
    Function.Injective (weightSubstitutionAlgHom R w) := by
  intro p q hpq
  ext a
  rw [← coeff_sinkWeightedExponent_weightSubstitutionAlgHom R hw p a,
    ← coeff_sinkWeightedExponent_weightSubstitutionAlgHom R hw q a, hpq]

/-- When all nontrivial-weight vertices are sinks of `D` and `C` is a strong vertex cover of
`(D, w)`, mapping the coordinate prime ideal `coordVarIdeal R C` along `weightSubstitutionAlgHom`
yields `strongCoverIdeal R D w C`. -/
theorem map_weightSubstitutionAlgHom_coordVarIdeal_of_sinks (R : Type*) [CommSemiring R]
    {V : Type*} {D : Digraph V} {w : V → ℕ} (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x)
    {C : Set V} (hC : IsStrongVertexCover D w C) :
    Ideal.map (weightSubstitutionAlgHom R w).toRingHom (MvPolynomial.coordVarIdeal R C) =
      strongCoverIdeal R D w C := by
  rw [MvPolynomial.coordVarIdeal_def, Ideal.map_span, strongCoverIdeal_eq_of_sinks R hsink hC,
    Set.image_image]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_ofPred_eq,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro ⟨x, hxC, rfl⟩
    by_cases hxw : x ∈ nonTrivialVertices w
    · exact Or.inr ⟨x, ⟨hxC, hxw⟩, weightSubstitutionAlgHom_X_of_mem R hxw⟩
    · exact Or.inl ⟨x, ⟨hxC, hxw⟩, (weightSubstitutionAlgHom_X_of_notMem R hxw).symm⟩
  · rintro (⟨x, ⟨hxC, hxw⟩, rfl⟩ | ⟨x, ⟨hxC, hxw⟩, rfl⟩)
    · exact ⟨x, hxC, weightSubstitutionAlgHom_X_of_notMem R hxw⟩
    · exact ⟨x, hxC, weightSubstitutionAlgHom_X_of_mem R hxw⟩

/-- Mapping the edge ideal of `D.toSimpleGraphInclusive` along `weightSubstitutionAlgHom R w`
yields `weightedEdgeIdeal R D w` whenever `D` is loopless and all nontrivial-weight vertices are
sinks of `D`. -/
theorem map_weightSubstitutionAlgHom_edgeIdeal_toSimpleGraphInclusive (R : Type*) [CommSemiring R]
    {V : Type*} {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) :
    Ideal.map (weightSubstitutionAlgHom R w).toRingHom (D.toSimpleGraphInclusive.edgeIdeal R) =
      MvPolynomial.weightedEdgeIdeal R D w := by
  rw [SimpleGraph.edgeIdeal_def, MvPolynomial.weightedEdgeIdeal_def, Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_ofPred_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  constructor
  · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
    rw [map_mul]
    rcases huv.2 with huv' | hvu'
    · have hu_not : u ∉ nonTrivialVertices w := fun huw ↦
        (Digraph.isSink_iff.mp (hsink u huw)) v huv'
      rw [weightSubstitutionAlgHom_X_of_notMem R hu_not, weightSubstitutionAlgHom_X R w v]
      exact ⟨u, v, huv', (MvPolynomial.weightedEdgeMonomial_def R w u v).symm⟩
    · have hv_not : v ∉ nonTrivialVertices w := fun hvw ↦
        (Digraph.isSink_iff.mp (hsink v hvw)) u hvu'
      rw [weightSubstitutionAlgHom_X_of_notMem R hv_not, weightSubstitutionAlgHom_X R w u,
        mul_comm]
      exact ⟨v, u, hvu', (MvPolynomial.weightedEdgeMonomial_def R w v u).symm⟩
  · rintro ⟨u, v, huv, rfl⟩
    have hu_not : u ∉ nonTrivialVertices w := fun huw ↦
      (Digraph.isSink_iff.mp (hsink u huw)) v huv
    refine ⟨MvPolynomial.X u * MvPolynomial.X v, ⟨u, v, ⟨hD.ne_of_adj huv, Or.inl huv⟩, rfl⟩, ?_⟩
    rw [map_mul, weightSubstitutionAlgHom_X_of_notMem R hu_not,
      weightSubstitutionAlgHom_X R w v, MvPolynomial.weightedEdgeMonomial_def]

/-- When `D` is an orientation of `G` and all nontrivial-weight vertices are sinks of `D`, mapping
`G.edgeIdeal R` along `weightSubstitutionAlgHom R w` yields `weightedEdgeIdeal R D w`. -/
theorem map_weightSubstitutionAlgHom_edgeIdeal (R : Type*) [CommSemiring R] {V : Type*}
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) :
    Ideal.map (weightSubstitutionAlgHom R w).toRingHom (G.edgeIdeal R) =
      MvPolynomial.weightedEdgeIdeal R D w := by
  rw [← hDG.toSimpleGraphInclusive_eq]
  exact map_weightSubstitutionAlgHom_edgeIdeal_toSimpleGraphInclusive R hDG.isLoopless hsink

/-- Mapping ordinary powers `(D.toSimpleGraphInclusive.edgeIdeal R) ^ k` along
`weightSubstitutionAlgHom R w` yields `(weightedEdgeIdeal R D w) ^ k` when `D` is loopless and all
nontrivial-weight vertices are sinks of `D`. -/
theorem map_weightSubstitutionAlgHom_edgeIdeal_pow_toSimpleGraphInclusive (R : Type*)
    [CommSemiring R] {V : Type*} {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (k : ℕ) :
    Ideal.map (weightSubstitutionAlgHom R w).toRingHom
        ((D.toSimpleGraphInclusive.edgeIdeal R) ^ k) =
      (MvPolynomial.weightedEdgeIdeal R D w) ^ k := by
  rw [Ideal.map_pow, map_weightSubstitutionAlgHom_edgeIdeal_toSimpleGraphInclusive R hD hsink]

/-- When `D` is an orientation of `G` and all nontrivial-weight vertices are sinks of `D`, mapping
ordinary powers `(G.edgeIdeal R) ^ k` along `weightSubstitutionAlgHom R w` yields
`(weightedEdgeIdeal R D w) ^ k`. -/
theorem map_weightSubstitutionAlgHom_edgeIdeal_pow (R : Type*) [CommSemiring R] {V : Type*}
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {w : V → ℕ}
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (k : ℕ) :
    Ideal.map (weightSubstitutionAlgHom R w).toRingHom ((G.edgeIdeal R) ^ k) =
      (MvPolynomial.weightedEdgeIdeal R D w) ^ k := by
  rw [Ideal.map_pow, map_weightSubstitutionAlgHom_edgeIdeal R hDG hsink]

/-- Over a field `K` on a finite loopless digraph `D` with positive weights `1 ≤ w x` whose
nontrivial-weight vertices are sinks, mapping `symbolicPower (D.toSimpleGraphInclusive.edgeIdeal K)
k` along `weightSubstitutionAlgHom K w` yields `symbolicPower (weightedEdgeIdeal K D w) k` for
every `k : ℕ`. -/
theorem map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal_toSimpleGraphInclusive {V K : Type*}
    [Field K] [Finite V] {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : ∀ x, 1 ≤ w x)
    (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (k : ℕ) :
    Ideal.map (weightSubstitutionAlgHom K w).toRingHom
        (symbolicPower (D.toSimpleGraphInclusive.edgeIdeal K) k) =
      symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k := by
  cases nonempty_fintype V
  classical
  set G := D.toSimpleGraphInclusive
  have hmonG_base : MvPolynomial.IsMonomialIdeal (G.edgeIdeal K) := by
    rw [G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet K]
    exact MvPolynomial.isMonomialIdeal_stanleyReisnerIdeal K G.indepLowerSet
  have hmonG : MvPolynomial.IsMonomialIdeal (symbolicPower (G.edgeIdeal K) k) :=
    isMonomialIdeal_symbolicPower hmonG_base k
  have hmonD : MvPolynomial.IsMonomialIdeal
      (symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k) :=
    isMonomialIdeal_symbolicPower (MvPolynomial.isMonomialIdeal_weightedEdgeIdeal K D w) k
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [hmonG.eq_span_monomial]
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    simp only [SetLike.mem_coe, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      weightSubstitutionAlgHom_monomial]
    rw [monomial_mem_symbolicPower_weightedEdgeIdeal_iff_of_sinks hD hw hsink]
    intro C hC
    have hC_min : G.IsMinimalVertexCover (C : Set V) :=
      (isStrongVertexCover_iff_isMinimalVertexCover_toSimpleGraphInclusive_of_sinks
        hD hsink).mp hC
    have ha_sum :=
      (monomial_mem_symbolicPower_edgeIdeal_iff.mp ha) (C : Set V) hC_min
    have hfilt : (Finset.univ.filter fun v : V ↦ v ∈ (C : Set V)) = C := by
      ext v; simp
    have hsum_eq : ∑ x ∈ C, sinkWeightedExponent w a x / w x = ∑ x ∈ C, a x :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [sinkWeightedExponent_apply_eq_mul, Nat.mul_div_cancel _ (hw x)]
    rw [hsum_eq, ← hfilt]
    convert ha_sum
  · conv_lhs => rw [hmonD.eq_span_minimalMonomialExponents]
    rw [Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    obtain ⟨a, rfl, ha⟩ :=
      (mem_minimalMonomialExponents_symbolicPower_weightedEdgeIdeal_iff_of_sinks
        hD hw hsink).mp hβ
    dsimp only
    rw [SetLike.mem_coe, ← weightSubstitutionAlgHom_monomial]
    refine Ideal.mem_map_of_mem (weightSubstitutionAlgHom K w).toRingHom ?_
    rw [monomial_mem_symbolicPower_edgeIdeal_iff]
    intro C hC_min
    let S : Finset V := Finset.univ.filter (· ∈ C)
    have hS_coe : (S : Set V) = C := by ext v; simp [S]
    have hS_strong : IsStrongVertexCover D w (S : Set V) :=
      (isStrongVertexCover_iff_isMinimalVertexCover_toSimpleGraphInclusive_of_sinks
        hD hsink).mpr (hS_coe.symm ▸ hC_min)
    convert ha.prop S hS_strong

/-- **Weight-substitution theorem for symbolic powers**: when `D` is an orientation of `G` on a
finite vertex set `V` over a field `K` with positive weights `1 ≤ w x` and every vertex in
`nonTrivialVertices w` is a sink of `D`, mapping `symbolicPower (G.edgeIdeal K) k` along
`weightSubstitutionAlgHom K w` yields `symbolicPower (weightedEdgeIdeal K D w) k` for every
`k : ℕ`. -/
theorem map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal {V K : Type*} [Field K] [Finite V]
    {D : Digraph V} {G : SimpleGraph V} (hDG : D.IsOrientationOf G) {w : V → ℕ}
    (hw : ∀ x, 1 ≤ w x) (hsink : ∀ x ∈ nonTrivialVertices w, D.IsSink x) (k : ℕ) :
    Ideal.map (weightSubstitutionAlgHom K w).toRingHom (symbolicPower (G.edgeIdeal K) k) =
      symbolicPower (MvPolynomial.weightedEdgeIdeal K D w) k := by
  rw [← hDG.toSimpleGraphInclusive_eq]
  exact map_weightSubstitutionAlgHom_symbolicPower_edgeIdeal_toSimpleGraphInclusive
    hDG.isLoopless hw hsink k

end WeightSubstitution

end Papers.arxiv_2006_16748
