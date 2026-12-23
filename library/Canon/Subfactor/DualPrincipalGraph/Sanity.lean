import Canon.Subfactor.DualPrincipalGraph
import Canon.Subfactor.PrincipalGraph.Sanity

/-!
# Tests for the dual principal graph of a subfactor

`N.IsDualPrincipalGraph M Γ` says that `N ⊆ M` are factors of type II₁ of finite index and that
the pointed graph `Γ` is the dual principal graph of the inclusion.

* Link with the graph of bimodules `Subfactor.IsDualPrincipalGraph` of a subalgebra of an
  algebra: for factors of type II₁ of finite index the two predicates agree.
* Existence and uniqueness: every inclusion of factors of type II₁ of finite index has a dual
  principal graph, any two are isomorphic as pointed graphs, and a pointed graph isomorphic to
  one of them is one. The graph is bipartite, with the base vertex in the even class.
* Index one: the dual principal graph of a factor in itself is a single edge.
* Index two: for the fixed points of an automorphism of order two of a group von Neumann
  algebra the dual principal graph is the line with three vertices, pointed at an end; the
  index `2` is the square of its norm; a single edge and the line pointed at its middle vertex
  are not the dual principal graph. A hyperfinite example is given.
* Index `n²`: for a factor in the `n × n` matrices over it the dual principal graph has two
  vertices joined by `n` edges; a single edge is not the dual principal graph when `n ≥ 2`.
* Index six: for a crossed product by the symmetric group on three letters the dual principal
  graph has three `M`-`M` bimodules, joined to the `M`-`N` bimodule `M` by one, one and two
  edges; the index is the square of its norm, and it is not the principal graph, which is the
  star with six rays.
* Index four: a subfactor all of whose dual principal graphs have infinitely many vertices.
* What has no dual principal graph: inclusions of infinite index, algebras that are not factors
  of type II₁, and pairs that are not inclusions.
-/

namespace VonNeumannAlgebra

namespace DualPrincipalGraphSanity

open scoped ENNReal

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-! ### The link with the graph of bimodules -/

/-- **The link with the graph of bimodules.** For factors `N ⊆ M` of type II₁ of finite index,
a pointed graph is the dual principal graph of the inclusion exactly when it is the dual
principal graph of the subalgebra of the algebra `M` formed by the elements of `N`: the graph
of the irreducible `M`-`M` and `M`-`N` sub-bimodules of the tensor powers of `M` over `N`. -/
theorem isDualPrincipalGraph_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : jonesIndex N M ≠ ⊤) {V : Type v} (Γ : PointedGraph V) :
    N.IsDualPrincipalGraph M Γ ↔
      Subfactor.IsDualPrincipalGraph (Subfactor.asSubalgebra N M) Γ :=
  ⟨fun h' => h'.2.2.2.2, fun h' => ⟨hN, hM, hNM, h, h'⟩⟩

/-- An inclusion with a dual principal graph is an inclusion of factors of type II₁ of finite
index. -/
theorem isIIOneFactor_of_isDualPrincipalGraph {V : Type v} {Γ : PointedGraph V}
    (h : N.IsDualPrincipalGraph M Γ) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### Existence, uniqueness, bipartition -/

/-- **The dual principal graph exists**: every inclusion of factors of type II₁ of finite index
has a dual principal graph, on a vertex type in the universe of the Hilbert space. -/
theorem exists_isDualPrincipalGraph (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : jonesIndex N M ≠ ⊤) : ∃ (V : Type u) (Γ : PointedGraph V), N.IsDualPrincipalGraph M Γ := by
  obtain ⟨V, Γ, hΓ⟩ := (Subfactor.exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hNM h).2
  exact ⟨V, Γ, hN, hM, hNM, h, hΓ⟩

/-- **The dual principal graph is unique**: two dual principal graphs of the same inclusion are
isomorphic as pointed graphs. -/
theorem isomorphic_of_isDualPrincipalGraph {V : Type v} {W : Type w} {Γ : PointedGraph V}
    {Γ' : PointedGraph W} (h : N.IsDualPrincipalGraph M Γ) (h' : N.IsDualPrincipalGraph M Γ') :
    Γ.Isomorphic Γ' :=
  Subfactor.IsDualPrincipalGraph.isomorphic h.2.2.2.2 h'.2.2.2.2

/-- A pointed graph isomorphic to the dual principal graph is the dual principal graph. -/
theorem isDualPrincipalGraph_of_isomorphic {V : Type v} {W : Type w} {Γ : PointedGraph V}
    {Γ' : PointedGraph W} (h : N.IsDualPrincipalGraph M Γ) (e : Γ.Isomorphic Γ') :
    N.IsDualPrincipalGraph M Γ' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Subfactor.IsDualPrincipalGraph.of_isomorphic h.2.2.2.2 e⟩

/-- The dual principal graph is bipartite: the vertices fall into two classes, the `M`-`M`
bimodules, among them the base vertex, and the `M`-`N` bimodules, and no edge joins two
vertices of one class. -/
theorem exists_bipartition_of_isDualPrincipalGraph {V : Type v} {Γ : PointedGraph V}
    (h : N.IsDualPrincipalGraph M Γ) :
    ∃ c : V → Bool, c Γ.base = false ∧ ∀ v w, c v = c w → Γ.adj v w = 0 :=
  Subfactor.IsDualPrincipalGraph.exists_bipartition h.2.2.2.2

/-! ### Index one -/

/-- **Index one.** The dual principal graphs of a factor of type II₁ in itself are the single
edges pointed at an end: the `M`-`M` bimodule `M` and the `M`-`N` bimodule `M`, joined once. -/
theorem isDualPrincipalGraph_self_iff (hM : M.IsIIOneFactor) {V : Type v} (Γ : PointedGraph V) :
    M.IsDualPrincipalGraph M Γ ↔
      Γ.Isomorphic (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  have h1 : jonesIndex M M ≠ ⊤ := by
    rw [IndexSanity.jonesIndex_self hM.2.2]
    exact ENNReal.one_ne_top
  have h2 := Subfactor.isDualPrincipalGraph_self_of_isIIOneFactor M hM
  rw [isDualPrincipalGraph_iff hM hM le_rfl h1]
  refine ⟨fun h => Subfactor.IsDualPrincipalGraph.isomorphic h h2, fun ⟨e, hb, he⟩ => ?_⟩
  refine Subfactor.IsDualPrincipalGraph.of_isomorphic h2 ⟨e.symm, ?_, fun v w => ?_⟩
  · rw [← hb, Equiv.symm_apply_apply]
  · have h3 := he (e.symm v) (e.symm w)
    simp only [Equiv.apply_symm_apply] at h3
    exact h3.symm

/-- A closed instance: the single edge is the dual principal graph of the group von Neumann
algebra of the permutations of `ℕ` in itself, and the line with three vertices is not. -/
theorem isDualPrincipalGraph_groupVN_perm_nat :
    (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).IsDualPrincipalGraph
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
        (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) ∧
      ¬ (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).IsDualPrincipalGraph
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
        (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
          fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  have hM := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  refine ⟨(isDualPrincipalGraph_self_iff hM _).2 ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨e, -, -⟩ := (isDualPrincipalGraph_self_iff hM _).1 h
  have h1 := Fintype.card_congr e
  simp at h1

/-! ### Index two -/

/-- **Index two.** Let `Λ` be a subgroup of index two of a group `G` such that every nontrivial
element of `G` has infinitely many conjugates under `Λ`, and let `N` be the fixed points of the
automorphism of the von Neumann algebra `M` of `G` that changes the sign of the translations by
the elements outside `Λ`. The dual principal graph of `N ⊆ M` is the line with three vertices,
pointed at an end. -/
theorem isDualPrincipalGraph_fixedVN {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    (GroupVonNeumann.fixedVN Λ).IsDualPrincipalGraph (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  refine ⟨GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC,
    GroupVonNeumann.isIIOneFactor_groupVN_top_of_subgroup Λ hne hICC,
    GroupVonNeumann.fixedVN_le Λ, ?_, (Subfactor.isPrincipalGraph_fixedVN Λ h2 hg hne hICC).2⟩
  rw [IndexSanity.jonesIndex_fixedVN Λ h2 hg]
  exact ENNReal.ofNat_ne_top

/-- At index two the index is the square of the norm of the dual principal graph, in any
presentation of the graph: `[M : N] = 2 = ‖Γ‖²`. -/
theorem jonesIndex_fixedVN_eq_graphNorm_sq {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) {V : Type v}
    {Γ : PointedGraph V}
    (h : (GroupVonNeumann.fixedVN Λ).IsDualPrincipalGraph
      (GroupVonNeumann.groupVN (⊤ : Subgroup G)) Γ) :
    jonesIndex (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) =
      Γ.graphNorm ^ 2 :=
  Subfactor.jonesIndex_fixedVN_eq_graphNorm_sq Λ h2 hg hne hICC (Or.inr h.2.2.2.2)

/-- A single edge is not the dual principal graph at index two: the dual principal graph has a
third vertex, an `M`-`M` bimodule in `M ⊗_N M` that does not occur in `M`. -/
theorem not_isDualPrincipalGraph_fixedVN_edge {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ¬ (GroupVonNeumann.fixedVN Λ).IsDualPrincipalGraph (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) :=
  fun h => Subfactor.not_isDualPrincipalGraph_fixedVN_edge Λ h2 hg hne hICC h.2.2.2.2

/-- The line with three vertices pointed at its middle vertex is not the dual principal graph
at index two: the base vertex is an end of the line. -/
theorem not_isDualPrincipalGraph_fixedVN_middle {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ¬ (GroupVonNeumann.fixedVN Λ).IsDualPrincipalGraph (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 1⟩ : PointedGraph (Fin 3)) :=
  fun h => Subfactor.not_isDualPrincipalGraph_fixedVN_middle Λ h2 hg hne hICC h.2.2.2.2

/-- **A hyperfinite subfactor of index two with its dual principal graph.** There are factors
`N ⊆ M` of type II₁ with `M` hyperfinite and `[M : N] = 2` whose dual principal graph is the
line with three vertices, pointed at an end. -/
theorem exists_isHyperfinite_isDualPrincipalGraph_line :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), M.IsHyperfiniteB ∧ jonesIndex N M = 2 ∧
        N.IsDualPrincipalGraph M
          (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
            fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  obtain ⟨H, i1, i2, i3, N, M, hM, hyp, hN, hNM, hidx, -, hdual, -⟩ :=
    Subfactor.exists_isHyperfinite_isPrincipalGraph_line
  refine ⟨H, i1, i2, i3, N, M, hyp, hidx, hN, hM, hNM, ?_, hdual⟩
  rw [hidx]
  exact ENNReal.ofNat_ne_top

/-- **The pair is ordered.** There are factors `N ⊆ M` of type II₁ with a dual principal graph
for which `M` is not contained in `N`. -/
theorem exists_isDualPrincipalGraph_not_le :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (V : Type) (Γ : PointedGraph V),
      N.IsDualPrincipalGraph M Γ ∧ ¬ M ≤ N := by
  obtain ⟨H, i1, i2, i3, N, M, -, hidx, h⟩ := exists_isHyperfinite_isDualPrincipalGraph_line
  refine ⟨H, i1, i2, i3, N, M, _, _, h, fun hMN => ?_⟩
  have h1 : N = M := le_antisymm h.2.2.1 hMN
  rw [h1, IndexSanity.jonesIndex_self h.2.1.2.2] at hidx
  norm_num at hidx

/-! ### A factor in the matrices over it -/

/-- **Index `n²`.** Let the von Neumann algebra `R` contain matrix units indexed by `ι` whose
relative commutant `N` in `R` is a factor of type II₁, so that `R` is the algebra of `ι × ι`
matrices over `N`. The dual principal graph of `N ⊆ R` has two vertices joined by as many edges
as there are indices. -/
theorem isDualPrincipalGraph_unitsCommutant {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor) :
    (MatrixAmplification.unitsCommutant R e).IsDualPrincipalGraph R
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2)) := by
  refine ⟨hN, MatrixAmplification.isIIOneFactor_of_unitsCommutant he hR hN,
    MatrixAmplification.unitsCommutant_le he, ?_,
    Subfactor.isDualPrincipalGraph_unitsCommutant he hR hN⟩
  rw [MatrixAmplification.jonesIndex_unitsCommutant he hR hN.2.2]
  exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

/-- A single edge is not the dual principal graph of a factor in the `ι × ι` matrices over it,
unless `ι` has one element: the number of edges counts. -/
theorem not_isDualPrincipalGraph_unitsCommutant_edge {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor)
    (hι : Fintype.card ι ≠ 1) :
    ¬ (MatrixAmplification.unitsCommutant R e).IsDualPrincipalGraph R
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) :=
  fun h => Subfactor.not_isDualPrincipalGraph_unitsCommutant_edge he hR hN hι h.2.2.2.2

/-- For a factor in the `ι × ι` matrices over it the index `(card ι)²` is the square of the norm
of the dual principal graph, in any presentation of the graph. -/
theorem jonesIndex_unitsCommutant_eq_graphNorm_sq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor)
    {V : Type v} {Γ : PointedGraph V}
    (h : (MatrixAmplification.unitsCommutant R e).IsDualPrincipalGraph R Γ) :
    jonesIndex (MatrixAmplification.unitsCommutant R e) R = Γ.graphNorm ^ 2 :=
  Subfactor.jonesIndex_unitsCommutant_eq_graphNorm_sq he hR hN (Or.inr h.2.2.2.2)

/-- **Hyperfinite subfactors of index `n²` with their dual principal graphs.** For every
`n ≥ 1` there are factors `N ⊆ M` of type II₁ with `M` hyperfinite and `[M : N] = n²` whose
dual principal graph has two vertices joined by `n` edges. -/
theorem exists_isHyperfinite_isDualPrincipalGraph_edges (n : ℕ) (hn : n ≠ 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), M.IsHyperfiniteB ∧ jonesIndex N M = (n : ℝ≥0∞) ^ 2 ∧
        N.IsDualPrincipalGraph M
          (⟨fun v w : Fin 2 => if v = w then 0 else n, fun v w => by simp only [eq_comm], 0⟩ :
            PointedGraph (Fin 2)) := by
  obtain ⟨H, i1, i2, i3, N, M, hM, hyp, hN, hNM, hidx, -, hdual, -⟩ :=
    Subfactor.exists_isHyperfinite_isPrincipalGraph_edges n hn
  refine ⟨H, i1, i2, i3, N, M, hyp, hidx, hN, hM, hNM, ?_, hdual⟩
  rw [hidx]
  exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

/-! ### A crossed product by the symmetric group on three letters -/

/-- **Index six: the dual principal graph is not the principal graph.** There are factors
`N ⊆ M` of type II₁ with `[M : N] = 6`, a crossed product by the symmetric group on three
letters, whose dual principal graph has one `M`-`N` bimodule joined to three `M`-`M` bimodules
by one, one and two edges and is pointed at the first of them. The index `6` is the square of
the norm of every dual principal graph of `N ⊆ M`, and no principal graph of `N` in `M`, the
graph of the `N`-`N` and `N`-`M` bimodules, is a dual principal graph. -/
theorem exists_isDualPrincipalGraph_dualPermThree :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), jonesIndex N M = 6 ∧
        N.IsDualPrincipalGraph M
          (⟨fun v w : Option (Fin 3) => if v.isSome = w.isSome then 0
              else v.elim 0 ![1, 1, 2] + w.elim 0 ![1, 1, 2],
            fun v w => by cases v <;> cases w <;> simp, some 0⟩ :
            PointedGraph (Option (Fin 3))) ∧
        (∀ (V : Type) (Γ : PointedGraph V), N.IsDualPrincipalGraph M Γ → Γ.graphNorm ^ 2 = 6) ∧
        ∀ (V : Type) (Γ : PointedGraph V),
          Subfactor.IsPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ →
            ¬ N.IsDualPrincipalGraph M Γ := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hidx, -, hdual, hnorm, hne⟩ :=
    Subfactor.exists_isIIOneFactor_isPrincipalGraph_not_isDualPrincipalGraph
  have hfin : jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofNat_ne_top
  exact ⟨H, i1, i2, i3, N, M, hidx, ⟨hN, hM, hNM, hfin, hdual⟩,
    fun V Γ h => hnorm V Γ h.2.2.2.2, fun V Γ h h' => hne V Γ h h'.2.2.2.2⟩

/-! ### A subfactor whose dual principal graph is infinite -/

/-- **Index four, infinite depth.** There are factors `N ⊆ M` of type II₁ with `[M : N] = 4`
that have a dual principal graph, and every dual principal graph of `N ⊆ M` has infinitely many
vertices. -/
theorem exists_isDualPrincipalGraph_infinite :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), jonesIndex N M = 4 ∧
        (∃ (V : Type) (Γ : PointedGraph V), N.IsDualPrincipalGraph M Γ) ∧
        ∀ (V : Type) (Γ : PointedGraph V), N.IsDualPrincipalGraph M Γ → Infinite V := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hidx, -, -, ⟨V, Γ, hΓ⟩, hinf⟩ :=
    Subfactor.exists_isIIOneFactor_infinite_of_isDualPrincipalGraph
  have hfin : jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofNat_ne_top
  exact ⟨H, i1, i2, i3, N, M, hidx, ⟨V, Γ, hN, hM, hNM, hfin, hΓ⟩,
    fun V Γ h => hinf V Γ h.2.2.2.2⟩

/-! ### What has no dual principal graph -/

/-- An inclusion of infinite index has no dual principal graph. -/
theorem not_isDualPrincipalGraph_of_jonesIndex_eq_top (h : jonesIndex N M = ⊤) {V : Type v}
    (Γ : PointedGraph V) : ¬ N.IsDualPrincipalGraph M Γ :=
  fun h' => h'.2.2.2.1 h

/-- The algebra of all operators of a finite-dimensional Hilbert space is a factor of type I, so
it has no dual principal graph in itself, although its index in itself is finite. -/
theorem not_isDualPrincipalGraph_allOperators [FiniteDimensional ℂ H] {V : Type v}
    (Γ : PointedGraph V) :
    ¬ (allOperators H).IsDualPrincipalGraph (allOperators H) Γ :=
  fun h => h.1.2.1 (Module.Finite.of_injective
    (allOperators H).toStarSubalgebra.toSubalgebra.val.toLinearMap Subtype.val_injective)

/-- A concrete inclusion of factors of type II₁ without a dual principal graph: the group von
Neumann algebra of the stabiliser of a point in that of the group of all permutations of an
infinite set, which has infinite index. -/
theorem not_isDualPrincipalGraph_groupVN_stabilizer {α : Type*} [Infinite α] (a : α)
    {V : Type v} (Γ : PointedGraph V) :
    ¬ (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm α) a)).IsDualPrincipalGraph
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm α))) Γ :=
  not_isDualPrincipalGraph_of_jonesIndex_eq_top
    (GroupVonNeumann.jonesIndex_groupVN_stabilizer a).2.2.2 Γ

/-- There are factors `N ⊆ M` of type II₁ without a dual principal graph: the index must be
finite. -/
theorem exists_inclusion_without_isDualPrincipalGraph :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        ∀ (V : Type) (Γ : PointedGraph V), ¬ N.IsDualPrincipalGraph M Γ := by
  obtain ⟨hN, hM, hle, htop⟩ := GroupVonNeumann.jonesIndex_groupVN_stabilizer (0 : ℕ)
  exact ⟨_, _, _, _, _, _, hN, hM, hle,
    fun V Γ => not_isDualPrincipalGraph_of_jonesIndex_eq_top htop Γ⟩

/-- The pair is ordered: at index two, where `N ≠ M`, the pair `M`, `N` in the wrong order has
no dual principal graph. -/
theorem not_isDualPrincipalGraph_groupVN_fixedVN {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) {V : Type v}
    (Γ : PointedGraph V) :
    ¬ (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsDualPrincipalGraph
      (GroupVonNeumann.fixedVN Λ) Γ := by
  intro h
  have h1 : GroupVonNeumann.fixedVN Λ = GroupVonNeumann.groupVN (⊤ : Subgroup G) :=
    le_antisymm (GroupVonNeumann.fixedVN_le Λ) h.2.2.1
  have h3 := IndexSanity.jonesIndex_fixedVN Λ h2 hg
  rw [h1, IndexSanity.jonesIndex_self h.1.2.2] at h3
  norm_num at h3

end DualPrincipalGraphSanity

end VonNeumannAlgebra
