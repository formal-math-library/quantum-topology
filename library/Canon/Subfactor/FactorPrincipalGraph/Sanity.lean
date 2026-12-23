import Canon.Subfactor.FactorPrincipalGraph
import Canon.Subfactor.PrincipalGraph.Sanity

/-!
# Tests for the principal graph of a subfactor

`N.IsPrincipalGraph M Γ` says that `N ⊆ M` are factors of type II₁ of finite index and that the
pointed graph `Γ` is the principal graph of the inclusion.

* Link with the graph of bimodules `Subfactor.IsPrincipalGraph` of a subalgebra of an algebra:
  for factors of type II₁ of finite index the two predicates agree.
* Existence and uniqueness: every inclusion of factors of type II₁ of finite index has a
  principal graph, any two are isomorphic as pointed graphs, and a pointed graph isomorphic to
  one of them is one. The graph is bipartite, with the base vertex in the even class.
* Index one: the principal graph of a factor in itself is a single edge.
* Index two: for the fixed points of an automorphism of order two of a group von Neumann
  algebra the principal graph is the line with three vertices, pointed at an end; the index `2`
  is the square of its norm; a single edge and the line pointed at its middle vertex are not the
  principal graph. A hyperfinite example is given, and on it the dimensions of the first
  relative commutants of the tower count the closed walks from the base vertex.
* Index three: a subfactor whose principal graph is the line with five vertices.
* Index `n`: crossed products by a cyclic group of order `n`, whose principal graph is the star
  with `n` rays.
* Index `n²`: for a factor in the `n × n` matrices over it the principal graph has two vertices
  joined by `n` edges; a single edge is not the principal graph when `n ≥ 2`.
* Index six: for a crossed product by the symmetric group on three letters the principal graph
  is the star with six rays, and it is not the graph of the `M`-`M` and `M`-`N` bimodules.
* One pointed graph: at index two every principal graph of the inclusion is isomorphic to the
  line pointed at an end, and for a factor in the `2 × 2` matrices over it every principal graph
  has two vertices joined by two edges. These two tests tell the labelling of the vertices by the
  classes of irreducible bimodules, the number of edges and the base vertex from their variants.
* Index four: a subfactor all of whose principal graphs have infinitely many vertices.
* What has no principal graph: inclusions of infinite index and pairs in the wrong order.
-/

namespace VonNeumannAlgebra

namespace FactorPrincipalGraphSanity

open scoped ENNReal TensorProduct
open MulOpposite

universe u v w

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-! ### The link with the graph of bimodules -/

/-- **The link with the graph of bimodules.** For factors `N ⊆ M` of type II₁ of finite index, a
pointed graph is the principal graph of the inclusion exactly when it is the principal graph of
the subalgebra of the algebra `M` formed by the elements of `N`: the graph of the irreducible
`N`-`N` and `N`-`M` sub-bimodules of the tensor powers of `M` over `N`. -/
theorem isPrincipalGraph_iff (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : jonesIndex N M ≠ ⊤) {V : Type v} (Γ : PointedGraph V) :
    N.IsPrincipalGraph M Γ ↔ Subfactor.IsPrincipalGraph (Subfactor.asSubalgebra N M) Γ :=
  ⟨fun h' => h'.2.2.2.2, fun h' => ⟨hN, hM, hNM, h, h'⟩⟩

/-- On inclusions of factors of type II₁, whatever their index, this is the notion for subalgebras:
that `M` is finitely generated projective over `N`, which that notion asks, is finite index. -/
theorem isPrincipalGraph_iff_of_isIIOneFactor (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor)
    (hNM : N ≤ M) {V : Type v} (Γ : PointedGraph V) :
    N.IsPrincipalGraph M Γ ↔ Subfactor.IsPrincipalGraph (Subfactor.asSubalgebra N M) Γ :=
  ⟨fun h' => h'.2.2.2.2, fun h' => ⟨hN, hM, hNM,
    (Subfactor.finite_asSubalgebra_iff_jonesIndex_ne_top N M hM hNM).1.1 h'.1, h'⟩⟩

/-- An inclusion with a principal graph is an inclusion of factors of type II₁ of finite
index. -/
theorem isIIOneFactor_of_isPrincipalGraph {V : Type v} {Γ : PointedGraph V}
    (h : N.IsPrincipalGraph M Γ) :
    N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧ jonesIndex N M ≠ ⊤ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-! ### Existence, uniqueness, bipartition -/

/-- **The principal graph exists**: every inclusion of factors of type II₁ of finite index has a
principal graph, on a vertex type in the universe of the Hilbert space. -/
theorem exists_isPrincipalGraph (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h : jonesIndex N M ≠ ⊤) : ∃ (V : Type u) (Γ : PointedGraph V), N.IsPrincipalGraph M Γ := by
  obtain ⟨V, Γ, hΓ⟩ := (Subfactor.exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hNM h).1
  exact ⟨V, Γ, hN, hM, hNM, h, hΓ⟩

/-- **The principal graph is unique**: two principal graphs of the same inclusion are isomorphic
as pointed graphs. -/
theorem isomorphic_of_isPrincipalGraph {V : Type v} {W : Type w} {Γ : PointedGraph V}
    {Γ' : PointedGraph W} (h : N.IsPrincipalGraph M Γ) (h' : N.IsPrincipalGraph M Γ') :
    Γ.Isomorphic Γ' :=
  Subfactor.IsPrincipalGraph.isomorphic h.2.2.2.2 h'.2.2.2.2

/-- A pointed graph isomorphic to the principal graph is the principal graph. -/
theorem isPrincipalGraph_of_isomorphic {V : Type v} {W : Type w} {Γ : PointedGraph V}
    {Γ' : PointedGraph W} (h : N.IsPrincipalGraph M Γ) (e : Γ.Isomorphic Γ') :
    N.IsPrincipalGraph M Γ' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, Subfactor.IsPrincipalGraph.of_isomorphic h.2.2.2.2 e⟩

/-- The principal graph is bipartite: the vertices fall into two classes, those of even level,
among them the base vertex, and those of odd level, and edges join only vertices of different
classes. -/
theorem exists_bipartition_of_isPrincipalGraph {V : Type v} {Γ : PointedGraph V}
    (h : N.IsPrincipalGraph M Γ) :
    ∃ c : V → Bool, c Γ.base = false ∧ ∀ v w, c v = c w → Γ.adj v w = 0 :=
  Subfactor.IsPrincipalGraph.exists_bipartition h.2.2.2.2

/-! ### Index one -/

/-- **Index one.** The principal graphs of a factor of type II₁ in itself are the single edges
pointed at an end: the relative commutants of the tower are all the scalars, with one block at
level `0` and one at level `1`, joined once. -/
theorem isPrincipalGraph_self_iff (hM : M.IsIIOneFactor) {V : Type v} (Γ : PointedGraph V) :
    M.IsPrincipalGraph M Γ ↔
      Γ.Isomorphic (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  have h1 : jonesIndex M M ≠ ⊤ := by
    rw [IndexSanity.jonesIndex_self hM.2.2]
    exact ENNReal.one_ne_top
  have h2 := Subfactor.isPrincipalGraph_self_of_isIIOneFactor M hM
  rw [isPrincipalGraph_iff hM hM le_rfl h1]
  refine ⟨fun h => Subfactor.IsPrincipalGraph.isomorphic h h2, fun ⟨e, hb, he⟩ => ?_⟩
  refine Subfactor.IsPrincipalGraph.of_isomorphic h2 ⟨e.symm, ?_, fun v w => ?_⟩
  · rw [← hb, Equiv.symm_apply_apply]
  · have h3 := he (e.symm v) (e.symm w)
    simp only [Equiv.apply_symm_apply] at h3
    exact h3.symm

/-- A closed instance: the single edge is the principal graph of the group von Neumann algebra
of the permutations of `ℕ` in itself, and the line with three vertices is not. -/
theorem isPrincipalGraph_groupVN_perm_nat :
    (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).IsPrincipalGraph
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
        (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) ∧
      ¬ (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ))).IsPrincipalGraph
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
        (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
          fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  have hM := GroupVonNeumann.isIIOneFactor_groupVN_perm_nat
  refine ⟨(isPrincipalGraph_self_iff hM _).2 ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩, fun h => ?_⟩
  obtain ⟨e, -, -⟩ := (isPrincipalGraph_self_iff hM _).1 h
  have h1 := Fintype.card_congr e
  simp at h1

/-! ### Index two -/

/-- **Index two.** Let `Λ` be a subgroup of index two of a group `G` such that every nontrivial
element of `G` has infinitely many conjugates under `Λ`, and let `N` be the fixed points of the
automorphism of the von Neumann algebra `M` of `G` that changes the sign of the translations by
the elements outside `Λ`. The principal graph of `N ⊆ M` is the line with three vertices,
pointed at an end. -/
theorem isPrincipalGraph_fixedVN {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    (GroupVonNeumann.fixedVN Λ).IsPrincipalGraph (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  refine ⟨GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC,
    GroupVonNeumann.isIIOneFactor_groupVN_top_of_subgroup Λ hne hICC,
    GroupVonNeumann.fixedVN_le Λ, ?_, (Subfactor.isPrincipalGraph_fixedVN Λ h2 hg hne hICC).1⟩
  rw [IndexSanity.jonesIndex_fixedVN Λ h2 hg]
  exact ENNReal.ofNat_ne_top

/-- At index two the index is the square of the norm of the principal graph, in any presentation
of the graph: `[M : N] = 2 = ‖Γ‖²`. -/
theorem jonesIndex_fixedVN_eq_graphNorm_sq {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) {V : Type v}
    {Γ : PointedGraph V}
    (h : (GroupVonNeumann.fixedVN Λ).IsPrincipalGraph
      (GroupVonNeumann.groupVN (⊤ : Subgroup G)) Γ) :
    jonesIndex (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) =
      Γ.graphNorm ^ 2 :=
  Subfactor.jonesIndex_fixedVN_eq_graphNorm_sq Λ h2 hg hne hICC (Or.inl h.2.2.2.2)

/-- A single edge is not the principal graph at index two: the principal graph has a third
vertex, at level two of the tower. -/
theorem not_isPrincipalGraph_fixedVN_edge {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ¬ (GroupVonNeumann.fixedVN Λ).IsPrincipalGraph (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) :=
  fun h => Subfactor.not_isPrincipalGraph_fixedVN_edge Λ h2 hg hne hICC h.2.2.2.2

/-- The line with three vertices pointed at its middle vertex is not the principal graph at
index two: the distinguished vertex is an end of the line. -/
theorem not_isPrincipalGraph_fixedVN_middle {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ¬ (GroupVonNeumann.fixedVN Λ).IsPrincipalGraph (GroupVonNeumann.groupVN (⊤ : Subgroup G))
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 1⟩ : PointedGraph (Fin 3)) :=
  fun h => Subfactor.not_isPrincipalGraph_fixedVN_middle Λ h2 hg hne hICC h.2.2.2.2

/-- **A hyperfinite subfactor of index two with its principal graph.** There are factors `N ⊆ M`
of type II₁ with `M` hyperfinite and `[M : N] = 2` whose principal graph is the line with three
vertices, pointed at an end. -/
theorem exists_isHyperfinite_isPrincipalGraph_line :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), M.IsHyperfiniteB ∧ jonesIndex N M = 2 ∧
        N.IsPrincipalGraph M
          (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
            fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  obtain ⟨H, i1, i2, i3, N, M, hM, hyp, hN, hNM, hidx, hprin, -, -⟩ :=
    Subfactor.exists_isHyperfinite_isPrincipalGraph_line
  refine ⟨H, i1, i2, i3, N, M, hyp, hidx, hN, hM, hNM, ?_, hprin⟩
  rw [hidx]
  exact ENNReal.ofNat_ne_top

/-- **The pair is ordered.** There are factors `N ⊆ M` of type II₁ with a principal graph for
which `M` is not contained in `N`. -/
theorem exists_isPrincipalGraph_not_le :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (V : Type) (Γ : PointedGraph V),
      N.IsPrincipalGraph M Γ ∧ ¬ M ≤ N := by
  obtain ⟨H, i1, i2, i3, N, M, -, hidx, h⟩ := exists_isHyperfinite_isPrincipalGraph_line
  refine ⟨H, i1, i2, i3, N, M, _, _, h, fun hMN => ?_⟩
  have h1 : N = M := le_antisymm h.2.2.1 hMN
  rw [h1, IndexSanity.jonesIndex_self h.2.1.2.2] at hidx
  norm_num at hidx

/-- **The relative commutants of the tower count closed walks.** On the hyperfinite subfactor of
index two given by the even permutations among the finitary permutations of `ℕ`, for `k = 1`
and `k = 2` the space of the vectors `t` of the tensor power `M ⊗_N ⋯ ⊗_N M` with `k` factors
such that `n t = t n` for all `n` in `N`, which is the relative commutant of `N` in the level
`k - 1` of the tower, has as dimension the number of walks of length `2 k` from the base vertex
to itself on every principal graph of the inclusion: `1` and `2`. -/
theorem finrank_central_evenFinitaryPerm_eq_walks {V : Type v} [Fintype V] [DecidableEq V]
    {Γ : PointedGraph V}
    (h : (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm).IsPrincipalGraph
      (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)) Γ)
    (k : ℕ+) (hk : k ≤ 2) :
    Set.finrank ℂ
        {t : Subfactor.TensorPower
            (Subfactor.asSubalgebra (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
                (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm))) k |
          ∀ n : Subfactor.asSubalgebra (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
              (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)),
            ((n : ↥(GroupVonNeumann.groupVN
                  (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)).toSubalgebra) ⊗ₜ[ℂ]
                op (1 : ↥(GroupVonNeumann.groupVN
                  (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)).toSubalgebra)) • t =
              ((1 : ↥(GroupVonNeumann.groupVN
                  (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)).toSubalgebra) ⊗ₜ[ℂ]
                op (n : ↥(GroupVonNeumann.groupVN
                  (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)).toSubalgebra)) • t} =
        (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base ∧
      (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base = 2 ^ ((k : ℕ) - 1) :=
  Subfactor.finrank_central_fixedVN_evenFinitaryPerm_eq_walks (Or.inl h.2.2.2.2) k hk

/-! ### Index three and crossed products by cyclic groups -/

/-- **Index three.** There are factors `N ⊆ M` of type II₁ with `[M : N] = 3` whose principal
graph is the line with five vertices, pointed at an end, and the index `3` is the square of the
norm of every principal graph of `N ⊆ M`. -/
theorem exists_isPrincipalGraph_line_five :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), jonesIndex N M = 3 ∧
        N.IsPrincipalGraph M
          (⟨fun v w : Fin 5 => if v.val + 1 = w.val ∨ w.val + 1 = v.val then 1 else 0,
            fun v w => by simp only [or_comm], 0⟩ : PointedGraph (Fin 5)) ∧
        ∀ (V : Type) (Γ : PointedGraph V), N.IsPrincipalGraph M Γ → Γ.graphNorm ^ 2 = 3 := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hidx, hprin, hnorm, -⟩ :=
    Subfactor.exists_isIIOneFactor_isPrincipalGraph_line_five
  have hfin : jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofNat_ne_top
  exact ⟨H, i1, i2, i3, N, M, hidx, ⟨hN, hM, hNM, hfin, hprin⟩,
    fun V Γ h => (hnorm V Γ h.2.2.2.2).trans hidx⟩

/-- **Crossed products by cyclic groups.** For every `n ≥ 1` there are factors `N ⊆ M` of type
II₁ with `[M : N] = n` whose principal graph is the star with `n` rays, pointed at the end of a
ray. -/
theorem exists_isPrincipalGraph_star (n : ℕ) [NeZero n] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), jonesIndex N M = n ∧
        N.IsPrincipalGraph M
          (⟨fun v w : Option (Fin n) => if v.isSome = w.isSome then 0 else 1,
            fun v w => by simp only [eq_comm], some 0⟩ : PointedGraph (Option (Fin n))) := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hidx, hprin, -⟩ :=
    Subfactor.exists_isIIOneFactor_isPrincipalGraph_star n
  have hfin : jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.natCast_ne_top n
  exact ⟨H, i1, i2, i3, N, M, hidx, hN, hM, hNM, hfin, hprin⟩

/-! ### A factor in the matrices over it -/

/-- **Index `n²`.** Let the von Neumann algebra `R` contain matrix units indexed by `ι` whose
relative commutant `N` in `R` is a factor of type II₁, so that `R` is the algebra of `ι × ι`
matrices over `N`. The principal graph of `N ⊆ R` has two vertices joined by as many edges as
there are indices: the relative commutant of `N` in `R` is a single block of matrices. -/
theorem isPrincipalGraph_unitsCommutant {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor) :
    (MatrixAmplification.unitsCommutant R e).IsPrincipalGraph R
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2)) := by
  refine ⟨hN, MatrixAmplification.isIIOneFactor_of_unitsCommutant he hR hN,
    MatrixAmplification.unitsCommutant_le he, ?_,
    Subfactor.isPrincipalGraph_unitsCommutant he hR hN⟩
  rw [MatrixAmplification.jonesIndex_unitsCommutant he hR hN.2.2]
  exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

/-- A single edge is not the principal graph of a factor in the `ι × ι` matrices over it, unless
`ι` has one element: the number of edges counts. -/
theorem not_isPrincipalGraph_unitsCommutant_edge {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor)
    (hι : Fintype.card ι ≠ 1) :
    ¬ (MatrixAmplification.unitsCommutant R e).IsPrincipalGraph R
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) :=
  fun h => Subfactor.not_isPrincipalGraph_unitsCommutant_edge he hR hN hι h.2.2.2.2

/-- For a factor in the `ι × ι` matrices over it the index `(card ι)²` is the square of the norm
of the principal graph, in any presentation of the graph. -/
theorem jonesIndex_unitsCommutant_eq_graphNorm_sq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor)
    {V : Type v} {Γ : PointedGraph V}
    (h : (MatrixAmplification.unitsCommutant R e).IsPrincipalGraph R Γ) :
    jonesIndex (MatrixAmplification.unitsCommutant R e) R = Γ.graphNorm ^ 2 :=
  Subfactor.jonesIndex_unitsCommutant_eq_graphNorm_sq he hR hN (Or.inl h.2.2.2.2)

/-- **Hyperfinite subfactors of index `n²` with their principal graphs.** For every `n ≥ 1`
there are factors `N ⊆ M` of type II₁ with `M` hyperfinite and `[M : N] = n²` whose principal
graph has two vertices joined by `n` edges. -/
theorem exists_isHyperfinite_isPrincipalGraph_edges (n : ℕ) (hn : n ≠ 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), M.IsHyperfiniteB ∧ jonesIndex N M = (n : ℝ≥0∞) ^ 2 ∧
        N.IsPrincipalGraph M
          (⟨fun v w : Fin 2 => if v = w then 0 else n, fun v w => by simp only [eq_comm], 0⟩ :
            PointedGraph (Fin 2)) := by
  obtain ⟨H, i1, i2, i3, N, M, hM, hyp, hN, hNM, hidx, hprin, -, -⟩ :=
    Subfactor.exists_isHyperfinite_isPrincipalGraph_edges n hn
  refine ⟨H, i1, i2, i3, N, M, hyp, hidx, hN, hM, hNM, ?_, hprin⟩
  rw [hidx]
  exact ENNReal.pow_ne_top (ENNReal.natCast_ne_top _)

/-! ### A crossed product by the symmetric group on three letters -/

/-- **Index six: the principal graph is not the graph of the `M`-`M` and `M`-`N` bimodules.**
There are factors `N ⊆ M` of type II₁ with `[M : N] = 6`, a crossed product by the symmetric
group on three letters, whose principal graph is the star with six rays, pointed at the end of
a ray, and no dual principal graph of `N` in `M`, the graph of the `M`-`M` and `M`-`N`
bimodules, is a principal graph of `N ⊆ M`. -/
theorem exists_isPrincipalGraph_star_permThree :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), jonesIndex N M = 6 ∧
        N.IsPrincipalGraph M
          (⟨fun v w : Option (Equiv.Perm (Fin 3)) => if v.isSome = w.isSome then 0 else 1,
            fun v w => by simp only [eq_comm], some 1⟩ :
            PointedGraph (Option (Equiv.Perm (Fin 3)))) ∧
        ∀ (V : Type) (Γ : PointedGraph V),
          Subfactor.IsDualPrincipalGraph (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) Γ →
            ¬ N.IsPrincipalGraph M Γ := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hidx, hprin, -, -, hne⟩ :=
    Subfactor.exists_isIIOneFactor_isPrincipalGraph_not_isDualPrincipalGraph
  have hfin : jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofNat_ne_top
  exact ⟨H, i1, i2, i3, N, M, hidx, ⟨hN, hM, hNM, hfin, hprin⟩,
    fun V Γ h h' => hne V Γ h'.2.2.2.2 h⟩

/-! ### The principal graph of an inclusion is one pointed graph -/

/-- **Index two: the line pointed at an end is the only principal graph.** There are factors
`N ⊆ M` of type II₁ with `[M : N] = 2` whose principal graph is the line with three vertices,
pointed at an end, and every principal graph of `N ⊆ M` is isomorphic to it as a pointed graph:
it has one vertex for each of the three classes of bimodules and no more, the same edges, and
its base vertex is an end of the line and not the middle vertex. -/
theorem exists_isPrincipalGraph_line_unique :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), jonesIndex N M = 2 ∧
        N.IsPrincipalGraph M
          (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
            fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) ∧
        ∀ (V : Type) (Γ : PointedGraph V), N.IsPrincipalGraph M Γ →
          Γ.Isomorphic
            (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
              fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  obtain ⟨H, i1, i2, i3, N, M, -, hidx, h⟩ := exists_isHyperfinite_isPrincipalGraph_line
  exact ⟨H, i1, i2, i3, N, M, hidx, h, fun V Γ hΓ => isomorphic_of_isPrincipalGraph hΓ h⟩

/-- **Index four: the number of edges is part of the principal graph.** There are factors
`N ⊆ M` of type II₁ with `[M : N] = 4`, a factor in the `2 × 2` matrices over it, whose
principal graph has two vertices joined by two edges, and every principal graph of `N ⊆ M` is
isomorphic to it as a pointed graph: its two vertices are joined by two edges, not by one. -/
theorem exists_isPrincipalGraph_edges_unique :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), jonesIndex N M = 4 ∧
        N.IsPrincipalGraph M
          (⟨fun v w : Fin 2 => if v = w then 0 else 2, fun v w => by simp only [eq_comm], 0⟩ :
            PointedGraph (Fin 2)) ∧
        ∀ (V : Type) (Γ : PointedGraph V), N.IsPrincipalGraph M Γ →
          Γ.Isomorphic
            (⟨fun v w : Fin 2 => if v = w then 0 else 2, fun v w => by simp only [eq_comm], 0⟩ :
              PointedGraph (Fin 2)) := by
  obtain ⟨H, i1, i2, i3, N, M, -, hidx, h⟩ :=
    exists_isHyperfinite_isPrincipalGraph_edges 2 (by norm_num)
  refine ⟨H, i1, i2, i3, N, M, ?_, h, fun V Γ hΓ => isomorphic_of_isPrincipalGraph hΓ h⟩
  rw [hidx]
  norm_num

/-! ### A subfactor whose principal graph is infinite -/

/-- **Index four, infinite depth.** There are factors `N ⊆ M` of type II₁ with `[M : N] = 4`
that have a principal graph, and every principal graph of `N ⊆ M` has infinitely many
vertices. -/
theorem exists_isPrincipalGraph_infinite :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), jonesIndex N M = 4 ∧
        (∃ (V : Type) (Γ : PointedGraph V), N.IsPrincipalGraph M Γ) ∧
        ∀ (V : Type) (Γ : PointedGraph V), N.IsPrincipalGraph M Γ → Infinite V := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hidx, -, ⟨V, Γ, hΓ⟩, hinf⟩ :=
    Subfactor.exists_isIIOneFactor_not_isFiniteDepth
  have hfin : jonesIndex N M ≠ ⊤ := by
    rw [hidx]
    exact ENNReal.ofNat_ne_top
  exact ⟨H, i1, i2, i3, N, M, hidx, ⟨V, Γ, hN, hM, hNM, hfin, hΓ⟩,
    fun V Γ h => hinf V Γ h.2.2.2.2⟩

/-! ### What has no principal graph -/

/-- An inclusion of infinite index has no principal graph. -/
theorem not_isPrincipalGraph_of_jonesIndex_eq_top (h : jonesIndex N M = ⊤) {V : Type v}
    (Γ : PointedGraph V) : ¬ N.IsPrincipalGraph M Γ :=
  fun h' => h'.2.2.2.1 h

/-- A concrete inclusion of factors of type II₁ without a principal graph: the group von Neumann
algebra of the stabiliser of a point in that of the group of all permutations of an infinite
set, which has infinite index. -/
theorem not_isPrincipalGraph_groupVN_stabilizer {α : Type*} [Infinite α] (a : α)
    {V : Type v} (Γ : PointedGraph V) :
    ¬ (GroupVonNeumann.groupVN (MulAction.stabilizer (Equiv.Perm α) a)).IsPrincipalGraph
      (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm α))) Γ :=
  not_isPrincipalGraph_of_jonesIndex_eq_top
    (GroupVonNeumann.jonesIndex_groupVN_stabilizer a).2.2.2 Γ

/-- The pair is ordered: at index two, where `N ≠ M`, the pair `M`, `N` in the wrong order has
no principal graph. -/
theorem not_isPrincipalGraph_groupVN_fixedVN {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) {V : Type v}
    (Γ : PointedGraph V) :
    ¬ (GroupVonNeumann.groupVN (⊤ : Subgroup G)).IsPrincipalGraph
      (GroupVonNeumann.fixedVN Λ) Γ := by
  intro h
  have h1 : GroupVonNeumann.fixedVN Λ = GroupVonNeumann.groupVN (⊤ : Subgroup G) :=
    le_antisymm (GroupVonNeumann.fixedVN_le Λ) h.2.2.1
  have h3 := IndexSanity.jonesIndex_fixedVN Λ h2 hg
  rw [h1, IndexSanity.jonesIndex_self h.1.2.2] at h3
  norm_num at h3

end FactorPrincipalGraphSanity

end VonNeumannAlgebra
