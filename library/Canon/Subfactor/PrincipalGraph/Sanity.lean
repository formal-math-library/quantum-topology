import Canon.Subfactor.PrincipalGraph
import Canon.Lemmas.Subfactor.FiniteGenerators
import Canon.Lemmas.Subfactor.FiniteIndexConverse
import Canon.Lemmas.Subfactor.FiniteIndexModule
import Canon.Lemmas.Subfactor.TrivialInclusion
import Canon.Lemmas.Subfactor.UnitBimodule
import Canon.Lemmas.Subfactor.GradedInclusion
import Canon.Lemmas.Subfactor.GradedInclusionDual
import Canon.Lemmas.Subfactor.ScalarInclusion
import Canon.Lemmas.Subfactor.MatrixInclusion
import Canon.Lemmas.Subfactor.AmplifiedInclusion
import Canon.Lemmas.Subfactor.AmplifiedInclusionDual
import Canon.Lemmas.Subfactor.UnitFamilyInclusion
import Canon.Lemmas.Subfactor.UnitFamilyInclusionDual
import Canon.Lemmas.Subfactor.PrincipalGraphUnique
import Canon.Lemmas.Subfactor.CentralVectors
import Canon.Lemmas.Subfactor.SignTwist
import Canon.Lemmas.Subfactor.SignTwistGraph
import Canon.Lemmas.Subfactor.TwistedInclusion
import Canon.Lemmas.Subfactor.TwistedMatrix
import Canon.Lemmas.Subfactor.TwistedVector
import Canon.Lemmas.LinearAlgebra.FinrankLinearMap
import Canon.Lemmas.VonNeumann.SimpleFactor
import Canon.Subfactor.Witnesses.GroupVonNeumann
import Canon.Subfactor.Witnesses.IndexTwoSubgroup
import Canon.Subfactor.Witnesses.CyclicQuotient
import Canon.Subfactor.Witnesses.EvenPermutations
import Canon.Subfactor.Witnesses.MatrixAmplification
import Canon.Subfactor.Witnesses.MatrixHyperfinite
import Canon.Subfactor.Witnesses.SymmetricWreath
import Canon.Subfactor.Witnesses.TwistedDiagonal
import Canon.Subfactor.Index.Sanity
import Canon.VonNeumann.Hyperfinite
import Canon.PrincipalGraph.Norm.Sanity
import Mathlib.Algebra.Central.Basic
import Mathlib.Algebra.Central.Matrix
import Mathlib.RingTheory.SimpleRing.Field
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Tactic.FinCases

/-!
# Tests for principal graphs

* Isomorphism of labels is an equivalence relation, and the number of edges respects it.
* The principal graph and the dual principal graph are unique up to isomorphism of pointed
  graphs, and every pointed graph isomorphic to one of them is one. Both are bipartite.
* A subalgebra has a principal graph exactly when it is a simple ring and the algebra is finitely
  generated projective over it, and an algebra has a dual principal graph over a subalgebra exactly
  when it is a simple ring and finitely generated projective over the subalgebra. For factors of
  type II₁ this is finite index: an inclusion has a principal graph and a dual principal
  graph exactly when its index is finite, and the permutations that fix a point give one of
  infinite index, with neither and without finite depth.
* The inclusion of a simple ring with centre `ℂ` in itself has a single edge as principal graph
  and as dual principal graph: the complex numbers, matrix algebras, factors of type II₁.
* Inclusions without principal graphs, and graphs that are not the principal graph.
* A crossed product by the group with two elements: for a simple ring `N` with trivial centraliser
  in `M = N + N u`, where the unit `u` normalises `N`, the principal graph and the dual principal
  graph have three vertices on a line and are pointed at an end.
* Subfactors of index two: the fixed points of an automorphism of order two of a group von
  Neumann algebra have these two graphs. This covers a subfactor of the hyperfinite factor of
  type II₁, given by the even permutations among the finitary permutations of `ℕ`, and one in the
  von Neumann algebra of the affine group of the rational line. There the index `2` is the square
  of the norm of both graphs, a single edge is neither the principal graph nor the dual principal
  graph, and the line pointed at the middle is neither of them. The third vertex of the dual
  principal graph is found in `M ⊗_N M` and not in `M`: the tensor powers are needed.
* The scalars in an algebra: in `ℂ × ℂ` the principal graph has three vertices on a line and is
  pointed at the middle, not at an end; in the algebra of all complex sequences the scalars do
  not have finite depth.
* The scalars in a matrix algebra: the principal graph and the dual principal graph have two
  vertices, joined by as many edges as the size of the matrices; a single edge is neither.
* A factor of type II₁ in the matrices over it: the principal graph and the dual principal graph
  have two vertices, joined by as many edges as the size of the matrices; the index is the square
  of their norm, and a single edge is neither of them. The matrices over the von Neumann algebra
  of the finitary permutations of `ℕ` give such subfactors of the hyperfinite factor of type II₁.
* A crossed product by a finite group: for a simple ring `N` with trivial centraliser in
  `M = ⊕ N u g`, where the units `u g` normalise `N`, the principal graph is a star with one ray
  for each `g`, pointed at the end of a ray: as many `N`-`N` bimodules as the order of the group.
  The subfactors of index two above are the case of the group with two elements. For every
  `n ≥ 1` a normal subgroup of the affine group of the rational line with cyclic quotient of
  order `n` gives a subfactor of type II₁ of index `n` whose principal graph is the star with `n`
  rays; the index is the square of the norm of this graph.
* A crossed product by the symmetric group on three letters: the dual principal graph has the
  `M`-`N` bimodule `M` and three `M`-`M` bimodules, one for each irreducible representation of
  the group, joined to `M` by as many edges as its dimension: one, one and two. The wreath
  product of the group of the permutations of `ℕ` by the symmetric group on three letters gives
  such a subfactor of type II₁ of index six: its principal graph is the star with six rays, the
  index is the square of the norm of its dual principal graph, and no pointed graph is both its
  principal graph and its dual principal graph.
* A crossed product by a subgroup that is not normal: for a split extension `G` of a finite
  group `Q`, when every nontrivial element of `G` has infinitely many conjugates under the
  kernel, and a subgroup `H` of order two of `Q` that is not normal, every principal graph of the
  von Neumann algebra of the preimage of `H` in `L(G)` has a vertex at distance at least three
  from the base vertex. It carries an `N`-`M` bimodule that lies in `M ⊗_N M` and not in `M`: the
  tensor powers are needed for the principal graph too. The wreath product of the group of the
  permutations of `ℕ` by the symmetric group on three letters gives such a subfactor of type II₁
  of index three; the line with three vertices is not its principal graph. Its principal graph
  is the line with five vertices, pointed at an end, of norm `√3`, as for every such extension
  by a group `Q` with six elements.
* A subfactor without finite depth: for a simple ring `N` in `M`, an automorphism `Θ` of `M` that
  maps `N` onto itself and an element `w` of `M` with `a w = w Θ(a)` for `a` in `N` whose tensor
  powers over `N` do not vanish, the tensors `w ⊗ ⋯ ⊗ w` generate irreducible `N`-`N` bimodules,
  and no two of them are isomorphic when no power of `Θ` is inner on `N`. The inclusion
  `x ↦ diag(x, θ(x))` of the von Neumann algebra of a normal subgroup of the affine group of the
  rational line in the `2 × 2` matrices over it, with `θ` the conjugation by a homothety, is a
  subfactor of type II₁ of index four of this kind: every principal graph of it has infinitely
  many vertices. In purely algebraic form: for a simple ring `A` and an automorphism `θ` of `A`
  no power of which is inner, the matrices `diag(a, θ(a))` form a simple subalgebra of the
  `2 × 2` matrices over `A`, which are free of rank four over it, with a principal graph and
  without finite depth; the rational functions with the shift `t ↦ t + 1` are an example. Finite
  rank does not give finite depth.
* The dual principal graph of this subfactor of index four: conjugation by `diag(1, λ_t)` is an
  automorphism of the matrices that has no inner power, and for a basis `b i` of `M` over `N`
  with dual basis `d i` the sums `∑ i, b i ⊗ w ⊗ ⋯ ⊗ w ⊗ d i` generate irreducible `M`-`M`
  bimodules in all the tensor powers, pairwise not isomorphic: every dual principal graph has
  infinitely many vertices, as every principal graph has.
* Finite depth means that the principal graph, in any presentation, has finitely many vertices.
* Central vectors and closed walks: the dimension of the space of the vectors `t` of the tensor
  power with `k` factors such that `n t = t n` for all `n` in `N` is the number of walks of
  length `2 k` from the base vertex to itself on the principal graph and on the dual principal
  graph. This is checked for a simple ring in itself and for the scalars in a matrix algebra,
  with any number of factors, and for the crossed product by the group with two elements and the
  subfactors of index two, with one and two factors.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite

universe u v w

/-- A pair of von Neumann algebras `N`, `M` on one Hilbert space, read as a subalgebra of the
algebra `M`: the elements of `M` that lie in `N`. The principal graphs and the depth of a
subfactor `N ≤ M` are those of this subalgebra. -/
abbrev asSubalgebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N M : VonNeumannAlgebra H) : Subalgebra ℂ M.toSubalgebra :=
  Subalgebra.comap M.toSubalgebra.val N.toSubalgebra

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- The principal graph is unique: two pointed graphs that are principal graphs of the same
subalgebra are isomorphic. -/
theorem IsPrincipalGraph.isomorphic {V : Type v} {W : Type w} {Γ : PointedGraph V}
    {Γ' : PointedGraph W} (h : IsPrincipalGraph N Γ) (h' : IsPrincipalGraph N Γ') :
    Γ.Isomorphic Γ' := by
  obtain ⟨-, X, hX, hb⟩ := h
  obtain ⟨-, X', hX', hb'⟩ := h'
  obtain ⟨e, he, hadj⟩ := hX.exists_equiv hX'
  exact ⟨e, hX'.2.1 _ _ (Label.iso_trans (Label.iso_symm (he Γ.base))
    (Label.iso_trans hb (Label.iso_symm hb'))), hadj⟩

/-- The dual principal graph is unique: two pointed graphs that are dual principal graphs of the
same subalgebra are isomorphic. -/
theorem IsDualPrincipalGraph.isomorphic {V : Type v} {W : Type w} {Γ : PointedGraph V}
    {Γ' : PointedGraph W} (h : IsDualPrincipalGraph N Γ) (h' : IsDualPrincipalGraph N Γ') :
    Γ.Isomorphic Γ' := by
  obtain ⟨-, X, hX, hb⟩ := h
  obtain ⟨-, X', hX', hb'⟩ := h'
  obtain ⟨e, he, hadj⟩ := hX.exists_equiv hX'
  exact ⟨e, hX'.2.1 _ _ (Label.iso_trans (Label.iso_symm (he Γ.base))
    (Label.iso_trans hb (Label.iso_symm hb'))), hadj⟩

/-- A pointed graph isomorphic to the principal graph is the principal graph. -/
theorem IsPrincipalGraph.of_isomorphic {V : Type v} {W : Type w} {Γ : PointedGraph V}
    {Γ' : PointedGraph W} (h : IsPrincipalGraph N Γ) (e : Γ.Isomorphic Γ') :
    IsPrincipalGraph N Γ' := by
  obtain ⟨hfin, X, ⟨hirr, hinj, hsurj, hadj⟩, hb⟩ := h
  obtain ⟨e, hbase, he⟩ := e
  refine ⟨hfin, X ∘ e.symm, ⟨fun w => hirr _, fun w w' hww => ?_, fun L hL => ?_, fun w w' => ?_⟩, ?_⟩
  · exact e.symm.injective (hinj _ _ hww)
  · obtain ⟨v, hv⟩ := hsurj L hL
    exact ⟨e v, by simpa using hv⟩
  · have h1 := he (e.symm w) (e.symm w')
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1, hadj]
    rfl
  · simpa [← hbase] using hb

/-- A pointed graph isomorphic to the dual principal graph is the dual principal graph. -/
theorem IsDualPrincipalGraph.of_isomorphic {V : Type v} {W : Type w} {Γ : PointedGraph V}
    {Γ' : PointedGraph W} (h : IsDualPrincipalGraph N Γ) (e : Γ.Isomorphic Γ') :
    IsDualPrincipalGraph N Γ' := by
  obtain ⟨hfin, X, ⟨hirr, hinj, hsurj, hadj⟩, hb⟩ := h
  obtain ⟨e, hbase, he⟩ := e
  refine ⟨hfin, X ∘ e.symm, ⟨fun w => hirr _, fun w w' hww => ?_, fun L hL => ?_, fun w w' => ?_⟩, ?_⟩
  · exact e.symm.injective (hinj _ _ hww)
  · obtain ⟨v, hv⟩ := hsurj L hL
    exact ⟨e v, by simpa using hv⟩
  · have h1 := he (e.symm w) (e.symm w')
    simp only [Equiv.apply_symm_apply] at h1
    rw [h1, hadj]
    rfl
  · simpa [← hbase] using hb

/-- The principal graph is bipartite: its vertices fall into two classes, the `N`-`N` bimodules,
among them the base vertex, and the `N`-`M` bimodules, and no edge joins two vertices of the
same class. -/
theorem IsPrincipalGraph.exists_bipartition {V : Type v} {Γ : PointedGraph V}
    (h : IsPrincipalGraph N Γ) :
    ∃ c : V → Bool, c Γ.base = false ∧ ∀ v w, c v = c w → Γ.adj v w = 0 := by
  obtain ⟨-, X, ⟨-, -, -, hadj⟩, hb⟩ := h
  refine ⟨fun v => (X v).isRight, ?_, fun v w hvw => ?_⟩
  · cases hX : X Γ.base with
    | inl S => exact congrArg Sum.isRight hX
    | inr S =>
      rw [hX] at hb
      exact hb.elim
  · rw [hadj]
    change (X v).isRight = (X w).isRight at hvw
    cases hv : X v with
    | inl S =>
      cases hw : X w with
      | inl T => rfl
      | inr T =>
        rw [hv, hw] at hvw
        exact absurd hvw (by simp)
    | inr S =>
      cases hw : X w with
      | inl T =>
        rw [hv, hw] at hvw
        exact absurd hvw (by simp)
      | inr T => rfl

/-- The dual principal graph is bipartite: its vertices fall into two classes, the `M`-`M`
bimodules, among them the base vertex, and the `M`-`N` bimodules, and no edge joins two vertices
of the same class. -/
theorem IsDualPrincipalGraph.exists_bipartition {V : Type v} {Γ : PointedGraph V}
    (h : IsDualPrincipalGraph N Γ) :
    ∃ c : V → Bool, c Γ.base = false ∧ ∀ v w, c v = c w → Γ.adj v w = 0 := by
  obtain ⟨-, X, ⟨-, -, -, hadj⟩, hb⟩ := h
  refine ⟨fun v => (X v).isLeft, ?_, fun v w hvw => ?_⟩
  · cases hX : X Γ.base with
    | inl S =>
      rw [hX] at hb
      exact hb.elim
    | inr S => exact congrArg Sum.isLeft hX
  · rw [hadj]
    change (X v).isLeft = (X w).isLeft at hvw
    cases hv : X v with
    | inl S =>
      cases hw : X w with
      | inl T => rfl
      | inr T =>
        rw [hv, hw] at hvw
        exact absurd hvw (by simp)
    | inr S =>
      cases hw : X w with
      | inl T =>
        rw [hv, hw] at hvw
        exact absurd hvw (by simp)
      | inr T => rfl

/-- Finite depth is the finiteness of the principal graph, whatever pointed graph presents it:
if `Γ` is the principal graph of `N`, then `N` has finite depth exactly when `Γ` has finitely
many vertices. -/
theorem IsPrincipalGraph.isFiniteDepth_iff {V : Type v} {Γ : PointedGraph V}
    (h : IsPrincipalGraph N Γ) : IsFiniteDepth N ↔ Finite V := by
  constructor
  · rintro ⟨W, hW, Γ', h'⟩
    obtain ⟨e, -, -⟩ := h.isomorphic h'
    exact Finite.of_equiv W e.symm
  · intro hV
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
    exact ⟨Fin n, inferInstance,
      ⟨fun a b => Γ.adj (e.symm a) (e.symm b), fun a b => Γ.adj_comm _ _, e Γ.base⟩,
      h.of_isomorphic ⟨e, rfl, fun v w => by simp⟩⟩

/-! ### The inclusion of an algebra in itself -/

/-- Over `⊤`, restricting the right action of a whole tensor power gives the whole tensor power
again. -/
theorem restrictRight_eq_top {k : ℕ+}
    {S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPower (⊤ : Subalgebra ℂ M) k)} (hS : S = ⊤) :
    restrictRight (⊤ : Subalgebra ℂ M) ⊤ S = ⊤ := by
  subst hS
  exact Submodule.ext fun x => Iff.rfl

/-- For a simple ring `M` with centre `ℂ`, the labels of a graph of bimodules of `M` in itself:
each irreducible label is a whole tensor power, two labels of the same kind are isomorphic, and
two labels of different kinds are joined by exactly one edge. -/
theorem Label.top_facts [IsSimpleRing M] [Algebra.IsCentral ℂ M]
    (S T : SubBimodule (⊤ : Subalgebra ℂ M) ⊤ ⊤)
    (hS : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S.2)
    (hT : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) T.2) :
    Label.Iso (Sum.inl S : Label (⊤ : Subalgebra ℂ M) ⊤) (Sum.inl T) ∧
      Label.Iso (Sum.inr S : Label (⊤ : Subalgebra ℂ M) ⊤) (Sum.inr T) ∧
      Label.edges (Sum.inl S : Label (⊤ : Subalgebra ℂ M) ⊤) (Sum.inr T) = 1 := by
  have hS' := (TensorPowerSucc.isSimpleModule_iff_eq_top S.1.natPred S.2).1 hS
  have hT' := (TensorPowerSucc.isSimpleModule_iff_eq_top T.1.natPred T.2).1 hT
  exact ⟨TensorPowerSucc.nonempty_linearEquiv_of_eq_top hS' hT',
    TensorPowerSucc.nonempty_linearEquiv_of_eq_top hS' hT',
    TensorPowerSucc.finrank_linearMap_of_eq_top (restrictRight_eq_top hT') hS'⟩

/-- For a simple ring `M`, the bimodule `M` is irreducible. -/
theorem isSimpleModule_unitSubBimodule_top [IsSimpleRing M] :
    IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (unitSubBimodule (⊤ : Subalgebra ℂ M) ⊤ ⊤).2 :=
  (TensorPowerSucc.isSimpleModule_iff_eq_top 0 _).2 TensorPowerSucc.span_mk_one_eq_top

/-- The trivial inclusion: for a simple ring `M` with centre `ℂ`, the principal graph of `M` in
itself is a single edge, pointed at one of its ends. -/
theorem isPrincipalGraph_top [IsSimpleRing M] [Algebra.IsCentral ℂ M] :
    IsPrincipalGraph (⊤ : Subalgebra ℂ M)
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  have hU := isSimpleModule_unitSubBimodule_top (M := M)
  refine ⟨finite_and_projective_top, fun v => if v = 0 then Sum.inl (unitSubBimodule ⊤ ⊤ ⊤)
    else Sum.inr (unitSubBimodule ⊤ ⊤ ⊤), ⟨fun v => ?_, fun v w h => ?_, fun L hL => ?_,
    fun v w => ?_⟩, Label.iso_refl _⟩
  · fin_cases v
    · exact hU
    · exact hU
  · fin_cases v <;> fin_cases w
    · rfl
    · exact h.elim
    · exact h.elim
    · rfl
  · cases L with
    | inl S => exact ⟨0, (Label.top_facts S _ hL hU).1⟩
    | inr S => exact ⟨1, (Label.top_facts S _ hL hU).2.1⟩
  · fin_cases v <;> fin_cases w
    · rfl
    · exact (Label.top_facts _ _ hU hU).2.2.symm
    · exact ((Label.edges_comm _ _).trans (Label.top_facts _ _ hU hU).2.2).symm
    · rfl

/-- The trivial inclusion: for a simple ring `M` with centre `ℂ`, the dual principal graph of
`M` in itself is a single edge, pointed at one of its ends. -/
theorem isDualPrincipalGraph_top [IsSimpleRing M] [Algebra.IsCentral ℂ M] :
    IsDualPrincipalGraph (⊤ : Subalgebra ℂ M)
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  have hU := isSimpleModule_unitSubBimodule_top (M := M)
  refine ⟨finite_and_projective_top, fun v => if v = 0 then Sum.inr (unitSubBimodule ⊤ ⊤ ⊤)
    else Sum.inl (unitSubBimodule ⊤ ⊤ ⊤), ⟨fun v => ?_, fun v w h => ?_, fun L hL => ?_,
    fun v w => ?_⟩, Label.iso_refl _⟩
  · fin_cases v
    · exact hU
    · exact hU
  · fin_cases v <;> fin_cases w
    · rfl
    · exact h.elim
    · exact h.elim
    · rfl
  · cases L with
    | inl S => exact ⟨1, (Label.top_facts S _ hL hU).1⟩
    | inr S => exact ⟨0, (Label.top_facts S _ hL hU).2.1⟩
  · fin_cases v <;> fin_cases w
    · rfl
    · exact ((Label.edges_comm _ _).trans (Label.top_facts _ _ hU hU).2.2).symm
    · exact (Label.top_facts _ _ hU hU).2.2.symm
    · rfl

/-- A pointed graph is the principal graph of a simple ring `M` with centre `ℂ` in itself exactly
when it is a single edge pointed at an end. -/
theorem isPrincipalGraph_top_iff [IsSimpleRing M] [Algebra.IsCentral ℂ M] {V : Type v}
    (Γ : PointedGraph V) :
    IsPrincipalGraph (⊤ : Subalgebra ℂ M) Γ ↔
      Γ.Isomorphic (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  refine ⟨fun h => h.isomorphic isPrincipalGraph_top, fun ⟨e, hb, he⟩ => ?_⟩
  refine isPrincipalGraph_top.of_isomorphic ⟨e.symm, ?_, fun v w => ?_⟩
  · rw [← hb, Equiv.symm_apply_apply]
  · have h1 := he (e.symm v) (e.symm w)
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- A pointed graph is the dual principal graph of a simple ring `M` with centre `ℂ` in itself
exactly when it is a single edge pointed at an end. -/
theorem isDualPrincipalGraph_top_iff [IsSimpleRing M] [Algebra.IsCentral ℂ M] {V : Type v}
    (Γ : PointedGraph V) :
    IsDualPrincipalGraph (⊤ : Subalgebra ℂ M) Γ ↔
      Γ.Isomorphic (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  refine ⟨fun h => h.isomorphic isDualPrincipalGraph_top, fun ⟨e, hb, he⟩ => ?_⟩
  refine isDualPrincipalGraph_top.of_isomorphic ⟨e.symm, ?_, fun v w => ?_⟩
  · rw [← hb, Equiv.symm_apply_apply]
  · have h1 := he (e.symm v) (e.symm w)
    simp only [Equiv.apply_symm_apply] at h1
    exact h1.symm

/-- The principal graphs of the complex numbers in themselves are the single edges. -/
theorem isPrincipalGraph_top_complex_iff (V : Type) (Γ : PointedGraph V) :
    IsPrincipalGraph (⊤ : Subalgebra ℂ ℂ) Γ ↔
      Γ.Isomorphic (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) :=
  isPrincipalGraph_top_iff Γ

/-- The dual principal graphs of the complex numbers in themselves are the single edges. -/
theorem isDualPrincipalGraph_top_complex_iff (V : Type) (Γ : PointedGraph V) :
    IsDualPrincipalGraph (⊤ : Subalgebra ℂ ℂ) Γ ↔
      Γ.Isomorphic (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) :=
  isDualPrincipalGraph_top_iff Γ

/-- The algebra of `2 × 2` matrices in itself has a single edge as principal graph. -/
theorem isPrincipalGraph_top_matrix :
    IsPrincipalGraph (⊤ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) :=
  isPrincipalGraph_top

/-- The path with three vertices is not the principal graph of the complex numbers in
themselves. -/
theorem not_isPrincipalGraph_top_complex_path :
    ¬ IsPrincipalGraph (⊤ : Subalgebra ℂ ℂ)
      (PointedGraph.ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 3 => v.val + 1 = w.val)
        0) := by
  intro h
  obtain ⟨e, -, -⟩ := (isPrincipalGraph_top_complex_iff _ _).1 h
  have h1 := Fintype.card_congr e
  simp at h1

/-- A single edge counted twice is not the principal graph of the complex numbers in
themselves. -/
theorem not_isPrincipalGraph_top_complex_double :
    ¬ IsPrincipalGraph (⊤ : Subalgebra ℂ ℂ)
      (⟨fun v w : Fin 2 => if v = w then 0 else 2, by decide, 0⟩ : PointedGraph (Fin 2)) := by
  intro h
  obtain ⟨e, -, he⟩ := (isPrincipalGraph_top_complex_iff _ _).1 h
  have h1 := he 0 1
  have h2 : e 0 ≠ e 1 := fun h3 => by simpa using e.injective h3
  have h3 : ∀ a b : Fin 2, a ≠ b →
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0).adj a b = 1 := by decide
  rw [h3 _ _ h2] at h1
  simp at h1

/-- The trivial inclusion of a simple ring with centre `ℂ` has finite depth. -/
theorem isFiniteDepth_top [IsSimpleRing M] [Algebra.IsCentral ℂ M] :
    IsFiniteDepth (⊤ : Subalgebra ℂ M) :=
  ⟨Fin 2, inferInstance, _, isPrincipalGraph_top⟩

/-! ### Factors of type II₁ -/

/-- A factor of type II₁, as a subfactor of itself, has a single edge as principal graph. -/
theorem isPrincipalGraph_self_of_isIIOneFactor {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor) :
    IsPrincipalGraph (Subalgebra.comap R.toSubalgebra.val R.toSubalgebra)
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  have h : Subalgebra.comap R.toSubalgebra.val R.toSubalgebra = ⊤ :=
    eq_top_iff.2 fun x _ => x.2
  have h1 := hR.isSimpleRing
  have h2 := hR.isCentral
  rw [h]
  exact isPrincipalGraph_top

/-- A factor of type II₁, as a subfactor of itself, has a single edge as dual principal
graph. -/
theorem isDualPrincipalGraph_self_of_isIIOneFactor {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R : VonNeumannAlgebra H) (hR : R.IsIIOneFactor) :
    IsDualPrincipalGraph (Subalgebra.comap R.toSubalgebra.val R.toSubalgebra)
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  have h : Subalgebra.comap R.toSubalgebra.val R.toSubalgebra = ⊤ :=
    eq_top_iff.2 fun x _ => x.2
  have h1 := hR.isSimpleRing
  have h2 := hR.isCentral
  rw [h]
  exact isDualPrincipalGraph_top

/-- The group von Neumann algebra of the permutations of `ℕ`, a factor of type II₁, has finite
depth as a subfactor of itself. -/
theorem isFiniteDepth_groupVN_perm_nat :
    IsFiniteDepth (asSubalgebra (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))
        (GroupVonNeumann.groupVN (⊤ : Subgroup (Equiv.Perm ℕ)))) :=
  ⟨Fin 2, inferInstance, _,
    isPrincipalGraph_self_of_isIIOneFactor _ GroupVonNeumann.isIIOneFactor_groupVN_perm_nat⟩

/-! ### Simplicity -/

/-- A subalgebra with a principal graph is a simple ring. -/
theorem IsPrincipalGraph.isSimpleRing {V : Type v} {Γ : PointedGraph V}
    (h : IsPrincipalGraph N Γ) : IsSimpleRing N := by
  obtain ⟨-, X, ⟨hirr, -, -, -⟩, hb⟩ := h
  have h1 := hirr Γ.base
  refine TensorPowerSucc.isSimpleRing_of_isSimpleModule_span N N ?_
  cases hX : X Γ.base with
  | inl S =>
    rw [hX] at h1 hb
    obtain ⟨f⟩ := hb
    have h2 : IsSimpleModule (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) S.2 := h1
    exact (LinearEquiv.isSimpleModule_iff f).1 h2
  | inr S =>
    rw [hX] at hb
    exact hb.elim

/-- An algebra with a dual principal graph over some subalgebra is a simple ring. -/
theorem IsDualPrincipalGraph.isSimpleRing {V : Type v} {Γ : PointedGraph V}
    (h : IsDualPrincipalGraph N Γ) : IsSimpleRing M := by
  obtain ⟨-, X, ⟨hirr, -, -, -⟩, hb⟩ := h
  have h1 := hirr Γ.base
  refine IsSimpleRing.of_ringEquiv (Subalgebra.topEquiv (R := ℂ) (A := M)).toRingEquiv
    (TensorPowerSucc.isSimpleRing_of_isSimpleModule_span N ⊤ ?_)
  cases hX : X Γ.base with
  | inl S =>
    rw [hX] at hb
    exact hb.elim
  | inr S =>
    rw [hX] at h1 hb
    obtain ⟨f⟩ := hb
    have h2 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S.2 := h1
    exact (LinearEquiv.isSimpleModule_iff f).1 h2

/-- A graph of bimodules with a prescribed irreducible base label exists: its vertices are the
isomorphism classes of the irreducible labels. -/
theorem exists_isLabelling {P : Subalgebra ℂ M} (L₀ : Label N P) (h₀ : L₀.IsIrreducible) :
    ∃ (V : Type u) (Γ : PointedGraph V) (X : V → Label N P),
      IsLabelling N P Γ X ∧ (X Γ.base).Iso L₀ := by
  let s : Setoid {L : Label N P // L.IsIrreducible} :=
    ⟨fun L L' => L.1.Iso L'.1, fun L => Label.iso_refl L.1, fun h => Label.iso_symm h,
      fun h h' => Label.iso_trans h h'⟩
  refine ⟨Quotient s,
    ⟨fun v w => (Quotient.out v).1.edges (Quotient.out w).1, fun v w => Label.edges_comm _ _,
      Quotient.mk s ⟨L₀, h₀⟩⟩,
    fun v => (Quotient.out v).1, ⟨fun v => (Quotient.out v).2, fun v w h => ?_, fun L hL => ?_,
      fun v w => rfl⟩, ?_⟩
  · rw [← Quotient.out_eq v, ← Quotient.out_eq w]
    exact Quotient.sound h
  · exact ⟨Quotient.mk s ⟨L, hL⟩, Label.iso_symm (Quotient.mk_out (s := s) ⟨L, hL⟩)⟩
  · exact Quotient.mk_out (s := s) ⟨L₀, h₀⟩

/-- A subalgebra has a principal graph exactly when it is a simple ring and the algebra is a
finitely generated projective left module over it. -/
theorem exists_isPrincipalGraph_iff :
    (∃ (V : Type u) (Γ : PointedGraph V), IsPrincipalGraph N Γ) ↔
      IsSimpleRing N ∧ Module.Finite N M ∧ Module.Projective N M := by
  constructor
  · rintro ⟨V, Γ, h⟩
    exact ⟨h.isSimpleRing, h.1⟩
  · rintro ⟨hN, hfin⟩
    obtain ⟨V, Γ, X, hX, hb⟩ := exists_isLabelling (N := N) (P := N)
      (Sum.inl (unitSubBimodule N N N))
      (TensorPowerSucc.isSimpleModule_span_of_isSimpleRing N N hN)
    exact ⟨V, Γ, hfin, X, hX, hb⟩

/-- An algebra has a dual principal graph over a subalgebra exactly when it is a simple ring and
is a finitely generated projective left module over the subalgebra. -/
theorem exists_isDualPrincipalGraph_iff :
    (∃ (V : Type u) (Γ : PointedGraph V), IsDualPrincipalGraph N Γ) ↔
      IsSimpleRing M ∧ Module.Finite N M ∧ Module.Projective N M := by
  constructor
  · rintro ⟨V, Γ, h⟩
    exact ⟨h.isSimpleRing, h.1⟩
  · rintro ⟨hM, hfin⟩
    have hT : IsSimpleRing (⊤ : Subalgebra ℂ M) :=
      IsSimpleRing.of_ringEquiv (Subalgebra.topEquiv (R := ℂ) (A := M)).toRingEquiv.symm hM
    obtain ⟨V, Γ, X, hX, hb⟩ := exists_isLabelling (N := N) (P := ⊤)
      (Sum.inr (unitSubBimodule N ⊤ ⊤))
      (TensorPowerSucc.isSimpleModule_span_of_isSimpleRing N ⊤ hT)
    exact ⟨V, Γ, hfin, X, hX, hb⟩

/-- For factors `N ≤ M` of type II₁ the algebraic condition in the definition is finite index:
`M` is a finitely generated projective left module over `N` exactly when `[M : N] < ∞`, and
finite generation alone already makes the index finite. -/
theorem finite_asSubalgebra_iff_jonesIndex_ne_top {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R S : VonNeumannAlgebra H)
    (hS : S.IsIIOneFactor) (hRS : R ≤ S) :
    (Module.Finite (asSubalgebra R S) S.toSubalgebra ∧
        Module.Projective (asSubalgebra R S) S.toSubalgebra ↔
      VonNeumannAlgebra.jonesIndex R S ≠ ⊤) ∧
      (Module.Finite (asSubalgebra R S) S.toSubalgebra ↔
        VonNeumannAlgebra.jonesIndex R S ≠ ⊤) :=
  have h := VonNeumannAlgebra.jonesIndex_ne_top_of_finite_comap hS.1 hRS hS.2.2.choose_spec
  have h' := VonNeumannAlgebra.finite_and_projective_comap_of_jonesIndex_ne_top hRS
  ⟨⟨fun hm => h hm.1, h'⟩, ⟨h, fun hi => (h' hi).1⟩⟩

/-- The subfactors with principal graphs are those of finite index: for factors `N ≤ M` of type
II₁ on one Hilbert space, some pointed graph is the principal graph of `N` in `M` exactly when
`[M : N] < ∞`, and the same holds for the dual principal graph. By `IsPrincipalGraph.isomorphic`
and `IsDualPrincipalGraph.isomorphic` each of them is unique up to isomorphism. -/
theorem exists_isPrincipalGraph_iff_jonesIndex_ne_top {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R S : VonNeumannAlgebra H)
    (hR : R.IsIIOneFactor) (hS : S.IsIIOneFactor) (hRS : R ≤ S) :
    ((∃ (V : Type u) (Γ : PointedGraph V), IsPrincipalGraph (asSubalgebra R S) Γ) ↔
        VonNeumannAlgebra.jonesIndex R S ≠ ⊤) ∧
      ((∃ (V : Type u) (Γ : PointedGraph V), IsDualPrincipalGraph (asSubalgebra R S) Γ) ↔
        VonNeumannAlgebra.jonesIndex R S ≠ ⊤) := by
  rw [exists_isPrincipalGraph_iff, exists_isDualPrincipalGraph_iff,
    (finite_asSubalgebra_iff_jonesIndex_ne_top R S hS hRS).1]
  exact ⟨and_iff_right (hR.isSimpleRing_comap hRS), and_iff_right hS.isSimpleRing⟩

/-- Every subfactor of finite index has a principal graph and a dual principal graph. -/
theorem exists_isPrincipalGraph_of_isIIOneFactor {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R S : VonNeumannAlgebra H)
    (hR : R.IsIIOneFactor) (hS : S.IsIIOneFactor) (hRS : R ≤ S)
    (hind : VonNeumannAlgebra.jonesIndex R S ≠ ⊤) :
    (∃ (V : Type u) (Γ : PointedGraph V),
        IsPrincipalGraph (asSubalgebra R S) Γ) ∧
      ∃ (V : Type u) (Γ : PointedGraph V),
        IsDualPrincipalGraph (asSubalgebra R S) Γ :=
  have h := exists_isPrincipalGraph_iff_jonesIndex_ne_top R S hR hS hRS
  ⟨h.1.2 hind, h.2.2 hind⟩

/-- A subfactor of infinite index has no graph: for factors `N ≤ M` of type II₁ with
`[M : N] = ∞` no pointed graph on any vertex type is the principal graph or the dual principal
graph, and `N` does not have finite depth. -/
theorem not_isPrincipalGraph_of_jonesIndex_eq_top {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (R S : VonNeumannAlgebra H)
    (hS : S.IsIIOneFactor) (hRS : R ≤ S) (hind : VonNeumannAlgebra.jonesIndex R S = ⊤) :
    (∀ (V : Type v) (Γ : PointedGraph V), ¬ IsPrincipalGraph (asSubalgebra R S) Γ ∧
        ¬ IsDualPrincipalGraph (asSubalgebra R S) Γ) ∧
      ¬ IsFiniteDepth (asSubalgebra R S) := by
  have h : ¬ (Module.Finite (asSubalgebra R S) S.toSubalgebra ∧
      Module.Projective (asSubalgebra R S) S.toSubalgebra) := fun h =>
    (finite_asSubalgebra_iff_jonesIndex_ne_top R S hS hRS).1.1 h hind
  exact ⟨fun V Γ => ⟨fun hΓ => h hΓ.1, fun hΓ => h hΓ.1⟩, fun ⟨_, _, _, hΓ⟩ => h hΓ.1⟩

/-- A subfactor of type II₁ of infinite index, without principal graphs and without finite
depth: the von Neumann algebra of the permutations of `ℕ` that fix a point, in that of all
permutations. -/
theorem exists_isIIOneFactor_infiniteIndex :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = ⊤ ∧
        (∀ (V : Type) (Γ : PointedGraph V), ¬ IsPrincipalGraph (asSubalgebra N M) Γ ∧
            ¬ IsDualPrincipalGraph (asSubalgebra N M) Γ) ∧
          ¬ IsFiniteDepth (asSubalgebra N M) := by
  obtain ⟨hN, hM, hNM, hind⟩ := GroupVonNeumann.jonesIndex_groupVN_stabilizer (0 : ℕ)
  exact ⟨_, inferInstance, inferInstance, inferInstance, _, _, hN, hM, hNM, hind,
    not_isPrincipalGraph_of_jonesIndex_eq_top _ _ hM hNM hind⟩

/-- The product `ℂ × ℂ` is not a simple ring. -/
theorem not_isSimpleRing_prod : ¬ IsSimpleRing (ℂ × ℂ) := by
  intro h
  have h1 := (isSimpleRing_iff_isField (ℂ × ℂ)).1 h
  obtain ⟨b, hb⟩ := h1.mul_inv_cancel (a := ((1, 0) : ℂ × ℂ)) (by simp)
  have h2 := congrArg Prod.snd hb
  simp at h2

/-- The algebra `ℂ × ℂ`, which is not a simple ring, has no principal graph in itself. -/
theorem not_isPrincipalGraph_top_prod {V : Type v} (Γ : PointedGraph V) :
    ¬ IsPrincipalGraph (⊤ : Subalgebra ℂ (ℂ × ℂ)) Γ := fun h =>
  not_isSimpleRing_prod (IsSimpleRing.of_ringEquiv
    (Subalgebra.topEquiv (R := ℂ) (A := ℂ × ℂ)).toRingEquiv h.isSimpleRing)

/-- The algebra `ℂ × ℂ`, which is not a simple ring, has no dual principal graph over the
scalars. -/
theorem not_isDualPrincipalGraph_bot_prod {V : Type v} (Γ : PointedGraph V) :
    ¬ IsDualPrincipalGraph (⊥ : Subalgebra ℂ (ℂ × ℂ)) Γ := fun h =>
  not_isSimpleRing_prod h.isSimpleRing

/-- The algebra `ℂ × ℂ` does not have finite depth in itself, for want of a principal graph. -/
theorem not_isFiniteDepth_top_prod : ¬ IsFiniteDepth (⊤ : Subalgebra ℂ (ℂ × ℂ)) :=
  fun ⟨_, _, Γ, h⟩ => not_isPrincipalGraph_top_prod Γ h

/-! ### A crossed product by the group with two elements -/

/-- The principal graph of a crossed product by an outer automorphism of order two, in algebraic
form. Let `N` be a simple ring with trivial centraliser in `M`, and `u` a unit of `M` outside `N`
that normalises `N`, with `M = N + N u`. Then the principal graph of `N` in `M` is the graph
with three vertices on a line, pointed at an end: the base vertex is the bimodule `N`, the middle
vertex is the `N`-`M` bimodule `M`, and the third vertex is the `N`-`N` bimodule `N u`. -/
theorem isPrincipalGraph_of_normalizing_unit (N : Subalgebra ℂ M) (hN : IsSimpleRing N) (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    IsPrincipalGraph N
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  refine ⟨finite_and_projective_of_normalizing_unit N u hdec fun a ha b hb h =>
    eq_zero_of_add_mul_unit_eq_zero hN u hu' hnot ha hb h, fun v => match v with
    | 0 => Sum.inl (unitSubBimodule N N N)
    | 1 => Sum.inr ⟨1, ⊤⟩
    | 2 => Sum.inl ⟨1, Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.incl N 0 (↑u : M)}⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨LinearEquiv.refl _ _⟩⟩
  · intro v
    fin_cases v
    · exact isSimpleModule_span_mk_one hN
    · exact isSimpleModule_top_tensorPower_zero hN u hu hu' hdec hnot hcent le_rfl le_top
        (Or.inr rfl)
    · exact isSimpleModule_span_incl_unit hN u hu hu'
  · intro v w h
    fin_cases v <;> fin_cases w
    · rfl
    · exact h.elim
    · exact (not_nonempty_linearEquiv_span_mk_one_span_incl_unit hN u hu hu' hnot hcent h).elim
    · exact h.elim
    · rfl
    · exact h.elim
    · obtain ⟨e⟩ := h
      exact (not_nonempty_linearEquiv_span_mk_one_span_incl_unit hN u hu hu' hnot hcent
        ⟨e.symm⟩).elim
    · exact h.elim
    · rfl
  · rintro (⟨k, S⟩ | ⟨k, S⟩) hL
    · rcases nonempty_linearEquiv_span_of_isSimpleModule hN u hu hu' hdec hnot S hL with h | h
      · exact ⟨0, h⟩
      · exact ⟨2, h⟩
    · exact ⟨1, nonempty_linearEquiv_top_of_isSimpleModule hN u hu hu' hdec hnot hcent S hL⟩
  · intro v w
    fin_cases v <;> fin_cases w
    · rfl
    · exact (finrank_linearMap_span_mk_one hN u hu hu' hdec hnot hcent _ rfl).symm
    · rfl
    · exact (finrank_linearMap_span_mk_one hN u hu hu' hdec hnot hcent _ rfl).symm
    · rfl
    · exact (finrank_linearMap_span_incl_unit hN u hu hu' hdec hnot hcent _ rfl).symm
    · rfl
    · exact (finrank_linearMap_span_incl_unit hN u hu hu' hdec hnot hcent _ rfl).symm
    · rfl

/-- A simple ring `N` with trivial centraliser in `M = N + N u`, for a unit `u` outside `N` that
normalises `N`, has finite depth: its principal graph has three vertices. -/
theorem isFiniteDepth_of_normalizing_unit (N : Subalgebra ℂ M) (hN : IsSimpleRing N) (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    IsFiniteDepth N :=
  ⟨Fin 3, inferInstance, _, isPrincipalGraph_of_normalizing_unit N hN u hu hu' hdec hnot hcent⟩

/-- The dual principal graph of a crossed product by an outer automorphism of order two, in
algebraic form. Let `N` be a simple ring with trivial centraliser in `M`, and `u` a unit of `M`
outside `N` that normalises `N`, with `M = N + N u`. Then the dual principal graph of `N` in `M`
is the graph with three vertices on a line, pointed at an end: the base vertex is the `M`-`M`
bimodule `M`, the middle vertex is the `M`-`N` bimodule `M`, and the third vertex is the `M`-`M`
sub-bimodule of `M ⊗_N M` generated by `1 ⊗ 1 - u ⊗ u⁻¹`. -/
theorem isDualPrincipalGraph_of_normalizing_unit (N : Subalgebra ℂ M) (hN : IsSimpleRing N)
    (u : Mˣ) (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    IsDualPrincipalGraph N
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  refine ⟨finite_and_projective_of_normalizing_unit N u hdec fun a ha b hb h =>
    eq_zero_of_add_mul_unit_eq_zero hN u hu' hnot ha hb h, fun v => match v with
    | 0 => Sum.inr ⟨1, ⊤⟩
    | 1 => Sum.inl ⟨1, ⊤⟩
    | 2 => Sum.inr ⟨2, Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk N 1 1 - ((↑u : M) ⊗ₜ[ℂ] op (↑u⁻¹ : M)) • TensorPowerSucc.mk N 1 1}⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro v
    fin_cases v
    · exact isSimpleModule_top_tensorPower_zero hN u hu hu' hdec hnot hcent le_top le_top
        (Or.inl rfl)
    · exact isSimpleModule_top_tensorPower_zero hN u hu hu' hdec hnot hcent le_top le_rfl
        (Or.inl rfl)
    · exact isSimpleModule_span_mk_one_sub hN u hu hu' hdec hnot hcent
  · intro v w h
    fin_cases v <;> fin_cases w
    · rfl
    · exact h.elim
    · exact (not_nonempty_linearEquiv_top_span_mk_one_sub hN u hu hu' hdec hnot hcent h).elim
    · exact h.elim
    · rfl
    · exact h.elim
    · obtain ⟨e⟩ := h
      exact (not_nonempty_linearEquiv_top_span_mk_one_sub hN u hu hu' hdec hnot hcent
        ⟨e.symm⟩).elim
    · exact h.elim
    · rfl
  · rintro (⟨k, S⟩ | ⟨k, S⟩) hL
    · exact ⟨1, nonempty_linearEquiv_top_left_of_isSimpleModule hN u hu hu' hdec hnot hcent S hL⟩
    · rcases nonempty_linearEquiv_top_or_span_of_isSimpleModule hN u hu hu' hdec hnot hcent S hL
        with h | h
      · exact ⟨0, h⟩
      · exact ⟨2, h⟩
  · intro v w
    fin_cases v <;> fin_cases w
    · rfl
    · exact (finrank_linearMap_top_top hcent _ rfl).symm
    · rfl
    · exact (finrank_linearMap_top_top hcent _ rfl).symm
    · rfl
    · exact (finrank_linearMap_span_mk_one_sub hN u hu hu' hdec hnot hcent _ rfl).symm
    · rfl
    · exact (finrank_linearMap_span_mk_one_sub hN u hu hu' hdec hnot hcent _ rfl).symm
    · rfl
  · exact ⟨LinearEquiv.ofEq _ _ (Submodule.eq_top_iff'.2 fun x =>
      (TensorPowerSucc.mem_span_mk_one_iff N ⊤ x).2 Algebra.mem_top).symm⟩

/-- For a crossed product by an outer automorphism of order two, the line with three vertices
pointed at the middle is not the dual principal graph: the base vertex is the `M`-`M` bimodule
`M`, at an end. -/
theorem not_isDualPrincipalGraph_of_normalizing_unit_middle (N : Subalgebra ℂ M)
    (hN : IsSimpleRing N) (u : Mˣ) (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N)
    (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    ¬ IsDualPrincipalGraph N
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 1⟩ : PointedGraph (Fin 3)) := by
  intro h
  obtain ⟨f, hb, hf⟩ :=
    (isDualPrincipalGraph_of_normalizing_unit N hN u hu hu' hdec hnot hcent).isomorphic h
  have h1 := hf 0 2
  have h2 : f 2 ≠ 1 := fun h3 => by
    have h4 := f.injective (h3.trans hb.symm)
    simp at h4
  have key : ∀ x : Fin 3, x ≠ 1 →
      (if (1 : Fin 3).val + x.val = 1 ∨ (1 : Fin 3).val + x.val = 3 then 1 else 0) = 1 := by
    decide
  change (if (f 0).val + (f 2).val = 1 ∨ (f 0).val + (f 2).val = 3 then 1 else 0) = 0 at h1
  have hb' : f 0 = 1 := hb
  rw [hb', key _ h2] at h1
  exact one_ne_zero h1

/-- In a labelling of the dual principal graph, the base vertex is the only vertex whose label is
isomorphic to an `M`-`M` sub-bimodule of `M` itself. -/
theorem IsLabelling.eq_base_of_iso_one {V : Type v} {Γ : PointedGraph V} {X : V → Label N ⊤}
    (hX : IsLabelling N ⊤ Γ X) (hb : (X Γ.base).Iso (Sum.inr (unitSubBimodule N ⊤ ⊤))) {v : V}
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPower N 1))
    (h : (X v).Iso (Sum.inr ⟨1, S⟩)) : v = Γ.base := by
  obtain ⟨hirr, hinj, -, -⟩ := hX
  -- the unit sub-bimodule is the whole of `M`, and it is simple
  have htop : (unitSubBimodule N ⊤ ⊤).2 = ⊤ :=
    Submodule.eq_top_iff'.2 fun x => (TensorPowerSucc.mem_span_mk_one_iff N ⊤ x).2 Algebra.mem_top
  have hsimple : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (unitSubBimodule N ⊤ ⊤).2 := by
    have h1 := hirr Γ.base
    cases hXb : X Γ.base with
    | inl T =>
      rw [hXb] at hb
      exact hb.elim
    | inr T =>
      rw [hXb] at h1 hb
      obtain ⟨f⟩ := hb
      have h2 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) T.2 := h1
      exact (LinearEquiv.isSimpleModule_iff f).1 h2
  -- the label of `v` is simple, so `S` is simple
  have hS : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S := by
    have h1 := hirr v
    cases hXv : X v with
    | inl T =>
      rw [hXv] at h
      exact h.elim
    | inr T =>
      rw [hXv] at h1 h
      obtain ⟨f⟩ := h
      have h2 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) T.2 := h1
      exact (LinearEquiv.isSimpleModule_iff f).1 h2
  -- a simple submodule of a simple module is the whole module
  have hST : S = (unitSubBimodule N ⊤ ⊤).2 := by
    rw [htop]
    rw [htop] at hsimple
    have h3 : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        (TensorPower N 1) :=
      (LinearEquiv.isSimpleModule_iff (Submodule.topEquiv (R := ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ]
        (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (M := TensorPower N 1))).1 hsimple
    rcases eq_bot_or_eq_top S with h4 | h4
    · exact absurd h4 ((Submodule.nontrivial_iff_ne_bot).1 (IsSimpleModule.nontrivial
        (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S))
    · exact h4
  refine hinj v Γ.base (Label.iso_trans h (Label.iso_symm ?_))
  rw [hST]
  exact hb

/-- The dual principal graph needs the tensor powers. If the line with three vertices, pointed at
an end, is the dual principal graph, as it is for a crossed product by an outer automorphism of
order two, then every labelling puts at the far end an `M`-`M` sub-bimodule of a tensor power
`M ⊗_N ⋯ ⊗_N M` with at least two factors: the sub-bimodules of `M` itself do not suffice. -/
theorem IsLabelling.exists_one_lt_of_line {X : Fin 3 → Label N ⊤}
    (hX : IsLabelling N ⊤ (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1
      else 0, fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) X)
    (hb : (X 0).Iso (Sum.inr (unitSubBimodule N ⊤ ⊤))) :
    ∃ (k : ℕ+) (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      (TensorPower N k)), 1 < k ∧ X 2 = Sum.inr ⟨k, S⟩ := by
  have hadj := hX.2.2.2
  have h01 : (1 : ℕ) = (X 0).edges (X 1) := hadj 0 1
  have h12 : (1 : ℕ) = (X 1).edges (X 2) := hadj 1 2
  cases hX0 : X 0 with
  | inl T =>
    rw [hX0] at hb
    exact hb.elim
  | inr T0 =>
    cases hX1 : X 1 with
    | inr T =>
      rw [hX0, hX1] at h01
      exact absurd h01 one_ne_zero
    | inl T1 =>
      cases hX2 : X 2 with
      | inl T =>
        rw [hX1, hX2] at h12
        exact absurd h12 one_ne_zero
      | inr T2 =>
        obtain ⟨k, S⟩ := T2
        refine ⟨k, S, lt_of_le_of_ne one_le fun hk => ?_, rfl⟩
        subst hk
        have h3 : (2 : Fin 3) = 0 :=
          hX.eq_base_of_iso_one hb S (by rw [hX2]; exact Label.iso_refl _)
        exact absurd h3 (by decide)

/-- The principal graphs of the fixed points of an automorphism of order two. Let `Λ` be a
subgroup of index two of a group `G` such that every nontrivial element of `G` has infinitely
many conjugates under `Λ`, and let `N` be the fixed points of the automorphism of the von Neumann
algebra `M` of `G` that changes the sign of the translations by the elements outside `Λ`. Then
the principal graph and the dual principal graph of `N` in `M` are the graph with three vertices
on a line, pointed at an end. -/
theorem isPrincipalGraph_fixedVN {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    IsPrincipalGraph
        (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
        (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
          fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) ∧
      IsDualPrincipalGraph
        (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
        (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
          fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  obtain ⟨u, h3, h4, h5, h6, h7⟩ := GroupVonNeumann.exists_unit_comap_fixedVN Λ h2 hg hICC
  have hN := GroupVonNeumann.isSimpleRing_comap_fixedVN Λ
    (GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC)
  exact ⟨isPrincipalGraph_of_normalizing_unit _ hN u h3 h4 h5 h6 h7,
    isDualPrincipalGraph_of_normalizing_unit _ hN u h3 h4 h5 h6 h7⟩

/-- The graph with three vertices on a line has norm `√2`. -/
theorem graphNorm_line :
    (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
      fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)).graphNorm =
      ENNReal.ofReal (Real.sqrt 2) := by
  refine PointedGraph.graphNorm_eq_of_pos_eigenvector _
    (fun v => if v = 1 then Real.sqrt 2 else 1) (fun v => ?_) (fun v => ?_)
  · split_ifs
    · exact Real.sqrt_pos.2 two_pos
    · exact one_pos
  · have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    fin_cases v
    · simp [Fin.sum_univ_three]
    · simp [Fin.sum_univ_three, h2]
      norm_num
    · simp [Fin.sum_univ_three]

/-- The index is the square of the norm of the principal graphs, for the fixed points `N` of an
automorphism of order two of a group von Neumann algebra `M`: every pointed graph that is the
principal graph or the dual principal graph of `N` in `M` has the square of its norm equal to
the index `[M : N] = 2`. -/
theorem jonesIndex_fixedVN_eq_graphNorm_sq {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) {V : Type v}
    {Γ : PointedGraph V}
    (h : IsPrincipalGraph
          (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G))) Γ ∨
        IsDualPrincipalGraph
          (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G))) Γ) :
    VonNeumannAlgebra.jonesIndex (GroupVonNeumann.fixedVN Λ)
      (GroupVonNeumann.groupVN (⊤ : Subgroup G)) = Γ.graphNorm ^ 2 := by
  obtain ⟨h3, h4⟩ := isPrincipalGraph_fixedVN Λ h2 hg hne hICC
  have h5 : Γ.graphNorm = ENNReal.ofReal (Real.sqrt 2) := by
    rcases h with h | h
    · rw [(h.isomorphic h3).graphNorm_eq, graphNorm_line]
    · rw [(h.isomorphic h4).graphNorm_eq, graphNorm_line]
  rw [VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN Λ h2 hg, h5,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num)]
  exact (ENNReal.ofReal_ofNat 2).symm

/-- A single edge is not the principal graph of the fixed points of an automorphism of order two
of a group von Neumann algebra. -/
theorem not_isPrincipalGraph_fixedVN_edge {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ¬ IsPrincipalGraph
      (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  intro h
  obtain ⟨e, -, -⟩ := h.isomorphic (isPrincipalGraph_fixedVN Λ h2 hg hne hICC).1
  have h1 := Fintype.card_congr e
  simp at h1

/-- A single edge is not the dual principal graph of the fixed points of an automorphism of order
two of a group von Neumann algebra: the dual principal graph has a third vertex, an irreducible
`M`-`M` sub-bimodule of `M ⊗_N M` that does not occur in `M`. -/
theorem not_isDualPrincipalGraph_fixedVN_edge {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ¬ IsDualPrincipalGraph
      (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  intro h
  obtain ⟨e, -, -⟩ := h.isomorphic (isPrincipalGraph_fixedVN Λ h2 hg hne hICC).2
  have h1 := Fintype.card_congr e
  simp at h1

/-- The graph with three vertices on a line, pointed at the middle, is not the principal graph
of the fixed points of an automorphism of order two of a group von Neumann algebra: the base
vertex of the principal graph is an end of the line. -/
theorem not_isPrincipalGraph_fixedVN_middle {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ¬ IsPrincipalGraph
      (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 1⟩ : PointedGraph (Fin 3)) := by
  intro h
  obtain ⟨e, hbase, he⟩ := h.isomorphic (isPrincipalGraph_fixedVN Λ h2 hg hne hICC).1
  have key : ∀ x : Fin 3, (if (0 : Fin 3).val + x.val = 1 ∨ (0 : Fin 3).val + x.val = 3 then 1
      else 0 : ℕ) = 1 → x = 1 := by decide
  have h3 := he 1 0
  have h4 := he 1 2
  have hb : e 1 = 0 := hbase
  rw [hb] at h3 h4
  have h5 := (key (e 0) h3).trans (key (e 2) h4).symm
  exact absurd (e.injective h5) (by decide)

/-- The graph with three vertices on a line, pointed at the middle, is not the dual principal
graph of the fixed points of an automorphism of order two of a group von Neumann algebra: the
base vertex of the dual principal graph is an end of the line. -/
theorem not_isDualPrincipalGraph_fixedVN_middle {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    ¬ IsDualPrincipalGraph
      (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 1⟩ : PointedGraph (Fin 3)) := by
  obtain ⟨u, h3, h4, h5, h6, h7⟩ := GroupVonNeumann.exists_unit_comap_fixedVN Λ h2 hg hICC
  exact not_isDualPrincipalGraph_of_normalizing_unit_middle _
    (GroupVonNeumann.isSimpleRing_comap_fixedVN Λ
      (GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC)) u h3 h4 h5 h6 h7

/-- A subfactor of index two and its principal graphs. In the von Neumann algebra `M` of the
affine group of the rational line, let `N` be the fixed points of the automorphism of order two
that changes the sign of the translations by the maps `x ↦ a x + b` with `a < 0`. Both are
factors of type II₁, `M` is the crossed product of `N` by the group with two elements, and the
principal graph and the dual principal graph of `N` in `M` are the graph with three vertices on
a line, pointed at an end. In particular the subfactor has finite depth. -/
theorem exists_isIIOneFactor_isPrincipalGraph_line :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        IsPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
            fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) ∧
        IsDualPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
            fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) ∧
        IsFiniteDepth (asSubalgebra N M) := by
  obtain ⟨h1, h2⟩ := isPrincipalGraph_fixedVN GroupVonNeumann.posAffine
    (fun _ _ ha hb => GroupVonNeumann.mul_mem_posAffine_of_notMem ha hb)
    GroupVonNeumann.homothety_neg_one_notMem_posAffine GroupVonNeumann.exists_mem_posAffine_ne_one
    GroupVonNeumann.infinite_conj_posAffine
  exact ⟨GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ), inferInstance, inferInstance, inferInstance,
    GroupVonNeumann.fixedVN GroupVonNeumann.posAffine, GroupVonNeumann.groupVN ⊤,
    GroupVonNeumann.isIIOneFactor_fixedVN_posAffine, GroupVonNeumann.isIIOneFactor_groupVN_affine,
    GroupVonNeumann.fixedVN_le _, h1, h2, Fin 3, inferInstance, _, h1⟩

/-- A hyperfinite subfactor of index two with its principal graphs. In the von Neumann algebra
`M` of the group of finitary permutations of `ℕ`, which is a hyperfinite factor of type II₁, let
`N` be the fixed points of the automorphism of order two that changes the sign of the
translations by the odd permutations. Then `N` is a factor of type II₁ of index `[M : N] = 2`,
the principal graph and the dual principal graph of `N` in `M` are the graph with three vertices
on a line, pointed at an end, and the subfactor has finite depth. -/
theorem exists_isHyperfinite_isPrincipalGraph_line :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧ N.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = 2 ∧
        IsPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
            fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) ∧
        IsDualPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
            fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) ∧
        IsFiniteDepth (asSubalgebra N M) := by
  have h2 : ∀ a b : ↥GroupVonNeumann.finitaryPerm, a ∉ GroupVonNeumann.evenFinitaryPerm →
      b ∉ GroupVonNeumann.evenFinitaryPerm → a * b ∈ GroupVonNeumann.evenFinitaryPerm :=
    fun _ _ ha hb => GroupVonNeumann.mul_mem_evenFinitaryPerm_of_notMem ha hb
  have hg := GroupVonNeumann.swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide)
  obtain ⟨h3, h4⟩ := isPrincipalGraph_fixedVN GroupVonNeumann.evenFinitaryPerm h2 hg
    GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm
  exact ⟨GroupVonNeumann.GroupL2 ↥GroupVonNeumann.finitaryPerm, inferInstance, inferInstance,
    inferInstance, GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm,
    GroupVonNeumann.groupVN ⊤, GroupVonNeumann.isIIOneFactor_groupVN_top_finitaryPerm,
    ⟨fun n => GroupVonNeumann.groupSpan
        ((GroupVonNeumann.permBelow n).subgroupOf GroupVonNeumann.finitaryPerm),
      GroupVonNeumann.groupSpan_subgroupOf_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_subgroupOf_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_top_finitaryPerm⟩,
    GroupVonNeumann.isIIOneFactor_fixedVN_evenFinitaryPerm, GroupVonNeumann.fixedVN_le _,
    VonNeumannAlgebra.IndexSanity.jonesIndex_fixedVN _ h2 hg, h3, h4, Fin 3, inferInstance, _, h3⟩

/-- On this hyperfinite subfactor the index is the square of the norm of the principal graph and
of the dual principal graph, in any presentation of these graphs. -/
theorem jonesIndex_fixedVN_evenFinitaryPerm_eq_graphNorm_sq {V : Type v} {Γ : PointedGraph V}
    (h : IsPrincipalGraph
          (asSubalgebra (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
              (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm))) Γ ∨
        IsDualPrincipalGraph
          (asSubalgebra (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
              (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm))) Γ) :
    VonNeumannAlgebra.jonesIndex (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
      (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm)) =
      Γ.graphNorm ^ 2 :=
  jonesIndex_fixedVN_eq_graphNorm_sq GroupVonNeumann.evenFinitaryPerm
    (fun _ _ ha hb => GroupVonNeumann.mul_mem_evenFinitaryPerm_of_notMem ha hb)
    (GroupVonNeumann.swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide))
    GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm h

/-! ### The scalars in an algebra -/

/-- Between the line of an element `e` that right multiplication maps to its multiples, seen as
a bimodule over the scalars on both sides, and the bimodule of the scalars there is one edge. -/
theorem Label.edges_line_unit [Nontrivial M] (e : M) (h : ∀ m : M, ∃ c : ℂ, e * m = c • e)
    (he : e ≠ 0) :
    Label.edges (Sum.inr ⟨1, TensorPowerSucc.lineOf e h⟩ : Label (⊥ : Subalgebra ℂ M) ⊥)
      (Sum.inl (unitSubBimodule ⊥ ⊥ ⊥)) = 1 := by
  refine finrank_linearMap_eq_one_of_smul_eq
    (E := ↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
    (⟨TensorPowerSucc.incl (⊥ : Subalgebra ℂ M) 0 e, TensorPowerSucc.incl_mem_lineOf e h⟩ :
      restrictRight (⊥ : Subalgebra ℂ M) ⊥ (k := 1) (TensorPowerSucc.lineOf e h))
    (⟨TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1, Submodule.subset_span rfl⟩ :
      Submodule.span (↥(⊥ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊥ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1})
    (fun x' => ?_) (fun y' => ?_) (fun h0 => ?_) (fun h0 => ?_) (fun ε => ?_)
  · obtain ⟨c, hc⟩ := x'.2
    exact ⟨c, Subtype.ext hc⟩
  · obtain ⟨c, hc⟩ := (TensorPowerSucc.mem_span_mk_one_bot_iff _).1 y'.2
    exact ⟨c, Subtype.ext hc⟩
  · exact he (TensorPowerSucc.incl_zero_injective
      ((congrArg Subtype.val h0).trans (map_zero _).symm))
  · exact TensorPowerSucc.mk_zero_one_ne_zero ⊥ (congrArg Subtype.val h0)
  · obtain ⟨c, hc, hc'⟩ := TensorPowerSucc.exists_smul_eq_smul_pair ⊥
      (TensorPowerSucc.incl (⊥ : Subalgebra ℂ M) 0 e) (TensorPowerSucc.mk (⊥ : Subalgebra ℂ M) 0 1)
      (TensorPowerSucc.exists_smul_eq_smul_pair_bot _ _) ε
    exact ⟨c, Subtype.ext hc, Subtype.ext hc'⟩

/-- The principal graph of the scalars in an algebra with two orthogonal elements `e₁` and `e₂`
of sum `1` that right multiplication maps to their multiples: three vertices on a line, pointed
at the middle. The base vertex is the bimodule of the scalars, and the two other vertices are
the lines of `e₁` and `e₂`, with the scalars on the left and the algebra on the right. -/
theorem isPrincipalGraph_bot_of_add_eq_one [Nontrivial M] (e₁ e₂ : M)
    (h₁ : ∀ m : M, ∃ c : ℂ, e₁ * m = c • e₁) (h₂ : ∀ m : M, ∃ c : ℂ, e₂ * m = c • e₂)
    (hsum : e₁ + e₂ = 1) (he₁ : e₁ ≠ 0) (he₂ : e₂ ≠ 0) (h₁₂ : e₁ * e₂ = 0) (h₂₁ : e₂ * e₁ = 0) :
    IsPrincipalGraph (⊥ : Subalgebra ℂ M)
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 1⟩ : PointedGraph (Fin 3)) := by
  have h₁₁ : e₁ * e₁ = e₁ := by
    have h3 : (e₁ + e₂) * e₁ = e₁ := by rw [hsum, one_mul]
    rwa [add_mul, h₂₁, add_zero] at h3
  have h₂₂ : e₂ * e₂ = e₂ := by
    have h3 : (e₁ + e₂) * e₂ = e₂ := by rw [hsum, one_mul]
    rwa [add_mul, h₁₂, zero_add] at h3
  have hfin : Module.Finite ℂ M :=
    Module.Finite.of_surjective (Fintype.linearCombination ℂ ![e₁, e₂]) fun m => by
      obtain ⟨c₁, hc₁⟩ := h₁ m
      obtain ⟨c₂, hc₂⟩ := h₂ m
      exact ⟨![c₁, c₂], by
        simp [Fintype.linearCombination_apply, ← hc₁, ← hc₂, ← add_mul, hsum]⟩
  refine ⟨finite_and_projective_bot, fun v => match v with
    | 0 => Sum.inr ⟨1, TensorPowerSucc.lineOf e₁ h₁⟩
    | 1 => Sum.inl (unitSubBimodule ⊥ ⊥ ⊥)
    | 2 => Sum.inr ⟨1, TensorPowerSucc.lineOf e₂ h₂⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨LinearEquiv.refl _ _⟩⟩
  · intro v
    fin_cases v
    · exact TensorPowerSucc.isSimpleModule_lineOf e₁ h₁ he₁
    · exact TensorPowerSucc.isSimpleModule_span_mk_one_bot
    · exact TensorPowerSucc.isSimpleModule_lineOf e₂ h₂ he₂
  · intro v w h
    fin_cases v <;> fin_cases w
    · rfl
    · exact h.elim
    · exact (TensorPowerSucc.not_nonempty_linearEquiv_line_incl e₁ e₂ h₁ h₂ he₁ h₁₁ h₂₁ h).elim
    · exact h.elim
    · rfl
    · exact h.elim
    · exact (TensorPowerSucc.not_nonempty_linearEquiv_line_incl e₂ e₁ h₂ h₁ he₂ h₂₂ h₁₂ h).elim
    · exact h.elim
    · rfl
  · rintro (⟨k, S⟩ | ⟨k, S⟩) hL
    · exact ⟨1, TensorPowerSucc.nonempty_linearEquiv_span_mk_one_bot S hL⟩
    · rcases TensorPowerSucc.nonempty_linearEquiv_line_incl_or e₁ e₂ h₁ h₂ hsum he₁ he₂ S hL
        with h | h
      · exact ⟨0, h⟩
      · exact ⟨2, h⟩
  · intro v w
    fin_cases v <;> fin_cases w
    · rfl
    · exact (Label.edges_line_unit e₁ h₁ he₁).symm
    · rfl
    · exact (Label.edges_line_unit e₁ h₁ he₁).symm
    · rfl
    · exact (Label.edges_line_unit e₂ h₂ he₂).symm
    · rfl
    · exact (Label.edges_line_unit e₂ h₂ he₂).symm
    · rfl

/-- The scalars in an algebra with infinitely many orthogonal idempotents that right
multiplication maps to their multiples do not have finite depth: the lines of these idempotents
are irreducible bimodules, no two of them isomorphic. -/
theorem not_isFiniteDepth_bot_of_orthogonal (e : ℕ → M)
    (h : ∀ (i : ℕ) (m : M), ∃ c : ℂ, e i * m = c • e i) (he : ∀ i, e i ≠ 0)
    (hee : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0) :
    ¬ IsFiniteDepth (⊥ : Subalgebra ℂ M) := by
  rintro ⟨V, hV, Γ, -, X, ⟨-, -, hcomp, -⟩, -⟩
  choose v hv using fun i => hcomp (Sum.inr ⟨1, TensorPowerSucc.lineOf (e i) (h i)⟩)
    (TensorPowerSucc.isSimpleModule_lineOf (e i) (h i) (he i))
  refine not_injective_infinite_finite v fun i j hij => ?_
  by_contra hne
  have h1 := Label.iso_trans (hv i) (Label.iso_symm (hij ▸ hv j))
  exact TensorPowerSucc.not_nonempty_linearEquiv_line_incl (e i) (e j) (h i) (h j) (he i) (hee i)
    (horth j i (Ne.symm hne)) h1

/-- The scalars in `ℂ × ℂ` have the graph with three vertices on a line, pointed at the middle,
as principal graph. -/
theorem isPrincipalGraph_bot_prod :
    IsPrincipalGraph (⊥ : Subalgebra ℂ (ℂ × ℂ))
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 1⟩ : PointedGraph (Fin 3)) :=
  isPrincipalGraph_bot_of_add_eq_one (1, 0) (0, 1) (fun m => ⟨m.1, by ext <;> simp⟩)
    (fun m => ⟨m.2, by ext <;> simp⟩) (by ext <;> simp) (by simp) (by simp) (by ext <;> simp)
    (by ext <;> simp)

/-- The same graph pointed at an end is not the principal graph of the scalars in `ℂ × ℂ`. -/
theorem not_isPrincipalGraph_bot_prod_end :
    ¬ IsPrincipalGraph (⊥ : Subalgebra ℂ (ℂ × ℂ))
      (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
        fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  intro h
  obtain ⟨f, hb, hf⟩ := h.isomorphic isPrincipalGraph_bot_prod
  have h1 := hf 0 2
  have h2 : f 2 ≠ 1 := fun h3 => by
    have h4 := f.injective (h3.trans hb.symm)
    simp at h4
  have key : ∀ x : Fin 3, x ≠ 1 →
      (if (1 : Fin 3).val + x.val = 1 ∨ (1 : Fin 3).val + x.val = 3 then 1 else 0) = 1 := by
    decide
  change (if (f 0).val + (f 2).val = 1 ∨ (f 0).val + (f 2).val = 3 then 1 else 0) = 0 at h1
  have hb' : f 0 = 1 := hb
  rw [hb', key _ h2] at h1
  exact one_ne_zero h1

/-- The scalars in `ℂ × ℂ` have finite depth. -/
theorem isFiniteDepth_bot_prod : IsFiniteDepth (⊥ : Subalgebra ℂ (ℂ × ℂ)) :=
  ⟨Fin 3, inferInstance, _, isPrincipalGraph_bot_prod⟩

/-- The scalars in the algebra of all complex sequences do not have finite depth: every
coordinate gives an irreducible bimodule. -/
theorem not_isFiniteDepth_bot_pi : ¬ IsFiniteDepth (⊥ : Subalgebra ℂ (ℕ → ℂ)) := by
  refine not_isFiniteDepth_bot_of_orthogonal (fun i => Pi.single i 1) (fun i m => ⟨m i, ?_⟩)
    (fun i h0 => ?_) (fun i => ?_) (fun i j hij => ?_)
  · ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  · have h1 := congrFun h0 i
    simp at h1
  · ext j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  · ext k
    by_cases hk : k = i
    · subst hk
      simp [hij]
    · simp [Pi.single_apply, hk]

/-- The algebra of all complex sequences is not finitely generated over the scalars, so these have
no principal graph in it, although they are a simple ring. -/
theorem not_isPrincipalGraph_bot_pi :
    ∀ (V : Type) (Γ : PointedGraph V), ¬ IsPrincipalGraph (⊥ : Subalgebra ℂ (ℕ → ℂ)) Γ := by
  intro V Γ h
  have h1 := h.1.1
  have : Module.Finite ℂ (⊥ : Subalgebra ℂ (ℕ → ℂ)) :=
    Module.Finite.equiv (Algebra.botEquiv ℂ (ℕ → ℂ)).symm.toLinearEquiv
  have := Module.Finite.trans (R := ℂ) (⊥ : Subalgebra ℂ (ℕ → ℂ)) (ℕ → ℂ)
  have hli : LinearIndependent ℂ fun i : ℕ => (Pi.single i 1 : ℕ → ℂ) :=
    Pi.linearIndependent_single_one ℕ ℂ
  exact not_finite_iff_infinite.2 inferInstance hli.finite

/-- The field of rational functions is a simple ring but is not finitely generated over the
scalars, so it has no dual principal graph over them. -/
theorem not_isDualPrincipalGraph_bot_ratFunc :
    ∀ (V : Type) (Γ : PointedGraph V),
      ¬ IsDualPrincipalGraph (⊥ : Subalgebra ℂ (RatFunc ℂ)) Γ := by
  intro V Γ h
  have h1 := h.1.1
  have : Module.Finite ℂ (⊥ : Subalgebra ℂ (RatFunc ℂ)) :=
    Module.Finite.equiv (Algebra.botEquiv ℂ (RatFunc ℂ)).symm.toLinearEquiv
  have := Module.Finite.trans (R := ℂ) (⊥ : Subalgebra ℂ (RatFunc ℂ)) (RatFunc ℂ)
  exact RatFunc.transcendental_X (K := ℂ) (Algebra.IsAlgebraic.isAlgebraic (RatFunc.X : RatFunc ℂ))

/-! ### The scalars in a matrix algebra: several edges -/

/-- The principal graph of the scalars in an algebra with matrix units `E i j`, indexed by `ι`,
whose corner at `i₀` consists of the multiples of `E i₀ i₀`: two vertices joined by as many edges
as there are indices, pointed at the bimodule of the scalars. The other vertex is the right ideal
of `E i₀ i₀`, with the scalars on the left and the algebra on the right. -/
theorem isPrincipalGraph_bot_of_matrixUnits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ι → M) (i₀ : ι)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0) :
    IsPrincipalGraph (⊥ : Subalgebra ℂ M)
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2)) :=
  ⟨haveI := finite_of_matrixUnits E i₀ hmul hsum hcorner; finite_and_projective_bot, _,
    isLabelling_bot_of_matrixUnits E i₀ hmul hsum hcorner hne, ⟨LinearEquiv.refl _ _⟩⟩

/-- The dual principal graph of the scalars in an algebra with matrix units `E i j`, indexed by
`ι`, whose corner at `i₀` consists of the multiples of `E i₀ i₀`: two vertices joined by as many
edges as there are indices, pointed at the bimodule `M`, with the algebra on both sides. The
other vertex is the left ideal of `E i₀ i₀`, with the algebra on the left and the scalars on the
right. -/
theorem isDualPrincipalGraph_bot_of_matrixUnits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ι → M) (i₀ : ι)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcorner : ∀ m : M, ∃ c : ℂ, E i₀ i₀ * m * E i₀ i₀ = c • E i₀ i₀) (hne : E i₀ i₀ ≠ 0) :
    IsDualPrincipalGraph (⊥ : Subalgebra ℂ M)
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2)) := by
  have hfin := finite_of_matrixUnits E i₀ hmul hsum hcorner
  refine ⟨finite_and_projective_bot, fun v => match v with
    | 0 => Sum.inr (unitSubBimodule ⊥ ⊤ ⊤)
    | 1 => Sum.inl ⟨1, TensorPowerSucc.leftIdealOf (E i₀ i₀)⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨LinearEquiv.refl _ _⟩⟩
  · intro v
    fin_cases v
    · exact TensorPowerSucc.isSimpleModule_span_mk_one_top E i₀ hmul hsum hcorner hne
    · exact TensorPowerSucc.isSimpleModule_leftIdealOf E i₀ hmul hsum hcorner hne
  · intro v w h
    fin_cases v <;> fin_cases w
    · rfl
    · exact h.elim
    · exact h.elim
    · rfl
  · rintro (⟨k, S⟩ | ⟨k, S⟩) hL
    · exact ⟨1, TensorPowerSucc.nonempty_linearEquiv_leftIdealOf E i₀ hmul hsum hcorner hne S
        hL⟩
    · exact ⟨0, TensorPowerSucc.nonempty_linearEquiv_span_mk_one_top E i₀ hmul hsum hcorner hne
        S hL⟩
  · intro v w
    fin_cases v <;> fin_cases w
    · rfl
    · exact (TensorPowerSucc.finrank_linearMap_leftIdealOf E i₀ hmul hsum hcorner hne _
        fun _ => Iff.rfl).symm
    · exact (TensorPowerSucc.finrank_linearMap_leftIdealOf E i₀ hmul hsum hcorner hne _
        fun _ => Iff.rfl).symm
    · rfl

/-- The principal graph of the scalars in the algebra of `n × n` matrices, for `n = k + 1`: two
vertices joined by `n` edges, pointed at the bimodule of the scalars. The other vertex is the
bimodule of the matrices whose rows other than the first one vanish. -/
theorem isPrincipalGraph_bot_matrix (k : ℕ) :
    IsPrincipalGraph (⊥ : Subalgebra ℂ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
      (⟨fun v w : Fin 2 => if v = w then 0 else k + 1, fun v w => by simp only [eq_comm], 0⟩ :
        PointedGraph (Fin 2)) := by
  have h := isPrincipalGraph_bot_of_matrixUnits
    (fun i j : Fin (k + 1) => Matrix.single i j (1 : ℂ)) 0
    Matrix.single_one_mul_single_one Matrix.sum_single_one
    (Matrix.exists_single_mul_mul_single_eq_smul 0) (Matrix.single_one_ne_zero 0)
  rwa [Fintype.card_fin] at h

/-- The dual principal graph of the scalars in the algebra of `n × n` matrices, for `n = k + 1`:
two vertices joined by `n` edges, pointed at the bimodule of all matrices. The other vertex is
the bimodule of the matrices whose columns other than the first one vanish. -/
theorem isDualPrincipalGraph_bot_matrix (k : ℕ) :
    IsDualPrincipalGraph (⊥ : Subalgebra ℂ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ))
      (⟨fun v w : Fin 2 => if v = w then 0 else k + 1, fun v w => by simp only [eq_comm], 0⟩ :
        PointedGraph (Fin 2)) := by
  have h := isDualPrincipalGraph_bot_of_matrixUnits
    (fun i j : Fin (k + 1) => Matrix.single i j (1 : ℂ)) 0
    Matrix.single_one_mul_single_one Matrix.sum_single_one
    (Matrix.exists_single_mul_mul_single_eq_smul 0) (Matrix.single_one_ne_zero 0)
  rwa [Fintype.card_fin] at h

/-- The principal graph of the scalars in the algebra of `2 × 2` matrices: two vertices joined by
two edges. -/
theorem isPrincipalGraph_bot_matrix_two :
    IsPrincipalGraph (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (⟨fun v w : Fin 2 => if v = w then 0 else 2, by decide, 0⟩ : PointedGraph (Fin 2)) :=
  isPrincipalGraph_bot_matrix 1

/-- The dual principal graph of the scalars in the algebra of `2 × 2` matrices: two vertices
joined by two edges. -/
theorem isDualPrincipalGraph_bot_matrix_two :
    IsDualPrincipalGraph (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (⟨fun v w : Fin 2 => if v = w then 0 else 2, by decide, 0⟩ : PointedGraph (Fin 2)) :=
  isDualPrincipalGraph_bot_matrix 1

/-- A single edge is not the principal graph of the scalars in the algebra of `2 × 2` matrices:
the number of edges counts. -/
theorem not_isPrincipalGraph_bot_matrix_two_edge :
    ¬ IsPrincipalGraph (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  intro h
  obtain ⟨e, -, he⟩ := h.isomorphic isPrincipalGraph_bot_matrix_two
  have h1 := he 0 1
  have h2 : e 0 ≠ e 1 := fun h3 => by simpa using e.injective h3
  have h3 : (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0).adj 0 1 = 1 := by decide
  rw [h3] at h1
  change (if e 0 = e 1 then 0 else 2) = 1 at h1
  rw [if_neg h2] at h1
  exact absurd h1 (by decide)

/-- A single edge is not the dual principal graph of the scalars in the algebra of `2 × 2`
matrices: the number of edges counts. -/
theorem not_isDualPrincipalGraph_bot_matrix_two_edge :
    ¬ IsDualPrincipalGraph (⊥ : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ))
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  intro h
  obtain ⟨e, -, he⟩ := h.isomorphic isDualPrincipalGraph_bot_matrix_two
  have h1 := he 0 1
  have h2 : e 0 ≠ e 1 := fun h3 => by simpa using e.injective h3
  have h3 : (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0).adj 0 1 = 1 := by decide
  rw [h3] at h1
  change (if e 0 = e 1 then 0 else 2) = 1 at h1
  rw [if_neg h2] at h1
  exact absurd h1 (by decide)

/-- The scalars in a matrix algebra have finite depth. -/
theorem isFiniteDepth_bot_matrix (k : ℕ) :
    IsFiniteDepth (⊥ : Subalgebra ℂ (Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)) :=
  ⟨Fin 2, inferInstance, _, isPrincipalGraph_bot_matrix k⟩

/-! ### A simple ring in the matrices over it: several edges -/

/-- The principal graph of a simple ring in the matrices over it, in algebraic form. Let `E` be
matrix units of `M`, indexed by `ι`, and let `N` be the set of the elements of `M` that commute
with all of them, so that `M` is the algebra of `ι × ι` matrices over `N`. If `N` is a simple
ring whose centre consists of the scalars, the principal graph of `N` in `M` has two vertices
joined by as many edges as there are indices: the base vertex is the bimodule `N`, and the other
vertex is the `N`-`M` bimodule of the matrices with a single nonzero row. -/
theorem isPrincipalGraph_of_matrixUnits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Subalgebra ℂ M) (hN : IsSimpleRing N) (E : ι → ι → M)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hNE : ∀ m : M, m ∈ N ↔ ∀ i j, E i j * m = m * E i j)
    (hcentre : ∀ z ∈ N, (∀ n ∈ N, z * n = n * z) → ∃ c : ℂ, z = c • (1 : M)) :
    IsPrincipalGraph N
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2)) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j := fun i j n hn => (hNE n).1 hn i j
  have hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j :=
    fun m => ⟨fun i j => ∑ k, E k i * m * E j k,
      fun i j => (hNE _).2 fun a b => matrixUnit_mul_sum_mul_mul hmul m i j a b,
      (sum_sum_mul_mul_mul_matrixUnit hmul hsum m).symm⟩
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply one_ne_zero (α := M)
    rw [← hsum]
    exact Finset.sum_of_isEmpty _
  refine ⟨finite_and_projective_of_free N (fun x : ι × ι => E x.1 x.2)
    (fun m => (hdec m).elim fun a ha => ⟨fun x => a x.1 x.2, fun x => ha.1 x.1 x.2, by
      rw [Fintype.sum_prod_type]; exact ha.2⟩)
    (fun a ha h => eq_zero_of_sum_mul_matrixUnits E hmul hsum a
      (fun x i j => hcomm i j _ (ha x)) h), fun v => match v with
    | 0 => Sum.inl (unitSubBimodule N N N)
    | 1 => Sum.inr ⟨1, Submodule.span (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.incl N 0 (E i₀ i₀)}⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨LinearEquiv.refl _ _⟩⟩
  · intro v
    fin_cases v
    · exact isSimpleModule_span_mk_one hN
    · exact isSimpleModule_span_top_incl_matrixUnit hN hmul hsum hcomm hdec i₀
  · intro v w h
    fin_cases v <;> fin_cases w
    · rfl
    · exact h.elim
    · exact h.elim
    · rfl
  · rintro (⟨k, S⟩ | ⟨k, S⟩) hL
    · exact ⟨0, nonempty_linearEquiv_span_mk_one_of_matrixUnits hN hmul hsum hcomm hdec S hL⟩
    · exact ⟨1, nonempty_linearEquiv_span_top_incl_matrixUnit_of_isSimpleModule hN hmul hsum
        hcomm hdec i₀ S hL⟩
  · intro v w
    fin_cases v <;> fin_cases w
    · rfl
    · exact (finrank_linearMap_span_top_incl_matrixUnit hN hmul hsum hcomm
        (fun m hm => (hNE m).2 hm) hcentre i₀ _ fun _ => Iff.rfl).symm
    · exact (finrank_linearMap_span_top_incl_matrixUnit hN hmul hsum hcomm
        (fun m hm => (hNE m).2 hm) hcentre i₀ _ fun _ => Iff.rfl).symm
    · rfl

/-- The dual principal graph of a simple ring in the matrices over it, in algebraic form. Let
`E` be matrix units of `M`, indexed by `ι`, and let `N` be the set of the elements of `M` that
commute with all of them, so that `M` is the algebra of `ι × ι` matrices over `N`. If `N` is a
simple ring whose centre consists of the scalars, the dual principal graph of `N` in `M` has two
vertices joined by as many edges as there are indices: the base vertex is the bimodule `M`, and
the other vertex is the `M`-`N` bimodule of the matrices with a single nonzero column. -/
theorem isDualPrincipalGraph_of_matrixUnits {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Subalgebra ℂ M) (hN : IsSimpleRing N) (E : ι → ι → M)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hNE : ∀ m : M, m ∈ N ↔ ∀ i j, E i j * m = m * E i j)
    (hcentre : ∀ z ∈ N, (∀ n ∈ N, z * n = n * z) → ∃ c : ℂ, z = c • (1 : M)) :
    IsDualPrincipalGraph N
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2)) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j := fun i j n hn => (hNE n).1 hn i j
  have hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j :=
    fun m => ⟨fun i j => ∑ k, E k i * m * E j k,
      fun i j => (hNE _).2 fun a b => matrixUnit_mul_sum_mul_mul hmul m i j a b,
      (sum_sum_mul_mul_mul_matrixUnit hmul hsum m).symm⟩
  obtain ⟨i₀⟩ : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    apply one_ne_zero (α := M)
    rw [← hsum]
    exact Finset.sum_of_isEmpty _
  refine ⟨finite_and_projective_of_free N (fun x : ι × ι => E x.1 x.2)
    (fun m => (hdec m).elim fun a ha => ⟨fun x => a x.1 x.2, fun x => ha.1 x.1 x.2, by
      rw [Fintype.sum_prod_type]; exact ha.2⟩)
    (fun a ha h => eq_zero_of_sum_mul_matrixUnits E hmul hsum a
      (fun x i j => hcomm i j _ (ha x)) h), fun v => match v with
    | 0 => Sum.inr (unitSubBimodule N ⊤ ⊤)
    | 1 => Sum.inl ⟨1, Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
        {TensorPowerSucc.incl N 0 (E i₀ i₀)}⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨LinearEquiv.refl _ _⟩⟩
  · intro v
    fin_cases v
    · exact isSimpleModule_span_top_top_mk_one_of_matrixUnits hN hmul hsum hcomm hdec
    · exact isSimpleModule_span_top_left_incl_matrixUnit hN hmul hsum hcomm hdec i₀
  · intro v w h
    fin_cases v <;> fin_cases w
    · rfl
    · exact h.elim
    · exact h.elim
    · rfl
  · rintro (⟨k, S⟩ | ⟨k, S⟩) hL
    · exact ⟨1, nonempty_linearEquiv_span_top_left_incl_matrixUnit_of_isSimpleModule hN hmul hsum
        hcomm hdec i₀ S hL⟩
    · exact ⟨0, nonempty_linearEquiv_span_top_top_mk_one_of_matrixUnits hN hmul hsum hcomm hdec S
        hL⟩
  · intro v w
    fin_cases v <;> fin_cases w
    · rfl
    · exact (finrank_linearMap_span_top_left_incl_matrixUnit hN hmul hsum hcomm
        (fun m hm => (hNE m).2 hm) hcentre i₀ _ fun _ => Iff.rfl).symm
    · exact (finrank_linearMap_span_top_left_incl_matrixUnit hN hmul hsum hcomm
        (fun m hm => (hNE m).2 hm) hcentre i₀ _ fun _ => Iff.rfl).symm
    · rfl

/-- A system of matrix units in a von Neumann algebra `R`, in algebraic form: the units are
matrix units of the algebra `R`, their relative commutant `N` consists of the elements of `R`
that commute with them, and the centre of `N` consists of the scalars when `N` is a factor. -/
theorem exists_matrixUnits_comap_unitsCommutant {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsFactorB) :
    ∃ E : ι → ι → ↥R.toSubalgebra,
      (∀ i j k l, E i j * E k l = if j = k then E i l else 0) ∧ (∑ i, E i i = 1) ∧
      (∀ m : ↥R.toSubalgebra,
        m ∈ asSubalgebra (MatrixAmplification.unitsCommutant R e) R ↔
          ∀ i j, E i j * m = m * E i j) ∧
      ∀ z ∈ asSubalgebra (MatrixAmplification.unitsCommutant R e) R,
        (∀ n ∈ asSubalgebra (MatrixAmplification.unitsCommutant R e) R, z * n = n * z) →
          ∃ c : ℂ, z = c • (1 : ↥R.toSubalgebra) := by
  refine ⟨fun i j => ⟨e i j, hR i j⟩, fun i j k l => ?_, ?_, fun m => ?_, fun z hz hcomm => ?_⟩
  · apply Subtype.ext
    show e i j * e k l = ((if j = k then (⟨e i l, hR i l⟩ : ↥R.toSubalgebra) else 0 :
      ↥R.toSubalgebra) : K →L[ℂ] K)
    rw [he.1 i j k l]
    split_ifs <;> rfl
  · apply Subtype.ext
    show ((∑ i, (⟨e i i, hR i i⟩ : ↥R.toSubalgebra) : ↥R.toSubalgebra) : K →L[ℂ] K) = 1
    rw [← he.2.1]
    exact map_sum R.toSubalgebra.val _ _
  · constructor
    · intro hm i j
      exact Subtype.ext (((MatrixAmplification.mem_unitsCommutant_iff he).1 hm).2 i j)
    · intro hm
      exact (MatrixAmplification.mem_unitsCommutant_iff he).2
        ⟨m.2, fun i j => congrArg (Subtype.val : ↥R.toSubalgebra → K →L[ℂ] K) (hm i j)⟩
  · obtain ⟨c, hc⟩ := hN z.1 hz (by
      rw [VonNeumannAlgebra.mem_commutant_iff]
      intro g hg
      have h := hcomm ⟨g, MatrixAmplification.unitsCommutant_le he hg⟩ hg
      exact (congrArg (Subtype.val : ↥R.toSubalgebra → K →L[ℂ] K) h).symm)
    exact ⟨c, Subtype.ext hc⟩

/-- A factor of type II₁ in the matrices over it. Let the von Neumann algebra `R` contain matrix
units indexed by `ι` whose relative commutant `N` in `R` is a factor of type II₁, so that `R` is
the algebra of `ι × ι` matrices over `N`. Then the principal graph of `N` in `R` has two
vertices joined by as many edges as there are indices. -/
theorem isPrincipalGraph_unitsCommutant {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor) :
    IsPrincipalGraph
      (asSubalgebra (MatrixAmplification.unitsCommutant R e) R)
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2)) := by
  obtain ⟨E, hmul, hsum, hNE, hcentre⟩ := exists_matrixUnits_comap_unitsCommutant he hR hN.1
  exact isPrincipalGraph_of_matrixUnits _
    (hN.isSimpleRing_comap (MatrixAmplification.unitsCommutant_le he)) E hmul hsum hNE hcentre

/-- A factor of type II₁ in the matrices over it. Let the von Neumann algebra `R` contain matrix
units indexed by `ι` whose relative commutant `N` in `R` is a factor of type II₁, so that `R` is
the algebra of `ι × ι` matrices over `N`. Then the dual principal graph of `N` in `R` has two
vertices joined by as many edges as there are indices. -/
theorem isDualPrincipalGraph_unitsCommutant {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor) :
    IsDualPrincipalGraph
      (asSubalgebra (MatrixAmplification.unitsCommutant R e) R)
      (⟨fun v w : Fin 2 => if v = w then 0 else Fintype.card ι,
        fun v w => by simp only [eq_comm], 0⟩ : PointedGraph (Fin 2)) := by
  obtain ⟨E, hmul, hsum, hNE, hcentre⟩ := exists_matrixUnits_comap_unitsCommutant he hR hN.1
  exact isDualPrincipalGraph_of_matrixUnits _
    (hN.isSimpleRing_comap (MatrixAmplification.unitsCommutant_le he)) E hmul hsum hNE hcentre

/-- Two vertices joined by `n` edges form a graph of norm `n`. -/
theorem graphNorm_edges (n : ℕ) :
    (⟨fun v w : Fin 2 => if v = w then 0 else n, fun v w => by simp only [eq_comm], 0⟩ :
      PointedGraph (Fin 2)).graphNorm = n := by
  rw [← ENNReal.ofReal_natCast n]
  refine PointedGraph.graphNorm_eq_of_pos_eigenvector _ (fun _ => 1) (fun _ => one_pos)
    fun v => ?_
  fin_cases v <;> simp [Fin.sum_univ_two]

/-- The index is the square of the norm of the principal graphs, for a factor `N` of type II₁ in
the `ι × ι` matrices over it: every pointed graph that is the principal graph or the dual
principal graph has the square of its norm equal to the index `(card ι) ^ 2`. -/
theorem jonesIndex_unitsCommutant_eq_graphNorm_sq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor)
    {V : Type v} {Γ : PointedGraph V}
    (h : IsPrincipalGraph (asSubalgebra (MatrixAmplification.unitsCommutant R e) R) Γ ∨
        IsDualPrincipalGraph (asSubalgebra (MatrixAmplification.unitsCommutant R e) R) Γ) :
    VonNeumannAlgebra.jonesIndex (MatrixAmplification.unitsCommutant R e) R =
      Γ.graphNorm ^ 2 := by
  have h1 : Γ.graphNorm = (Fintype.card ι : ENNReal) := by
    rcases h with h | h
    · rw [(h.isomorphic (isPrincipalGraph_unitsCommutant he hR hN)).graphNorm_eq,
        graphNorm_edges]
    · rw [(h.isomorphic (isDualPrincipalGraph_unitsCommutant he hR hN)).graphNorm_eq,
        graphNorm_edges]
  rw [h1, MatrixAmplification.jonesIndex_unitsCommutant he hR hN.2.2]

/-- A single edge is not the principal graph of a factor of type II₁ in the `ι × ι` matrices
over it, unless `ι` has one element: the number of edges counts. -/
theorem not_isPrincipalGraph_unitsCommutant_edge {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor)
    (hι : Fintype.card ι ≠ 1) :
    ¬ IsPrincipalGraph
      (asSubalgebra (MatrixAmplification.unitsCommutant R e) R)
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  intro h
  obtain ⟨e', -, he'⟩ := h.isomorphic (isPrincipalGraph_unitsCommutant he hR hN)
  have h1 := he' 0 1
  have h2 : e' 0 ≠ e' 1 := fun h3 => by simpa using e'.injective h3
  have h3 : (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0).adj 0 1 = 1 := by decide
  rw [h3] at h1
  change (if e' 0 = e' 1 then 0 else Fintype.card ι) = 1 at h1
  rw [if_neg h2] at h1
  exact hι h1

/-- A single edge is not the dual principal graph of a factor of type II₁ in the `ι × ι`
matrices over it, unless `ι` has one element: the number of edges counts. -/
theorem not_isDualPrincipalGraph_unitsCommutant_edge {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {e : ι → ι → K →L[ℂ] K} {R : VonNeumannAlgebra K} (he : MatrixAmplification.IsMatrixUnits e)
    (hR : ∀ i j, e i j ∈ R) (hN : (MatrixAmplification.unitsCommutant R e).IsIIOneFactor)
    (hι : Fintype.card ι ≠ 1) :
    ¬ IsDualPrincipalGraph
      (asSubalgebra (MatrixAmplification.unitsCommutant R e) R)
      (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0) := by
  intro h
  obtain ⟨e', -, he'⟩ := h.isomorphic (isDualPrincipalGraph_unitsCommutant he hR hN)
  have h1 := he' 0 1
  have h2 : e' 0 ≠ e' 1 := fun h3 => by simpa using e'.injective h3
  have h3 : (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0).adj 0 1 = 1 := by decide
  rw [h3] at h1
  change (if e' 0 = e' 1 then 0 else Fintype.card ι) = 1 at h1
  rw [if_neg h2] at h1
  exact hι h1

/-- Subfactors of the hyperfinite factor of type II₁ with several edges. For every `n ≥ 1` the
group von Neumann algebra `N` of the finitary permutations of `ℕ`, sitting diagonally in the
`n × n` matrices `M` over it, is an inclusion of factors of type II₁ of index `n ^ 2`, with `M`
hyperfinite, whose principal graph and dual principal graph have two vertices joined by `n`
edges; it has finite depth. -/
theorem exists_isHyperfinite_isPrincipalGraph_edges (n : ℕ) (hn : n ≠ 0) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), M.IsIIOneFactor ∧ M.IsHyperfiniteB ∧ N.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = (n : ENNReal) ^ 2 ∧
        IsPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Fin 2 => if v = w then 0 else n, fun v w => by simp only [eq_comm], 0⟩ :
            PointedGraph (Fin 2)) ∧
        IsDualPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Fin 2 => if v = w then 0 else n, fun v w => by simp only [eq_comm], 0⟩ :
            PointedGraph (Fin 2)) ∧
        IsFiniteDepth (asSubalgebra N M) := by
  have hne : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have h0 := GroupVonNeumann.isIIOneFactor_groupVN_finitaryPerm
  have hyp : (GroupVonNeumann.groupVN GroupVonNeumann.finitaryPerm).IsHyperfiniteB :=
    ⟨fun n => GroupVonNeumann.groupSpan (GroupVonNeumann.permBelow n),
      GroupVonNeumann.groupSpan_permBelow_mono,
      GroupVonNeumann.finiteDimensional_groupSpan_permBelow,
      GroupVonNeumann.image_ofCLM_groupVN_finitaryPerm⟩
  have hv := MatrixAmplification.isIsometryFamily_summand (Fin n)
    (GroupVonNeumann.GroupL2 (Equiv.Perm ℕ))
  have hN := MatrixAmplification.isIIOneFactor_diagonalAlgebra (Fin n) h0
  have h1 := isPrincipalGraph_unitsCommutant (MatrixAmplification.isMatrixUnits_unit hv)
    (MatrixAmplification.unit_mem_matrices hv _) hN
  have h2 := isDualPrincipalGraph_unitsCommutant (MatrixAmplification.isMatrixUnits_unit hv)
    (MatrixAmplification.unit_mem_matrices hv _) hN
  rw [Fintype.card_fin] at h1 h2
  refine ⟨_, inferInstance, inferInstance, inferInstance,
    MatrixAmplification.diagonalAlgebra (Fin n) _, MatrixAmplification.matrixAlgebra (Fin n) _,
    MatrixAmplification.isIIOneFactor_matrixAlgebra (Fin n) h0,
    MatrixAmplification.isHyperfinite_matrixAlgebra (Fin n) hyp, hN,
    MatrixAmplification.diagonalAlgebra_le_matrixAlgebra (Fin n), ?_, h1, h2,
    Fin 2, inferInstance, _, h1⟩
  rw [MatrixAmplification.jonesIndex_diagonalAlgebra_matrixAlgebra (Fin n) h0.2.2,
    Fintype.card_fin]

/-! ### A crossed product by a finite group -/

/-- The principal graph of a crossed product by a finite group, in algebraic form. Let `N` be a
simple ring with trivial centraliser in `M`, and let `u g` be units of `M` that normalise `N`,
indexed by a finite type `G`, one of them equal to `1`, with `M` the direct sum of the left
`N`-modules `N u g`. Then the principal graph of `N` in `M` is a star: the vertex in the middle
is the `N`-`M` bimodule `M`, and it is joined by one edge to each of the `N`-`N` bimodules
`N u g`, as many as there are elements of `G`. The base vertex is the bimodule `N`. -/
theorem isPrincipalGraph_of_normalizing_units {G : Type*} [Fintype G]
    (N : Subalgebra ℂ M) (hN : IsSimpleRing N) (u : G → Mˣ) (e : G) (he : u e = 1)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    IsPrincipalGraph N
      (⟨fun v w : Option G => if v.isSome = w.isSome then 0 else 1,
        fun v w => by simp only [eq_comm], some e⟩ : PointedGraph (Option G)) := by
  refine ⟨finite_and_projective_of_free N _ hdec hind, fun v => match v with
    | none => Sum.inr ⟨1, ⊤⟩
    | some g => Sum.inl ⟨1, Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
        {TensorPowerSucc.incl N 0 (↑(u g) : M)}⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro (_ | g)
    · exact isSimpleModule_top_of_unitFamily hN u hu hu' hdec hcent le_rfl le_top (Or.inr rfl)
    · exact isSimpleModule_span_incl_unit hN (u g) (hu g) (hu' g)
  · rintro (_ | g) (_ | h) hiso
    · rfl
    · exact hiso.elim
    · exact hiso.elim
    · by_contra hne
      exact not_nonempty_linearEquiv_span_incl_unit hN u hu hu' hind hcent
        (fun h' => hne (congrArg some h')) hiso
  · rintro (⟨k, S⟩ | ⟨k, S⟩) hL
    · obtain ⟨g, hg⟩ :=
        exists_linearEquiv_span_incl_unit_of_isSimpleModule hN u hu hu' hdec S hL
      exact ⟨some g, hg⟩
    · exact ⟨none,
        nonempty_linearEquiv_top_of_isSimpleModule_of_unitFamily hN u hu hu' hdec hcent S hL⟩
  · rintro (_ | g) (_ | h)
    · rfl
    · exact (finrank_linearMap_span_incl_unit_family hN u hu hu' hdec hind hcent h _ rfl).symm
    · exact (finrank_linearMap_span_incl_unit_family hN u hu hu' hdec hind hcent g _ rfl).symm
    · rfl
  · exact ⟨LinearEquiv.ofEq _ _ (by rw [he, Units.val_one, TensorPowerSucc.incl_one]; rfl)⟩

/-- As many `N`-`N` bimodules as the order of the group: for a simple ring `N` with trivial
centraliser in `M = ⊕ N u g`, where the units `u g` normalise `N`, every pointed graph that is
the principal graph of `N` in `M` has one vertex for each `g` and one more, the `N`-`M` bimodule
`M`. -/
theorem card_eq_of_isPrincipalGraph_of_normalizing_units {G : Type*} [Fintype G]
    (N : Subalgebra ℂ M) (hN : IsSimpleRing N) (u : G → Mˣ) (e : G) (he : u e = 1)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) {V : Type v}
    {Γ : PointedGraph V} (h : IsPrincipalGraph N Γ) : Nat.card V = Fintype.card G + 1 := by
  obtain ⟨f, -, -⟩ :=
    h.isomorphic (isPrincipalGraph_of_normalizing_units N hN u e he hu hu' hdec hind hcent)
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_option]

/-- A simple ring `N` with trivial centraliser in `M = ⊕ N u g`, for finitely many units `u g`
that normalise `N`, has finite depth. -/
theorem isFiniteDepth_of_normalizing_units {G : Type*} [Fintype G]
    (N : Subalgebra ℂ M) (hN : IsSimpleRing N) (u : G → Mˣ) (e : G) (he : u e = 1)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : G → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : G → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 → ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    IsFiniteDepth N :=
  (isPrincipalGraph_of_normalizing_units N hN u e he hu hu' hdec hind
    hcent).isFiniteDepth_iff.2 inferInstance

/-- The group with two elements. For a simple ring `N` with trivial centraliser in `M = N + N u`,
where the unit `u` outside `N` normalises `N`, the two units `1` and `u` satisfy the hypotheses
of `isPrincipalGraph_of_normalizing_units`: the principal graph is the star with two rays. -/
theorem isPrincipalGraph_star_of_normalizing_unit (N : Subalgebra ℂ M) (hN : IsSimpleRing N)
    (u : Mˣ) (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M)) :
    IsPrincipalGraph N
      (⟨fun v w : Option (Fin 2) => if v.isSome = w.isSome then 0 else 1,
        fun v w => by simp only [eq_comm], some 0⟩ : PointedGraph (Option (Fin 2))) := by
  refine isPrincipalGraph_of_normalizing_units N hN ![1, u] 0 rfl (fun g n hn => ?_)
    (fun g n hn => ?_) (fun m => ?_) (fun a ha h => ?_) hcent
  · fin_cases g
    · simpa using hn
    · simpa using hu n hn
  · fin_cases g
    · simpa using hn
    · simpa using hu' n hn
  · obtain ⟨a, ha, b, hb, rfl⟩ := hdec m
    refine ⟨![a, b], fun g => ?_, ?_⟩
    · fin_cases g
      · exact ha
      · exact hb
    · simp [Fin.sum_univ_two]
  · rw [Fin.sum_univ_two] at h
    have h1 := eq_zero_of_add_mul_unit_eq_zero hN u hu' hnot (ha 0) (ha 1)
      (by simpa using h)
    intro g
    fin_cases g
    · exact h1.1
    · exact h1.2

/-- A subfactor of index two is a crossed product by the group with two elements: the principal
graph of the fixed points of an automorphism of order two of a group von Neumann algebra is the
star with two rays, by `isPrincipalGraph_of_normalizing_units`. -/
theorem isPrincipalGraph_fixedVN_star {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite) :
    IsPrincipalGraph
      (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
      (⟨fun v w : Option (Fin 2) => if v.isSome = w.isSome then 0 else 1,
        fun v w => by simp only [eq_comm], some 0⟩ : PointedGraph (Option (Fin 2))) := by
  obtain ⟨u, h3, h4, h5, h6, h7⟩ := GroupVonNeumann.exists_unit_comap_fixedVN Λ h2 hg hICC
  exact isPrincipalGraph_star_of_normalizing_unit _
    (GroupVonNeumann.isSimpleRing_comap_fixedVN Λ
      (GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC)) u h3 h4 h5 h6 h7

/-- A crossed product by a cyclic group. Let `χ` be a character of a group `G` whose values are
`n`-th roots of unity, one of them primitive, and let `Λ` be its kernel, so that the group von
Neumann algebra `L(G)` is the crossed product of `L(Λ)` by the cyclic group of order `n`. When
every nontrivial element of `G` has infinitely many conjugates under `Λ`, the principal graph of
`L(Λ)` in `L(G)` is the star with `n` rays, by `isPrincipalGraph_of_normalizing_units` for the
powers of a translation. -/
theorem isPrincipalGraph_groupVN_ker_star {G : Type*} [Group G] (χ : G →* Circle) {n : ℕ}
    [NeZero n] (hχ : ∀ g, χ g ^ n = 1) {γ : G} (hγ : IsPrimitiveRoot (χ γ : ℂ) n)
    (hne : ∃ g ∈ χ.ker, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ χ.ker, k = h * g * h⁻¹}.Infinite) :
    IsPrincipalGraph
      (asSubalgebra (GroupVonNeumann.groupVN χ.ker) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
      (⟨fun v w : Option (Fin n) => if v.isSome = w.isSome then 0 else 1,
        fun v w => by simp only [eq_comm], some 0⟩ : PointedGraph (Option (Fin n))) :=
  isPrincipalGraph_of_normalizing_units _
    ((GroupVonNeumann.isIIOneFactor_groupVN χ.ker hne
      (fun g _ hg => hICC g hg)).isSimpleRing_comap (GroupVonNeumann.groupVN_mono le_top))
    (fun c : Fin n => GroupVonNeumann.leftRegularUnit γ ^ (c : ℕ)) 0 (by simp)
    (fun c _ hx => (GroupVonNeumann.leftRegularUnit_pow_mul_mul_inv_mem χ γ c hx).1)
    (fun c _ hx => (GroupVonNeumann.leftRegularUnit_pow_mul_mul_inv_mem χ γ c hx).2)
    (GroupVonNeumann.exists_eq_sum_mul_leftRegularUnit_pow χ (NeZero.ne n) hχ hγ)
    (fun a ha h => GroupVonNeumann.eq_zero_of_sum_mul_leftRegularUnit_pow_eq_zero χ hγ a ha h)
    (GroupVonNeumann.exists_eq_smul_one_of_comm_comap_groupVN χ.ker hICC)

/-- The norm of the star with `n` rays is `√n`. -/
theorem graphNorm_star (n : ℕ) [NeZero n] :
    (⟨fun v w : Option (Fin n) => if v.isSome = w.isSome then 0 else 1,
      fun v w => by simp only [eq_comm], some 0⟩ : PointedGraph (Option (Fin n))).graphNorm =
      ENNReal.ofReal (Real.sqrt n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have h2 : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  refine PointedGraph.graphNorm_eq_of_pos_eigenvector _
    (fun v => if v.isSome then 1 else Real.sqrt n) (fun v => ?_) (fun v => ?_)
  · split_ifs
    · exact one_pos
    · exact Real.sqrt_pos.2 hn
  · rcases v with _ | c
    · simp [Fintype.sum_option, h2]
    · simp [Fintype.sum_option]

/-- The index is the square of the norm of the principal graph, for the crossed product by a
cyclic group of order `n`: every pointed graph that is the principal graph of `L(Λ)` in `L(G)`,
for the kernel `Λ` of a character of order `n`, has the square of its norm equal to the index
`[L(G) : L(Λ)] = n`. -/
theorem jonesIndex_groupVN_ker_eq_graphNorm_sq {G : Type*} [Group G] (χ : G →* Circle) {n : ℕ}
    [NeZero n] (hχ : ∀ g, χ g ^ n = 1) {γ : G} (hγ : IsPrimitiveRoot (χ γ : ℂ) n)
    (hne : ∃ g ∈ χ.ker, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ χ.ker, k = h * g * h⁻¹}.Infinite) {V : Type v}
    {Γ : PointedGraph V}
    (h : IsPrincipalGraph
      (asSubalgebra (GroupVonNeumann.groupVN χ.ker) (GroupVonNeumann.groupVN (⊤ : Subgroup G))) Γ) :
    VonNeumannAlgebra.jonesIndex (GroupVonNeumann.groupVN χ.ker)
        (GroupVonNeumann.groupVN (⊤ : Subgroup G)) = n ∧
      Γ.graphNorm ^ 2 = n := by
  refine ⟨GroupVonNeumann.jonesIndex_groupVN_ker χ (NeZero.ne n) hχ hγ, ?_⟩
  rw [(h.isomorphic (isPrincipalGraph_groupVN_ker_star χ hχ hγ hne hICC)).graphNorm_eq,
    graphNorm_star, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n),
    ENNReal.ofReal_natCast]

/-- Subfactors whose principal graph is a star. For every `n ≥ 1`, in the von Neumann algebra `M`
of the affine group of the rational line, let `N` be the von Neumann algebra of the subgroup of
the maps `x ↦ a x + b` such that `n` divides the `2`-adic valuation of `a`. Both are factors of
type II₁, `M` is the crossed product of `N` by the cyclic group of order `n`, the index is
`[M : N] = n`, and the principal graph of `N` in `M` is the star with `n` rays, pointed at the end
of a ray. In particular the subfactor has finite depth. -/
theorem exists_isIIOneFactor_isPrincipalGraph_star (n : ℕ) [NeZero n] :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = n ∧
        IsPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Option (Fin n) => if v.isSome = w.isSome then 0 else 1,
            fun v w => by simp only [eq_comm], some 0⟩ : PointedGraph (Option (Fin n))) ∧
        IsFiniteDepth (asSubalgebra N M) := by
  have hn := NeZero.ne n
  obtain ⟨hN, hM, hNM, hidx⟩ := GroupVonNeumann.jonesIndex_groupVN_valAffine hn
  have h1 := isPrincipalGraph_groupVN_ker_star (GroupVonNeumann.affineCharacter n)
    (GroupVonNeumann.affineCharacter_pow n hn)
    (GroupVonNeumann.isPrimitiveRoot_affineCharacter_homothety_two n hn)
    (by
      rw [GroupVonNeumann.ker_affineCharacter n hn]
      exact ⟨AffineEquiv.constVAdd ℚ ℚ 1, GroupVonNeumann.constVAdd_mem_valAffine n 1, fun h => by
        have h1 := congrArg (fun τ : ℚ ≃ᵃ[ℚ] ℚ => τ 0) h
        simp at h1⟩)
    (by
      rw [GroupVonNeumann.ker_affineCharacter n hn]
      exact GroupVonNeumann.infinite_conj_valAffine n)
  rw [GroupVonNeumann.ker_affineCharacter n hn] at h1
  exact ⟨GroupVonNeumann.GroupL2 (ℚ ≃ᵃ[ℚ] ℚ), inferInstance, inferInstance, inferInstance,
    GroupVonNeumann.groupVN (GroupVonNeumann.valAffine n), GroupVonNeumann.groupVN ⊤,
    hN, hM, hNM, hidx, h1, h1.isFiniteDepth_iff.2 inferInstance⟩

/-- The graph with one odd vertex `none` joined to the three even vertices `some 0`, `some 1`
and `some 2` by one, one and two edges, pointed at `some 0`: the dual principal graph of a
crossed product by the symmetric group on three letters. -/
abbrev dualPermThree : PointedGraph (Option (Fin 3)) :=
  ⟨fun v w => if v.isSome = w.isSome then 0 else v.elim 0 ![1, 1, 2] + w.elim 0 ![1, 1, 2],
    fun v w => by cases v <;> cases w <;> simp, some 0⟩

/-- The dual principal graph of a crossed product by the symmetric group on three letters, in
algebraic form. Let `N` be a simple ring with trivial centraliser in `M`, and let `u g` be units
of `M` that normalise `N`, indexed by the permutations `g` of three letters, with `M` the direct
sum of the left `N`-modules `N u g` and `u g u k` in `N u (g k)`. Then the dual principal graph
of `N` in `M` has one `M`-`N` bimodule, `M`, and three `M`-`M` bimodules, one for each
irreducible representation of the symmetric group, joined to `M` by as many edges as the
dimension of the representation: one, one and two. The base vertex is the `M`-`M` bimodule `M`,
which belongs to the trivial representation. -/
theorem isDualPrincipalGraph_of_normalizing_units_perm_three (N : Subalgebra ℂ M)
    (hN : IsSimpleRing N) (u : Equiv.Perm (Fin 3) → Mˣ)
    (hu : ∀ g, ∀ n ∈ N, (↑(u g) : M) * n * ↑(u g)⁻¹ ∈ N)
    (hu' : ∀ g, ∀ n ∈ N, (↑(u g)⁻¹ : M) * n * ↑(u g) ∈ N)
    (hdec : ∀ m : M, ∃ a : Equiv.Perm (Fin 3) → M, (∀ g, a g ∈ N) ∧ m = ∑ g, a g * ↑(u g))
    (hind : ∀ a : Equiv.Perm (Fin 3) → M, (∀ g, a g ∈ N) → ∑ g, a g * ↑(u g) = 0 →
      ∀ g, a g = 0)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    (hmul : ∀ g k, (↑(u g) : M) * ↑(u k) * ↑(u (g * k))⁻¹ ∈ N) :
    IsDualPrincipalGraph N dualPermThree :=
  isDualPrincipalGraph_of_unitFamily hN u hu hu' hdec hind hcent hmul permThreeRep ![1, 1, 2] 0
    (fun i _ hc k => permThreeRep_invariant i hc k)
    (fun i h => by
      have h1 := finrank_permThreeRep i
      rw [h, finrank_bot] at h1
      revert h1
      fin_cases i <;> simp)
    permThreeRep_irreducible permThreeRep_eq_of_bijOn ite_one_mem_iSup_permThreeRep
    finrank_permThreeRep rfl

/-- The norm of the dual principal graph of a crossed product by the symmetric group on three
letters is `√6`: the squares of the numbers of edges `1`, `1` and `2` add up to the order of the
group. -/
theorem graphNorm_dual_perm_three :
    dualPermThree.graphNorm = ENNReal.ofReal (Real.sqrt 6) := by
  have h2 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
  refine PointedGraph.graphNorm_eq_of_pos_eigenvector _
    (fun v => v.elim (Real.sqrt 6) ![1, 1, 2]) (fun v => ?_) (fun v => ?_)
  · rcases v with _ | i
    · exact Real.sqrt_pos.2 (by norm_num)
    · fin_cases i <;> simp
  · rcases v with _ | i
    · simp [Fintype.sum_option, Fin.sum_univ_three, h2]
      norm_num
    · fin_cases i <;> simp [Fintype.sum_option, mul_comm]

/-- The principal graph and the dual principal graph of a crossed product by the symmetric group
on three letters. Let `π` be a homomorphism from a group `G` onto the symmetric group on three
letters, split by `r`, such that every nontrivial element of `G` has infinitely many conjugates
under the kernel of `π`, so that the von Neumann algebra `M = L(G)` is the crossed product of the
factor `N = L(ker π)` by the symmetric group. The principal graph of `N` in `M` is the star with
six rays, one `N`-`N` bimodule for each permutation; the dual principal graph has three `M`-`M`
bimodules, one for each irreducible representation, joined to the `M`-`N` bimodule `M` by one,
one and two edges. They have seven and four vertices: no pointed graph is both. -/
theorem isPrincipalGraph_groupVN_ker_perm_three {G : Type*} [Group G]
    (π : G →* Equiv.Perm (Fin 3)) (r : Equiv.Perm (Fin 3) →* G) (hr : ∀ q, π (r q) = q)
    (hne : ∃ g ∈ π.ker, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ π.ker, k = h * g * h⁻¹}.Infinite) :
    let N := asSubalgebra (GroupVonNeumann.groupVN π.ker) (GroupVonNeumann.groupVN (⊤ : Subgroup G))
    IsPrincipalGraph N
      (⟨fun v w : Option (Equiv.Perm (Fin 3)) => if v.isSome = w.isSome then 0 else 1,
        fun v w => by simp only [eq_comm], some 1⟩ :
        PointedGraph (Option (Equiv.Perm (Fin 3)))) ∧
    IsDualPrincipalGraph N dualPermThree ∧
    ∀ (V : Type v) (Γ : PointedGraph V), IsPrincipalGraph N Γ → ¬ IsDualPrincipalGraph N Γ := by
  intro N
  have hN : IsSimpleRing N := (GroupVonNeumann.isIIOneFactor_groupVN π.ker hne
    (fun g _ hg => hICC g hg)).isSimpleRing_comap (GroupVonNeumann.groupVN_mono le_top)
  have hu := fun (q : Equiv.Perm (Fin 3)) a ha =>
    GroupVonNeumann.leftRegularUnit_mul_mul_inv_mem π.ker (r q) (x := a) ha
  have hdec : ∀ m : ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra,
      ∃ a : Equiv.Perm (Fin 3) → ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra,
        (∀ q, a q ∈ N) ∧ m = ∑ q, a q * ↑(GroupVonNeumann.leftRegularUnit (r q)) := fun m => by
    obtain ⟨a, ha, -, h⟩ := GroupVonNeumann.exists_eq_sum_mul_leftRegularUnit π.ker r
      (GroupVonNeumann.existsUnique_mul_inv_mem_ker_of_section π r hr) (Λ := ⊤) le_top
      (m := m) m.2
    exact ⟨a, ha, h⟩
  have hind := fun a ha h => GroupVonNeumann.eq_zero_of_sum_mul_leftRegularUnit_eq_zero π.ker r
    (GroupVonNeumann.existsUnique_mul_inv_mem_ker_of_section π r hr) a ha h
  have hcent := GroupVonNeumann.exists_eq_smul_one_of_comm_comap_groupVN π.ker hICC
  have h1 := isPrincipalGraph_of_normalizing_units N hN
    (fun q => GroupVonNeumann.leftRegularUnit (r q)) 1
    (by rw [map_one, GroupVonNeumann.leftRegularUnit_one])
    (fun q a ha => (hu q a ha).1) (fun q a ha => (hu q a ha).2) hdec hind hcent
  have h2 := isDualPrincipalGraph_of_normalizing_units_perm_three N hN
    (fun q => GroupVonNeumann.leftRegularUnit (r q))
    (fun q a ha => (hu q a ha).1) (fun q a ha => (hu q a ha).2) hdec hind hcent
    (fun g k => by
      rw [← Units.val_mul, ← Units.val_mul, ← GroupVonNeumann.leftRegularUnit_mul, ← map_mul,
        mul_inv_cancel, Units.val_one]
      exact one_mem _)
  refine ⟨h1, h2, fun V Γ h h' => ?_⟩
  obtain ⟨f, -, -⟩ := h.isomorphic h1
  obtain ⟨f', -, -⟩ := h'.isomorphic h2
  have h3 := Fintype.card_congr (f.symm.trans f')
  simp only [Fintype.card_option, Fintype.card_perm, Fintype.card_fin] at h3
  exact absurd h3 (by decide)

/-- A subfactor whose principal graph and dual principal graph differ. In the von Neumann
algebra `M` of the wreath product of the group of the permutations of `ℕ` by the symmetric group
on three letters, let `N` be the von Neumann algebra of the subgroup of the elements whose
permutation of the three letters is trivial. Both are factors of type II₁, `M` is the crossed
product of `N` by the symmetric group on three letters, and the index is `[M : N] = 6`. The
principal graph is the star with six rays, pointed at the end of a ray. The dual principal graph
has four vertices: the `M`-`N` bimodule `M` is joined by one edge to the base vertex, by one
edge to a second vertex and by two edges to a third one; the index `6` is the square of its
norm. No pointed graph is both the principal graph and the dual principal graph of `N` in `M`. -/
theorem exists_isIIOneFactor_isPrincipalGraph_not_isDualPrincipalGraph :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = 6 ∧
        IsPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Option (Equiv.Perm (Fin 3)) => if v.isSome = w.isSome then 0 else 1,
            fun v w => by simp only [eq_comm], some 1⟩ :
            PointedGraph (Option (Equiv.Perm (Fin 3)))) ∧
        IsDualPrincipalGraph (asSubalgebra N M) dualPermThree ∧
        (∀ (V : Type) (Γ : PointedGraph V),
          IsDualPrincipalGraph (asSubalgebra N M) Γ →
          Γ.graphNorm ^ 2 = 6) ∧
        ∀ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (asSubalgebra N M) Γ →
          ¬ IsDualPrincipalGraph (asSubalgebra N M) Γ := by
  have hN := GroupVonNeumann.isIIOneFactor_groupVN_of_le (le_refl (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)).ker)
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  have hM := GroupVonNeumann.isIIOneFactor_groupVN_of_le le_top
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  have h := isPrincipalGraph_groupVN_ker_perm_three.{0}
    (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
    SemidirectProduct.inr SemidirectProduct.rightHom_inr
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  refine ⟨GroupVonNeumann.GroupL2 ((Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3)),
    inferInstance, inferInstance, inferInstance, GroupVonNeumann.groupVN _,
    GroupVonNeumann.groupVN ⊤, hN, hM, GroupVonNeumann.groupVN_mono le_top,
    GroupVonNeumann.jonesIndex_groupVN_ker_rightHom_perm, h.1, h.2.1, fun V Γ hΓ => ?_, h.2.2⟩
  rw [(hΓ.isomorphic h.2.1).graphNorm_eq, graphNorm_dual_perm_three,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num), ENNReal.ofReal_ofNat]

/-! ### A crossed product by a subgroup that is not normal -/

/-- The principal graph needs the tensor powers. Let `π` be a homomorphism from a group `G` onto
a finite group `Q`, split by `r`, such that every nontrivial element of `G` has infinitely many
conjugates under the kernel of `π`, so that the von Neumann algebra `M = L(G)` is the crossed
product of the factor `L(ker π)` by `Q`. Let `H = {1, s}` be a subgroup of order two of `Q` that
is not normal, `t⁻¹ s⁻¹ t ∉ H`, and `N` the von Neumann algebra of its preimage. Then every
principal graph of `N` in `M` has a vertex at distance at least three from the base vertex: it
is not the base vertex, is not joined to it, and is not joined to any of its neighbours. And in
every labelling of the graph of the irreducible `N`-`N` and `N`-`M` bimodules some vertex carries
an `N`-`M` sub-bimodule of a tensor power with at least two factors: the bimodule `M` with the
left action of `s` changed by a sign lies in `M ⊗_N M` and is not isomorphic to a sub-bimodule of
`M` (`Subfactor.isEmpty_linearEquiv_signSubmodule`). -/
theorem exists_adj_base_eq_zero_of_isPrincipalGraph_groupVN_comap {G : Type*} [Group G]
    {Q : Type*} [Group Q] [Fintype Q] (π : G →* Q) (r : Q →* G) (hr : ∀ q, π (r q) = q)
    (hne : ∃ g ∈ π.ker, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ π.ker, k = h * g * h⁻¹}.Infinite)
    (H : Subgroup Q) {s t : Q} (hs : s ∈ H) (hs1 : s ≠ 1) (hH : ∀ q ∈ H, q = 1 ∨ q = s)
    (ht : t⁻¹ * s⁻¹ * t ∉ H) :
    let N := asSubalgebra (GroupVonNeumann.groupVN (H.comap π))
        (GroupVonNeumann.groupVN (⊤ : Subgroup G))
    (∀ (V : Type v) (Γ : PointedGraph V), IsPrincipalGraph N Γ →
      ∃ x : V, x ≠ Γ.base ∧ Γ.adj Γ.base x = 0 ∧ ∀ y : V, Γ.adj Γ.base y ≠ 0 → Γ.adj y x = 0) ∧
    ∀ (V : Type v) (Γ : PointedGraph V) (X : V → Label N N), IsLabelling N N Γ X →
      ∃ (x : V) (k : ℕ+) (S : Submodule (↥N ⊗[ℂ] (↥(⊤ : Subalgebra ℂ
        ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra))ᵐᵒᵖ) (TensorPower N k)),
        1 < k ∧ X x = Sum.inr ⟨k, S⟩ := by
  intro N
  obtain ⟨E, -, hE, -, hE1, hE0⟩ := GroupVonNeumann.exists_linearMap_expectation (H.comap π)
  have hK : π.ker ≤ H.comap π := fun k hk => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hk]
    exact H.one_mem
  have hss : s * s = 1 := by
    rcases hH _ (H.mul_mem hs hs) with h | h
    · exact h
    · exact absurd (mul_eq_left.1 h) hs1
  have hAN : asSubalgebra (GroupVonNeumann.groupVN π.ker)
      (GroupVonNeumann.groupVN (⊤ : Subgroup G)) ≤
      asSubalgebra (GroupVonNeumann.groupVN (H.comap π))
          (GroupVonNeumann.groupVN (⊤ : Subgroup G)) :=
    fun x hx => GroupVonNeumann.groupVN_mono hK hx
  have hA := (GroupVonNeumann.isIIOneFactor_groupVN π.ker hne
    (fun g _ hg => hICC g hg)).isSimpleRing_comap (GroupVonNeumann.groupVN_mono le_top)
  have hdec := fun n hn => GroupVonNeumann.exists_eq_add_mul_leftRegularUnit_of_section π r hr
    (map_one r) H hs1 hH (m := n) hn
  have hu := fun (q : Q) a ha =>
    GroupVonNeumann.leftRegularUnit_mul_mul_inv_mem π.ker (r q) (x := a) ha
  have hss' : (↑(GroupVonNeumann.leftRegularUnit (r s)) :
      ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra) *
      ↑(GroupVonNeumann.leftRegularUnit (r s)) ∈
      asSubalgebra (GroupVonNeumann.groupVN π.ker) (GroupVonNeumann.groupVN (⊤ : Subgroup G)) := by
    rw [← Units.val_mul, ← GroupVonNeumann.leftRegularUnit_mul, ← map_mul, hss, map_one,
      GroupVonNeumann.leftRegularUnit_one]
    exact one_mem _
  have hsN : (↑(GroupVonNeumann.leftRegularUnit (r s)) :
      ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra) ∈
      asSubalgebra (GroupVonNeumann.groupVN (H.comap π))
          (GroupVonNeumann.groupVN (⊤ : Subgroup G)) :=
    GroupVonNeumann.leftRegular_mem_groupVN (by
      rw [Subgroup.mem_comap, hr]
      exact hs)
  have hdecM : ∀ m : ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra,
      ∃ a : Q → ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra,
        (∀ q, a q ∈ asSubalgebra (GroupVonNeumann.groupVN π.ker)
            (GroupVonNeumann.groupVN (⊤ : Subgroup G))) ∧
        m = ∑ q, a q * ↑(GroupVonNeumann.leftRegularUnit (r q)) := fun m => by
    obtain ⟨a, ha, -, h⟩ := GroupVonNeumann.exists_eq_sum_mul_leftRegularUnit π.ker r
      (GroupVonNeumann.existsUnique_mul_inv_mem_ker_of_section π r hr) (Λ := ⊤) le_top
      (m := m) m.2
    exact ⟨a, ha, h⟩
  have hcent := GroupVonNeumann.exists_eq_smul_one_of_comm_comap_groupVN π.ker hICC
  have hE0' : E (↑(GroupVonNeumann.leftRegularUnit (r t))⁻¹ *
      ↑(GroupVonNeumann.leftRegularUnit (r s))⁻¹ *
      ↑(GroupVonNeumann.leftRegularUnit (r t))) = 0 := by
    rw [← Units.val_mul, ← Units.val_mul, GroupVonNeumann.leftRegularUnit_inv,
      GroupVonNeumann.leftRegularUnit_inv, ← GroupVonNeumann.leftRegularUnit_mul,
      ← GroupVonNeumann.leftRegularUnit_mul]
    refine hE0 _ fun h => ht ?_
    rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, map_inv, hr, hr] at h
    exact h
  exact ⟨fun V Γ h => exists_adj_base_eq_zero_of_isPrincipalGraph _ _
      (GroupVonNeumann.leftRegularUnit (r s)) (GroupVonNeumann.leftRegularUnit (r t)) hAN hA hdec
      (fun a ha => (hu s a ha).2) (fun a ha => (hu t a ha).2) hss' hsN
      (fun q => GroupVonNeumann.leftRegularUnit (r q)) (fun q a ha => (hu q a ha).1)
      (fun q a ha => (hu q a ha).2) hdecM hcent E hE (hE1 1 (one_mem _)) hE0' h,
    fun V Γ X hX => exists_one_lt_eq_inr_of_isLabelling _ _
      (GroupVonNeumann.leftRegularUnit (r s)) (GroupVonNeumann.leftRegularUnit (r t)) hAN hA hdec
      (fun a ha => (hu s a ha).2) (fun a ha => (hu t a ha).2) hss' hsN
      (fun q => GroupVonNeumann.leftRegularUnit (r q)) (fun q a ha => (hu q a ha).1)
      (fun q a ha => (hu q a ha).2) hdecM hcent E hE (hE1 1 (one_mem _)) hE0' hX⟩

/-- A subfactor of index three whose principal graph reaches distance three. In the von Neumann
algebra `M` of the wreath product of the group of the permutations of `ℕ` by the symmetric group
on three letters, let `N` be the von Neumann algebra of the subgroup of the elements whose
permutation of the three letters fixes the letter `2`. Both are factors of type II₁, the index
is `[M : N] = 3`, and `N` has a principal graph in `M`. Every principal graph of `N` in `M` has a
vertex at distance at least three from the base vertex: it is not the base vertex, is not joined
to it, and is not joined to any of its neighbours. In particular the graph with three vertices on
a line, pointed at an end, which is the principal graph of the subfactors of index two, is not
the principal graph of `N` in `M`. -/
theorem exists_isIIOneFactor_isPrincipalGraph_far :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = 3 ∧
        (∃ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (asSubalgebra N M) Γ) ∧
        (∀ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (asSubalgebra N M) Γ →
          ∃ x : V, x ≠ Γ.base ∧ Γ.adj Γ.base x = 0 ∧
            ∀ y : V, Γ.adj Γ.base y ≠ 0 → Γ.adj y x = 0) ∧
        ¬ IsPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
            fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)) := by
  have hK : (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)).ker ≤
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).comap SemidirectProduct.rightHom :=
    fun k hk => by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hk]
      exact Subgroup.one_mem _
  have hN := GroupVonNeumann.isIIOneFactor_groupVN_of_le hK
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  have hM := GroupVonNeumann.isIIOneFactor_groupVN_of_le le_top
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  have hNM := GroupVonNeumann.groupVN_mono (le_top :
    (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).comap (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) ≤ ⊤)
  have hfar := (exists_adj_base_eq_zero_of_isPrincipalGraph_groupVN_comap.{0}
    (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
    SemidirectProduct.inr SemidirectProduct.rightHom_inr
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
    (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) GroupVonNeumann.swap_mem_stabilizer
    (by decide) (fun q hq => GroupVonNeumann.eq_one_or_eq_swap_of_mem_stabilizer hq)
    GroupVonNeumann.swap_mul_swap_mul_swap_notMem_stabilizer).1
  refine ⟨GroupVonNeumann.GroupL2 ((Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3)),
    inferInstance, inferInstance, inferInstance, GroupVonNeumann.groupVN _,
    GroupVonNeumann.groupVN ⊤, hN, hM, hNM, GroupVonNeumann.jonesIndex_groupVN_comap_stabilizer,
    (exists_isPrincipalGraph_of_isIIOneFactor _ _ hN hM hNM
      (by simp [GroupVonNeumann.jonesIndex_groupVN_comap_stabilizer])).1, hfar, fun h => ?_⟩
  obtain ⟨x, hx0, hx1, hx2⟩ := hfar _ _ h
  have key : ∀ x : Fin 3, x ≠ 0 →
      (if (0 : Fin 3).val + x.val = 1 ∨ (0 : Fin 3).val + x.val = 3 then 1 else 0 : ℕ) = 0 →
      (if (1 : Fin 3).val + x.val = 1 ∨ (1 : Fin 3).val + x.val = 3 then 1 else 0 : ℕ) ≠ 0 := by
    decide
  exact key x hx0 hx1 (hx2 1 (by decide))

/-- The principal graph of a crossed product by a subgroup that is not normal. Let `π` be a
homomorphism from a group `G` onto a group `Q` with the six elements `1`, `s`, `w`, `s w`, `w s`
and `s w s`, split by a homomorphism `r`, such that every nontrivial element of `G` has
infinitely many conjugates under the kernel of `π`, so that the von Neumann algebra `M = L(G)`
is the crossed product of the factor `L(ker π)` by `Q`. Let `H = {1, s}` be a subgroup of order
two of `Q` that is not normal, `w s w⁻¹ ≠ s`, and `N` the von Neumann algebra of its preimage.
Then the principal graph of `N` in `M` is the line with five vertices, pointed at an end: the
`N`-`N` bimodule `N`, the `N`-`M` bimodule `M`, the `N`-`N` bimodule `N λ(r w) N`, the bimodule
`M` with the left action of `s` changed by a sign, which lies in `M ⊗_N M`, and the bimodule `N`
with the sign changed (`Subfactor.isPrincipalGraph_of_sign`). -/
theorem isPrincipalGraph_groupVN_comap_line {G : Type*} [Group G] {Q : Type*} [Group Q]
    [Fintype Q] (π : G →* Q) (r : Q →* G) (hr : ∀ q, π (r q) = q) (hne : ∃ g ∈ π.ker, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ π.ker, k = h * g * h⁻¹}.Infinite)
    (H : Subgroup Q) {s w : Q} (hs : s ∈ H) (hs1 : s ≠ 1) (hH : ∀ q ∈ H, q = 1 ∨ q = s)
    (hw : w * s * w⁻¹ ≠ s)
    (hQ : ∀ q : Q, q = 1 ∨ q = s ∨ q = w ∨ q = s * w ∨ q = w * s ∨ q = s * w * s) :
    IsPrincipalGraph
      (asSubalgebra (GroupVonNeumann.groupVN (H.comap π))
          (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
      (⟨fun v w : Fin 5 => if v.val + 1 = w.val ∨ w.val + 1 = v.val then 1 else 0,
        fun v w => by simp only [or_comm], 0⟩ : PointedGraph (Fin 5)) := by
  obtain ⟨E, -, hEl, hEr, hE1, hE0⟩ := GroupVonNeumann.exists_linearMap_expectation π.ker
  have hK : π.ker ≤ H.comap π := fun k hk => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hk]
    exact H.one_mem
  have hss : s * s = 1 := by
    rcases hH _ (H.mul_mem hs hs) with h | h
    · exact h
    · exact absurd (mul_eq_left.1 h) hs1
  have hcent := GroupVonNeumann.exists_eq_smul_one_of_comm_comap_groupVN π.ker hICC
  exact isPrincipalGraph_of_sign _
    (asSubalgebra (GroupVonNeumann.groupVN π.ker) (GroupVonNeumann.groupVN (⊤ : Subgroup G)))
    (MonoidHom.mk' (fun q => GroupVonNeumann.leftRegularUnit (r q)) fun a b => by
      rw [map_mul, GroupVonNeumann.leftRegularUnit_mul]) s w E
    (fun x hx => GroupVonNeumann.groupVN_mono hK hx)
    ((GroupVonNeumann.isIIOneFactor_groupVN π.ker hne
      (fun g _ hg => hICC g hg)).isSimpleRing_comap (GroupVonNeumann.groupVN_mono le_top))
    ((GroupVonNeumann.isIIOneFactor_groupVN_of_le hK hne hICC).isSimpleRing_comap
      (GroupVonNeumann.groupVN_mono le_top))
    (GroupVonNeumann.leftRegular_mem_groupVN (by
      rw [Subgroup.mem_comap, hr]
      exact hs))
    (fun n hn => GroupVonNeumann.exists_eq_add_mul_leftRegularUnit_of_section π r hr
      (map_one r) H hs1 hH (m := n) hn)
    (fun q a ha => (GroupVonNeumann.leftRegularUnit_mul_mul_inv_mem π.ker (r q) (x := a) ha).1)
    (fun m => by
      obtain ⟨a, ha, -, h⟩ := GroupVonNeumann.exists_eq_sum_mul_leftRegularUnit π.ker r
        (GroupVonNeumann.existsUnique_mul_inv_mem_ker_of_section π r hr) (Λ := ⊤) le_top
        (m := m) m.2
      exact ⟨a, ha, h⟩)
    hcent hEl hEr (hE1 1 (one_mem _))
    (fun q hq => hE0 (r q) fun h => hq (by rwa [MonoidHom.mem_ker, hr] at h))
    hs1 hss hw hQ

/-- The line with five vertices has norm `√3`. -/
theorem graphNorm_line_five :
    (⟨fun v w : Fin 5 => if v.val + 1 = w.val ∨ w.val + 1 = v.val then 1 else 0,
      fun v w => by simp only [or_comm], 0⟩ : PointedGraph (Fin 5)).graphNorm =
      ENNReal.ofReal (Real.sqrt 3) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine PointedGraph.graphNorm_eq_of_pos_eigenvector _
    (fun v => if v = 2 then 2 else if v = 1 ∨ v = 3 then Real.sqrt 3 else 1) (fun v => ?_)
    (fun v => ?_)
  · split_ifs
    · exact two_pos
    · exact Real.sqrt_pos.2 (by norm_num)
    · exact one_pos
  · fin_cases v
    · simp [Fin.sum_univ_five]
    · simp [Fin.sum_univ_five, h3]
      norm_num
    · simp [Fin.sum_univ_five]
      ring
    · simp [Fin.sum_univ_five, h3]
      norm_num
    · simp [Fin.sum_univ_five]

/-- A subfactor of index three with its principal graph. In the von Neumann algebra `M` of the
wreath product of the group of the permutations of `ℕ` by the symmetric group on three letters,
let `N` be the von Neumann algebra of the subgroup of the elements whose permutation of the
three letters fixes the letter `2`. Both are factors of type II₁, the index is `[M : N] = 3`,
and the principal graph of `N` in `M` is the line with five vertices, pointed at an end. The
square of the norm of every principal graph of `N` in `M` is the index, and the subfactor has
finite depth. -/
theorem exists_isIIOneFactor_isPrincipalGraph_line_five :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = 3 ∧
        IsPrincipalGraph (asSubalgebra N M)
          (⟨fun v w : Fin 5 => if v.val + 1 = w.val ∨ w.val + 1 = v.val then 1 else 0,
            fun v w => by simp only [or_comm], 0⟩ : PointedGraph (Fin 5)) ∧
        (∀ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (asSubalgebra N M) Γ →
          Γ.graphNorm ^ 2 = VonNeumannAlgebra.jonesIndex N M) ∧
        IsFiniteDepth (asSubalgebra N M) := by
  have hK : (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)).ker ≤
      (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).comap SemidirectProduct.rightHom :=
    fun k hk => by
      rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hk]
      exact Subgroup.one_mem _
  have hN := GroupVonNeumann.isIIOneFactor_groupVN_of_le hK
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  have hM := GroupVonNeumann.isIIOneFactor_groupVN_of_le le_top
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
  have hNM := GroupVonNeumann.groupVN_mono (le_top :
    (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)).comap (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3)) ≤ ⊤)
  have hline := isPrincipalGraph_groupVN_comap_line
    (SemidirectProduct.rightHom :
      (Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3))
    SemidirectProduct.inr SemidirectProduct.rightHom_inr
    GroupVonNeumann.exists_mem_ker_rightHom_perm_ne_one
    GroupVonNeumann.infinite_conj_ker_rightHom_perm
    (MulAction.stabilizer (Equiv.Perm (Fin 3)) (2 : Fin 3)) (s := Equiv.swap 0 1)
    (w := Equiv.swap 1 2) GroupVonNeumann.swap_mem_stabilizer
    (by decide) (fun q hq => GroupVonNeumann.eq_one_or_eq_swap_of_mem_stabilizer hq)
    (by decide) (by decide)
  refine ⟨GroupVonNeumann.GroupL2 ((Fin 3 → Equiv.Perm ℕ) ⋊[mulAutArrow] Equiv.Perm (Fin 3)),
    inferInstance, inferInstance, inferInstance, GroupVonNeumann.groupVN _,
    GroupVonNeumann.groupVN ⊤, hN, hM, hNM, GroupVonNeumann.jonesIndex_groupVN_comap_stabilizer,
    hline, fun V Γ h => ?_, hline.isFiniteDepth_iff.2 inferInstance⟩
  rw [(h.isomorphic hline).graphNorm_eq, graphNorm_line_five,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg 3), Real.sq_sqrt (by norm_num),
    GroupVonNeumann.jonesIndex_groupVN_comap_stabilizer]
  exact ENNReal.ofReal_ofNat 3

/-! ### A subfactor without finite depth -/

/-- An inclusion without finite depth, in algebraic form. Let `N` be a simple ring, `Θ` an
automorphism of `M` that maps `N` onto itself, and `w` an element of `M` with `a w = w Θ(a)` for
all `a` in `N`, such that the tensors `w ⊗ ⋯ ⊗ w` do not vanish: there is a linear map `F` on `M`
with `F (a m) = Θ(a) F(m)`, `F (m a) = F(m) a` and `F w = 1`. If no power `Θ^d`, `d ≥ 1`, is
inner on `N`, in the sense that no nonzero `b` in `N` has `a b = b Θ^d(a)` for all `a` in `N`,
then `N` does not have finite depth in `M`: the tensors `w ⊗ ⋯ ⊗ w` generate infinitely many
irreducible `N`-`N` bimodules that are pairwise not isomorphic. This is the case for the
inclusion `a ↦ diag(a, θ(a))` of `N` in the `2 × 2` matrices over it, when no power of the
automorphism `θ` is inner. -/
theorem not_isFiniteDepth_of_twist (N : Subalgebra ℂ M) (hN : IsSimpleRing N) (Θ : M ≃ₐ[ℂ] M)
    (hΘ : ∀ a ∈ N, Θ a ∈ N) (hΘ' : ∀ a ∈ N, Θ.symm a ∈ N) (w : M)
    (hw : ∀ a ∈ N, a * w = w * Θ a) (F : M →ₗ[ℂ] M)
    (hF₁ : ∀ a ∈ N, ∀ m, F (a * m) = Θ a * F m) (hF₂ : ∀ a ∈ N, ∀ m, F (m * a) = F m * a)
    (hFw : F w = 1)
    (hout : ∀ d : ℕ, d ≠ 0 → ∀ b ∈ N, (∀ a ∈ N, a * b = b * (⇑Θ)^[d] a) → b = 0) :
    ¬ IsFiniteDepth N := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  rintro ⟨V, hV, Γ, -, X, ⟨-, -, hcomplete, -⟩, -⟩
  have hirr : ∀ k : ℕ, Label.IsIrreducible (Sum.inl ⟨k.succPNat, Submodule.span
      (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ) {TensorPowerSucc.mk N k (FreePower.tprod k fun _ => w)}⟩ : Label N N) :=
    fun k => isSimpleModule_span_mk_tprod_const hN hΘ hΘ' hw hF₁ hF₂ hFw k
  choose v hv using fun k => hcomplete _ (hirr k)
  have key : ∀ k d : ℕ, d ≠ 0 → v (k + d) ≠ v k := by
    intro k d hd h
    have h1 : Label.Iso (Sum.inl ⟨(k + d).succPNat, Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
          {TensorPowerSucc.mk N (k + d) (FreePower.tprod (k + d) fun _ => w)}⟩ : Label N N)
        (Sum.inl ⟨k.succPNat, Submodule.span (↥N ⊗[ℂ] (↥N)ᵐᵒᵖ)
          {TensorPowerSucc.mk N k (FreePower.tprod k fun _ => w)}⟩ : Label N N) :=
      Label.iso_trans (hv (k + d)) (h ▸ Label.iso_symm (hv k))
    exact not_nonempty_linearEquiv_span_mk_tprod_const_add hΘ hΘ' hw hF₁ hF₂ hFw k d
      (hout d hd) h1
  obtain ⟨j, k, hjk, hvjk⟩ := Finite.exists_ne_map_eq_of_infinite v
  rcases Nat.lt_or_gt_of_ne hjk with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact key j (d + 1) (Nat.succ_ne_zero d) (by rw [← add_assoc]; exact hvjk.symm)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
    exact key k (d + 1) (Nat.succ_ne_zero d) (by rw [← add_assoc]; exact hvjk)

/-- A subfactor of index four without finite depth. In the affine group of the rational line let
`Λ` be the normal subgroup of the maps `x ↦ a x + b` whose ratio `a` has `2`-adic valuation `0`,
and let `θ` be the automorphism of the factor `L(Λ)` of type II₁ given by conjugation with the
left translation by the homothety of ratio `2`; no power of `θ` is inner. The image `N` of the
inclusion `x ↦ diag(x, θ(x))` of `L(Λ)` in the `2 × 2` matrices `M` over `L(Λ)` is a subfactor
of type II₁ of index `4` that does not have finite depth: it has a principal graph, and every
principal graph of `N` in `M` has infinitely many vertices. -/
theorem exists_isIIOneFactor_not_isFiniteDepth :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = 4 ∧
        ¬ IsFiniteDepth (asSubalgebra N M) ∧
        (∃ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (asSubalgebra N M) Γ) ∧
        ∀ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (asSubalgebra N M) Γ →
            Infinite V := by
  obtain ⟨N, M, hN, hM, hNM, hidx, Θ, w, F, hΘ, hΘ', hw, hF₁, hF₂, hFw, hout⟩ :=
    GroupVonNeumann.exists_twist_groupVN_valAffine
  have hnot := not_isFiniteDepth_of_twist _ (hN.isSimpleRing_comap hNM) Θ hΘ hΘ' w hw F hF₁ hF₂
    hFw hout
  exact ⟨_, inferInstance, inferInstance, inferInstance, N, M, hN, hM, hNM, hidx, hnot,
    (exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hNM (by simp [hidx])).1, fun V Γ h =>
      not_finite_iff_infinite.1 fun hfin => hnot (h.isFiniteDepth_iff.2 hfin)⟩

/-- The matrices of size two are free, hence finitely generated projective, over the twisted
diagonal. -/
theorem finite_and_projective_range_twistedDiagonal {A : Type u} [Ring A] [Algebra ℂ A]
    (θ : A ≃ₐ[ℂ] A) :
    Module.Finite (twistedDiagonal θ).range (Matrix (Fin 2) (Fin 2) A) ∧
      Module.Projective (twistedDiagonal θ).range (Matrix (Fin 2) (Fin 2) A) := by
  refine finite_and_projective_of_free _ (fun x : Fin 2 × Fin 2 => Matrix.single x.1 x.2 (1 : A))
    (fun m => ?_) fun a ha h => ?_
  · obtain ⟨n, hn, -⟩ := existsUnique_sum_twistedDiagonal_mul θ m
    exact ⟨fun x => twistedDiagonal θ (n x.1 x.2), fun x => AlgHom.mem_range_self _ _, by
      rw [Fintype.sum_prod_type]; exact hn⟩
  · choose c hc using ha
    obtain ⟨n, -, huniq⟩ := existsUnique_sum_twistedDiagonal_mul θ
      (0 : Matrix (Fin 2) (Fin 2) A)
    rintro ⟨i, j⟩
    have h0 : (fun _ _ : Fin 2 => (0 : A)) = n := huniq _ (by simp)
    have h1 : (fun i j => c (i, j)) = n := huniq _ (by
      rw [← h, Fintype.sum_prod_type]
      simp only [← hc]
      rfl)
    rw [← hc]
    have h2 : c (i, j) = 0 := congrFun (congrFun (h1.trans h0.symm) i) j
    change twistedDiagonal θ (c (i, j)) = 0
    rw [h2, map_zero]

/-- Finite rank does not give finite depth, in the matrices of size two. Let `A` be a simple
complex algebra and `θ` an automorphism of `A` no power `θ^d`, `d ≥ 1`, of which is inner, in the
sense that no nonzero `v` has `a v = v θ^d(a)` for all `a`. Let `N` be the subalgebra of the
matrices `diag(a, θ(a))` in the `2 × 2` matrices over `A`. Then `N` is a simple ring, the matrices
are free of rank four as a left module over `N`, on the four matrix units, and `N` has a
principal graph, but `N` does not have finite depth: the tensor powers contain the bimodules `A`
with the right action twisted by all the powers of `θ`. -/
theorem not_isFiniteDepth_twisted_diagonal {A : Type u} [Ring A] [Algebra ℂ A] [IsSimpleRing A]
    (θ : A ≃ₐ[ℂ] A) (hθ : ∀ d : ℕ, d ≠ 0 → ∀ v : A, (∀ a, a * v = v * (⇑θ)^[d] a) → v = 0)
    (N : Subalgebra ℂ (Matrix (Fin 2) (Fin 2) A))
    (hN : ∀ m, m ∈ N ↔ ∃ a, m = Matrix.diagonal ![a, θ a]) :
    IsSimpleRing N ∧
      (∀ m : Matrix (Fin 2) (Fin 2) A, ∃! n : Fin 2 → Fin 2 → A,
        m = ∑ i, ∑ j, Matrix.diagonal ![n i j, θ (n i j)] * Matrix.single i j 1) ∧
      (∃ (V : Type u) (Γ : PointedGraph V), IsPrincipalGraph N Γ) ∧ ¬ IsFiniteDepth N := by
  have hrange : N = (twistedDiagonal θ).range := by
    ext m
    rw [hN, AlgHom.mem_range]
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a, twistedDiagonal_apply θ a⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, twistedDiagonal_apply θ a⟩
  subst hrange
  have hS := isSimpleRing_range_twistedDiagonal θ
  refine ⟨hS, fun m => ?_, exists_isPrincipalGraph_iff.2 ⟨hS, finite_and_projective_range_twistedDiagonal θ⟩, ?_⟩
  · simpa only [twistedDiagonal_apply] using existsUnique_sum_twistedDiagonal_mul θ m
  · refine not_isFiniteDepth_of_twist _ hS θ.mapMatrix ?_ ?_ (Matrix.single 1 0 1) ?_
      (twistedEntry θ) ?_ ?_ (twistedEntry_single θ) ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨θ a, (mapMatrix_twistedDiagonal θ a).symm⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨θ.symm a, (mapMatrix_symm_twistedDiagonal θ a).symm⟩
    · rintro _ ⟨a, rfl⟩
      exact twistedDiagonal_mul_single θ a
    · rintro _ ⟨a, rfl⟩ m
      exact twistedEntry_mul_left θ a m
    · rintro _ ⟨a, rfl⟩ m
      exact twistedEntry_mul_right θ m a
    · rintro d hd _ ⟨v, rfl⟩ h
      exact eq_zero_of_twistedDiagonal_mul_eq θ d (hθ d hd) v fun a => h _ ⟨a, rfl⟩

/-- An inclusion of finite rank without finite depth. Some complex algebra `M` has a subalgebra
`N` that is a simple ring and has a principal graph, over which `M` is finitely generated as a
left module, and that does not have finite depth: the rational functions `f` over `ℂ` in the
`2 × 2` matrices over them, as the matrices `diag(f(t), f(t + 1))`. -/
theorem exists_finite_not_isFiniteDepth :
    ∃ (M : Type) (_ : Ring M) (_ : Algebra ℂ M) (N : Subalgebra ℂ M),
      IsSimpleRing N ∧ Module.Finite N M ∧
        (∃ (V : Type) (Γ : PointedGraph V), IsPrincipalGraph N Γ) ∧ ¬ IsFiniteDepth N := by
  obtain ⟨h1, -, h3, h4⟩ := not_isFiniteDepth_twisted_diagonal ratFuncShift
    eq_zero_of_mul_eq_mul_iterate_ratFuncShift (twistedDiagonal ratFuncShift).range fun m => by
      rw [AlgHom.mem_range]
      exact ⟨fun ⟨a, h⟩ => ⟨a, by rw [← h, twistedDiagonal_apply]⟩,
        fun ⟨a, h⟩ => ⟨a, by rw [h, twistedDiagonal_apply]⟩⟩
  exact ⟨Matrix (Fin 2) (Fin 2) (RatFunc ℂ), inferInstance, inferInstance,
    (twistedDiagonal ratFuncShift).range, h1, finite_range_twistedDiagonal ratFuncShift, h3, h4⟩

/-- The dual principal graph of the subfactor of index four without finite depth. For the
inclusion `x ↦ diag(x, θ(x))` of `L(Λ)` in the `2 × 2` matrices `M` over `L(Λ)` of
`exists_isIIOneFactor_not_isFiniteDepth`, with image `N`, the conjugation by `diag(1, λ_t)` is an
automorphism `Θ` of `M` that maps `N` into itself, fixes the matrix units and has no inner power
on `M`. This subfactor of type II₁ of index `4` has a principal graph and a dual principal graph,
every principal graph of `N` in `M` has infinitely many vertices, and so has every dual principal
graph: for a basis `b i` of `M` over `N` with dual basis `d i` and the matrix unit `w`, the sums
`∑ i, b i ⊗ w ⊗ ⋯ ⊗ w ⊗ d i` generate irreducible `M`-`M` bimodules, one in each tensor power of
`M` over `N`, that are pairwise not isomorphic. -/
theorem exists_isIIOneFactor_infinite_of_isDualPrincipalGraph :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H), N.IsIIOneFactor ∧ M.IsIIOneFactor ∧ N ≤ M ∧
        VonNeumannAlgebra.jonesIndex N M = 4 ∧
        (∃ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (asSubalgebra N M) Γ) ∧
        (∀ (V : Type) (Γ : PointedGraph V),
          IsPrincipalGraph (asSubalgebra N M) Γ →
            Infinite V) ∧
        (∃ (V : Type) (Γ : PointedGraph V),
          IsDualPrincipalGraph (asSubalgebra N M) Γ) ∧
        ∀ (V : Type) (Γ : PointedGraph V),
          IsDualPrincipalGraph (asSubalgebra N M) Γ →
            Infinite V := by
  obtain ⟨N, M, hN, hM, hNM, hidx, ⟨Θ₀, w₀, F, hΘ₀, hΘ₀', hw₀, hF₁, hF₂, hFw, hout₀⟩,
      Θ, w, p, b, d, c, hΘ, hw, hc, hb, hd, hcΘ, hp, hΘb, hΘd, hΘw, hΘp, hpwp, hsum, hout⟩ :=
    GroupVonNeumann.exists_twist_groupVN_valAffine_dual
  have hnot := not_isFiniteDepth_of_twist _ (hN.isSimpleRing_comap hNM) Θ₀ hΘ₀ hΘ₀' w₀ hw₀ F hF₁
    hF₂ hFw hout₀
  exact ⟨_, inferInstance, inferInstance, inferInstance, N, M, hN, hM, hNM, hidx,
    (exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hNM (by simp [hidx])).1,
    fun V Γ h => not_finite_iff_infinite.1 fun hfin => hnot (h.isFiniteDepth_iff.2 hfin),
    (exists_isPrincipalGraph_of_isIIOneFactor N M hN hM hNM (by simp [hidx])).2,
    fun V Γ h => infinite_of_isDualPrincipalGraph_of_sum_bridge hM.isSimpleRing hΘ hw hc hb hd hcΘ
      hp hΘb hΘd hΘw hΘp hpwp hsum hout h⟩

/-! ### Central vectors and closed walks -/

/-- Central vectors and walks on the principal graphs, for a simple ring `M` with centre `ℂ` in
itself. For every number `k` of factors, the dimension of the space of the vectors `t` of the
tensor power with `n t = t n` for all `n` is the number of walks of length `2 k` from the base
vertex to itself on the principal graph and on the dual principal graph, in any presentation on
finitely many vertices; the entries of the powers of the adjacency matrix count the walks. Both
numbers are `1`. -/
theorem finrank_central_top_eq_walks [IsSimpleRing M] [Algebra.IsCentral ℂ M]
    {V : Type v} [Fintype V] [DecidableEq V] {Γ : PointedGraph V}
    (h : IsPrincipalGraph (⊤ : Subalgebra ℂ M) Γ ∨ IsDualPrincipalGraph (⊤ : Subalgebra ℂ M) Γ)
    (k : ℕ+) :
    Set.finrank ℂ {t : TensorPower (⊤ : Subalgebra ℂ M) k | ∀ n : (⊤ : Subalgebra ℂ M),
        ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} =
        (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base ∧
      (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base = 1 := by
  have hiso : (PointedGraph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2)) 0).Isomorphic Γ :=
    h.elim isPrincipalGraph_top.isomorphic isDualPrincipalGraph_top.isomorphic
  have hw : (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base = 1 :=
    (hiso.pow_base _).trans (PointedGraph.pow_edge_base k)
  refine ⟨Eq.trans ?_ hw.symm, hw⟩
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  exact (TensorPowerSucc.setFinrank_central ⊤ k).trans (TensorPowerSucc.finrank_central_top k)

/-- Central vectors and walks on the principal graphs, for the scalars `N` in the matrices of
size `n + 1`. Every vector is central, and the dimension `(n + 1) ^ (2 k)` of the tensor power
with `k` factors is the number of walks of length `2 k` from the base vertex to itself on the
principal graph and on the dual principal graph. -/
theorem finrank_central_bot_matrix_eq_walks (n : ℕ)
    (N : Subalgebra ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) (hN : N = ⊥) {V : Type v}
    [Fintype V] [DecidableEq V] {Γ : PointedGraph V}
    (h : IsPrincipalGraph N Γ ∨ IsDualPrincipalGraph N Γ) (k : ℕ+) :
    Set.finrank ℂ {t : TensorPower N k | ∀ a : N,
        ((a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ⊗ₜ[ℂ]
            op (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) • t =
          ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) ⊗ₜ[ℂ]
            op (a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)) • t} =
        (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base ∧
      (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base = (n + 1) ^ (2 * (k : ℕ)) := by
  subst hN
  have hiso : (⟨fun v w : Fin 2 => if v = w then 0 else n + 1, fun v w => by simp only [eq_comm],
      0⟩ : PointedGraph (Fin 2)).Isomorphic Γ :=
    h.elim (isPrincipalGraph_bot_matrix n).isomorphic (isDualPrincipalGraph_bot_matrix n).isomorphic
  have hw : (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base = (n + 1) ^ (2 * (k : ℕ)) :=
    (hiso.pow_base _).trans (PointedGraph.pow_edges_base (n + 1) k)
  refine ⟨Eq.trans ?_ hw.symm, hw⟩
  obtain ⟨k, rfl⟩ := TensorPower.exists_eq_succPNat k
  refine (TensorPowerSucc.setFinrank_central ⊥ k).trans ?_
  rw [TensorPowerSucc.central_bot, finrank_top, TensorPowerSucc.finrank_bot, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one, ← pow_two, ← pow_mul]
  rfl

/-- Central vectors and walks on the principal graphs, for a crossed product by the group with
two elements. Let `N` be a simple ring with trivial centraliser in `M`, and `u` a unit of `M`
outside `N` that normalises `N`, with `M = N + N u`. For `k = 1` and `k = 2` factors, the
dimension of the space of the vectors `t` of `M ⊗_N ⋯ ⊗_N M` with `n t = t n` for all `n` in `N`
is the number of walks of length `2 k` from the base vertex to itself on the principal graph and
on the dual principal graph. These numbers are `1` and `2`. -/
theorem finrank_central_eq_walks_of_normalizing_unit (N : Subalgebra ℂ M)
    (hN : IsSimpleRing N) (u : Mˣ)
    (hu : ∀ n ∈ N, (↑u : M) * n * ↑u⁻¹ ∈ N) (hu' : ∀ n ∈ N, (↑u⁻¹ : M) * n * ↑u ∈ N)
    (hdec : ∀ m : M, ∃ a ∈ N, ∃ b ∈ N, m = a + b * ↑u) (hnot : (↑u : M) ∉ N)
    (hcent : ∀ m : M, (∀ n ∈ N, m * n = n * m) → ∃ c : ℂ, m = c • (1 : M))
    {V : Type v} [Fintype V] [DecidableEq V] {Γ : PointedGraph V}
    (h : IsPrincipalGraph N Γ ∨ IsDualPrincipalGraph N Γ) (k : ℕ+) (hk : k ≤ 2) :
    Set.finrank ℂ {t : TensorPower N k | ∀ n : N,
        ((n : M) ⊗ₜ[ℂ] op (1 : M)) • t = ((1 : M) ⊗ₜ[ℂ] op (n : M)) • t} =
        (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base ∧
      (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base = 2 ^ ((k : ℕ) - 1) := by
  have hnt : Nontrivial M := nontrivial_of_ne (↑u) 0 fun h => hnot (h ▸ N.zero_mem)
  have hiso : (⟨fun v w : Fin 3 => if v.val + w.val = 1 ∨ v.val + w.val = 3 then 1 else 0,
      fun v w => by rw [Nat.add_comm], 0⟩ : PointedGraph (Fin 3)).Isomorphic Γ :=
    h.elim (isPrincipalGraph_of_normalizing_unit N hN u hu hu' hdec hnot hcent).isomorphic
      (isDualPrincipalGraph_of_normalizing_unit N hN u hu hu' hdec hnot hcent).isomorphic
  have hk' : k = 1 ∨ k = 2 := by
    have h1 : (k : ℕ) ≤ 2 := hk
    have h2 := k.pos
    rcases Nat.lt_or_ge (k : ℕ) 2 with h3 | h3
    · exact Or.inl (PNat.eq (show (k : ℕ) = 1 by omega))
    · exact Or.inr (PNat.eq (show (k : ℕ) = 2 by omega))
  rcases hk' with rfl | rfl
  · have hw := (hiso.pow_base 2).trans PointedGraph.pow_line_base.1
    exact ⟨((TensorPowerSucc.setFinrank_central N 0).trans
      (TensorPowerSucc.finrank_central_zero N hcent)).trans hw.symm, hw⟩
  · have hw := (hiso.pow_base 4).trans PointedGraph.pow_line_base.2
    exact ⟨((TensorPowerSucc.setFinrank_central N 1).trans
      (TensorPowerSucc.finrank_central_one_of_unit N hN u hu hu' hdec hnot hcent)).trans hw.symm,
      hw⟩

/-- Central vectors and walks on the principal graphs of a subfactor of index two. Let `Λ` be a
subgroup of index two of a group `G` such that every nontrivial element of `G` has infinitely
many conjugates under `Λ`, and let `N` be the fixed points of the automorphism of the von Neumann
algebra `M` of `G` that changes the sign of the translations by the elements outside `Λ`. For
`k = 1` and `k = 2` factors, the dimension of the space of the vectors `t` of `M ⊗_N ⋯ ⊗_N M`
with `n t = t n` for all `n` in `N` is the number of walks of length `2 k` from the base vertex
to itself on the principal graph and on the dual principal graph, namely `1` and `2`. -/
theorem finrank_central_fixedVN_eq_walks {G : Type*} [Group G] (Λ : Subgroup G)
    (h2 : ∀ a b : G, a ∉ Λ → b ∉ Λ → a * b ∈ Λ) {g : G} (hg : g ∉ Λ) (hne : ∃ g ∈ Λ, g ≠ 1)
    (hICC : ∀ g : G, g ≠ 1 → {k : G | ∃ h ∈ Λ, k = h * g * h⁻¹}.Infinite)
    {V : Type v} [Fintype V] [DecidableEq V] {Γ : PointedGraph V}
    (h : IsPrincipalGraph
          (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G))) Γ ∨
        IsDualPrincipalGraph
          (asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G))) Γ)
    (k : ℕ+) (hk : k ≤ 2) :
    Set.finrank ℂ
        {t : TensorPower
            (asSubalgebra (GroupVonNeumann.fixedVN Λ)
                (GroupVonNeumann.groupVN (⊤ : Subgroup G))) k |
          ∀ n : asSubalgebra (GroupVonNeumann.fixedVN Λ) (GroupVonNeumann.groupVN (⊤ : Subgroup G)),
            ((n : ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra) ⊗ₜ[ℂ]
                op (1 : ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra)) • t =
              ((1 : ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra) ⊗ₜ[ℂ]
                op (n : ↥(GroupVonNeumann.groupVN (⊤ : Subgroup G)).toSubalgebra)) • t} =
        (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base ∧
      (Matrix.of Γ.adj ^ (2 * (k : ℕ))) Γ.base Γ.base = 2 ^ ((k : ℕ) - 1) := by
  obtain ⟨u, h3, h4, h5, h6, h7⟩ := GroupVonNeumann.exists_unit_comap_fixedVN Λ h2 hg hICC
  have hN := GroupVonNeumann.isSimpleRing_comap_fixedVN Λ
    (GroupVonNeumann.isIIOneFactor_fixedVN Λ hne hICC)
  exact finrank_central_eq_walks_of_normalizing_unit _ hN u h3 h4 h5 h6 h7 h k hk

/-- On the hyperfinite subfactor of index two given by the even permutations among the finitary
permutations of `ℕ`: for `k = 1` and `k = 2` factors, the dimension of the space of central
vectors of the tensor power is the number of walks of length `2 k` from the base vertex to itself
on the principal graph and on the dual principal graph, in any presentation of these graphs. -/
theorem finrank_central_fixedVN_evenFinitaryPerm_eq_walks {V : Type v} [Fintype V]
    [DecidableEq V] {Γ : PointedGraph V}
    (h : IsPrincipalGraph
          (asSubalgebra (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
              (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm))) Γ ∨
        IsDualPrincipalGraph
          (asSubalgebra (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
              (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm))) Γ)
    (k : ℕ+) (hk : k ≤ 2) :
    Set.finrank ℂ
        {t : TensorPower
            (asSubalgebra (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
                (GroupVonNeumann.groupVN (⊤ : Subgroup ↥GroupVonNeumann.finitaryPerm))) k |
          ∀ n : asSubalgebra (GroupVonNeumann.fixedVN GroupVonNeumann.evenFinitaryPerm)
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
  finrank_central_fixedVN_eq_walks GroupVonNeumann.evenFinitaryPerm
    (fun _ _ ha hb => GroupVonNeumann.mul_mem_evenFinitaryPerm_of_notMem ha hb)
    (GroupVonNeumann.swap_notMem_evenFinitaryPerm (a := 0) (b := 1) (by decide))
    GroupVonNeumann.exists_mem_evenFinitaryPerm_ne_one
    GroupVonNeumann.infinite_conj_evenFinitaryPerm h k hk

end Subfactor
