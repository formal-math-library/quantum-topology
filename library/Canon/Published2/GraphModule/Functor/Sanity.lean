/-
Tests for the endofunctor of a graph.
-/
import Canon.Lemmas.Links2.GraphModule
import Canon.Published2.GraphModule.Functor
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Combinatorics.Graph.Simple
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Tests for the endofunctor of a graph

* On dimensions of vector spaces the endofunctor acts by the adjacency matrix of the graph.
* Every symmetric matrix of natural numbers is the matrix of such an endofunctor, with loops on the
  diagonal. Example: a tadpole.
* For a simple graph the endofunctor sums over the neighbours of a vertex.
* Examples: a graph without edges, one vertex with one loop.
-/

namespace Published2.GraphModule.FunctorSanity

open CategoryTheory Limits
open scoped Graph

universe w v u

section Dimensions

variable {I E : Type} (G : Graph I E) [∀ i, Finite (Σ j, Edges G i j)]

/-- Property. The endofunctor acts on dimensions by the adjacency matrix: the dimension of the new
space at the vertex `i` is the sum over all vertices `j` of the number of edges between `i` and `j`
times the dimension at `j`. -/
theorem finrank_graphFunctor (k : Type) [Field k] (x : Discrete V(G) ⥤ ModuleCat.{0} k)
    [∀ i, Module.Finite k (x.obj i)] (i : V(G)) :
    Module.finrank k (((graphFunctor G).obj x).obj ⟨i⟩) =
      ∑ᶠ j : V(G), Nat.card {e // G.IsLink e i j} * Module.finrank k (x.obj ⟨j⟩) := by
  have := Fintype.ofFinite (Σ j, Edges G i j)
  have hE (j : V(G)) : Finite (Edges G i j) := .of_injective (Sigma.mk j) sigma_mk_injective
  have (j : V(G)) := Fintype.ofFinite (Edges G i j)
  refine (ModuleCat.biproductIsoPi fun s : Σ j, Edges G i j =>
    x.obj ⟨s.1⟩).toLinearEquiv.finrank_eq.trans ?_
  refine (Module.finrank_pi_fintype k).trans ?_
  rw [sum_sigma_eq_finsum fun j (_ : Edges G i j) => Module.finrank k (x.obj ⟨j⟩)]
  simp

/-- Property. The same for the object of the monoidal category of linear endofunctors. -/
theorem finrank_graphEndo (k : Type) [Field k] (x : Discrete V(G) ⥤ ModuleCat.{0} k)
    [∀ i, Module.Finite k (x.obj i)] (i : V(G)) :
    Module.finrank k (((graphEndo G k (ModuleCat.{0} k)).obj.obj x).obj ⟨i⟩) =
      ∑ᶠ j : V(G), Nat.card {e // G.IsLink e i j} * Module.finrank k (x.obj ⟨j⟩) :=
  finrank_graphFunctor G k x i

end Dimensions

/-- Example. Every symmetric matrix `A` of natural numbers is the matrix of the endofunctor of a
graph. Its entries on the diagonal are the numbers of loops. -/
theorem exists_graph_of_isSymm {I : Type} [Finite I] {A : Matrix I I ℕ} (hA : A.IsSymm) :
    ∃ (G : Graph I (Sym2 I × ℕ)) (_ : ∀ i, Finite (Σ j, Edges G i j)) (e : I ≃ V(G)),
      ∀ (x : Discrete V(G) ⥤ ModuleCat.{0} ℚ) [∀ i, Module.Finite ℚ (x.obj i)] (i : I),
        Module.finrank ℚ (((graphFunctor G).obj x).obj ⟨e i⟩) =
          ∑ᶠ j, A i j * Module.finrank ℚ (x.obj ⟨e j⟩) := by
  let G : Graph I (Sym2 I × ℕ) :=
    { vertexSet := Set.univ
      IsLink e i j := e.1 = s(i, j) ∧ e.2 < A i j
      isLink_symm e _ := ⟨fun i j h => ⟨h.1.trans Sym2.eq_swap, by rw [← hA.apply]; exact h.2⟩⟩
      eq_or_eq_of_isLink_of_isLink e i j l m h h' := by
        have := h.1.symm.trans h'.1
        grind
      left_mem_of_isLink _ _ _ _ := Set.mem_univ _ }
  let f (i j : V(G)) : Edges G i j ≃ Fin (A i j) :=
    { toFun e := ⟨e.1.2, e.2.2⟩
      invFun m := ⟨(s(i.1, j.1), m), rfl, m.2⟩
      left_inv e := Subtype.ext (Prod.ext e.2.1.symm rfl) }
  have (i j : V(G)) : Finite (Edges G i j) := .of_equiv _ (f i j).symm
  refine ⟨G, fun i => inferInstance, (Equiv.Set.univ I).symm, fun x _ i => ?_⟩
  rw [finrank_graphFunctor, ← finsum_comp_equiv (Equiv.Set.univ I).symm]
  exact finsum_congr fun j => by rw [Nat.card_congr (f _ _), Nat.card_fin]; rfl

/-- Example. The tadpole with two vertices has an edge between them and a loop at the second one.
Its endofunctor sends spaces of the dimensions `a` and `b` to spaces of the dimensions `b` and
`a + b`. -/
theorem exists_tadpole : ∃ (G : Graph Bool Bool) (_ : ∀ i, Finite (Σ j, Edges G i j)) (p q : V(G)),
    ∀ (x : Discrete V(G) ⥤ ModuleCat.{0} ℚ) [∀ i, Module.Finite ℚ (x.obj i)],
      Module.finrank ℚ (((graphFunctor G).obj x).obj ⟨p⟩) = Module.finrank ℚ (x.obj ⟨q⟩) ∧
      Module.finrank ℚ (((graphFunctor G).obj x).obj ⟨q⟩) =
        Module.finrank ℚ (x.obj ⟨p⟩) + Module.finrank ℚ (x.obj ⟨q⟩) := by
  let G : Graph Bool Bool :=
    { vertexSet := Set.univ
      IsLink e i j := s(i, j) = s(e, true)
      isLink_symm e _ := ⟨fun i j h => Sym2.eq_swap.trans h⟩
      eq_or_eq_of_isLink_of_isLink e i j l m h h' := by
        have := h.trans h'.symm
        grind
      left_mem_of_isLink _ _ _ _ := Set.mem_univ _ }
  let p (i : Bool) : V(G) := ⟨i, trivial⟩
  have h (i j : Bool) : Nat.card (Edges G (p i) (p j)) = (i || j).toNat := by
    change Nat.card {e // s(i, j) = s(e, true)} = _
    rw [Nat.card_eq_fintype_card]
    revert i j
    decide
  refine ⟨G, fun i => inferInstance, p false, p true, fun x _ => ?_⟩
  have hx (i : Bool) : Module.finrank ℚ (((graphFunctor G).obj x).obj ⟨p i⟩) =
      i.toNat * Module.finrank ℚ (x.obj ⟨p false⟩) + Module.finrank ℚ (x.obj ⟨p true⟩) := by
    rw [finrank_graphFunctor, ← finsum_comp_equiv (Equiv.Set.univ Bool).symm,
      finsum_eq_sum_of_fintype, Fintype.sum_bool, add_comm]
    refine (congrArg₂ (· * _ + · * _) (h i false) (h i true)).trans ?_
    rw [Bool.or_false, Bool.or_true, Bool.toNat_true, one_mul]
    rfl
  exact ⟨(hx false).trans (by simp), (hx true).trans (by simp)⟩

section General

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C]

/-- Example. A graph without edges sends every family to a family of zero objects. -/
theorem isZero_graphFunctor_noEdge {I E : Type} {V : Set I} (x : Discrete V(Graph.noEdge V E) ⥤ C)
    (i : V(Graph.noEdge V E)) [∀ i, Finite (Σ j, Edges (Graph.noEdge V E) i j)] :
    IsZero (((graphFunctor (Graph.noEdge V E)).obj x).obj ⟨i⟩) :=
  (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext
    (f := fun s : Σ j, Edges (Graph.noEdge V E) i j => x.obj ⟨s.1⟩) _ _ fun s => s.2.2.elim)

/-- Example. The graph with one vertex and one loop leaves every family as it is. -/
theorem nonempty_iso_graphFunctor_bouquet
    [∀ i, Finite (Σ j, Edges (Graph.bouquet () {()}) i j)] :
    Nonempty (graphFunctor (C := C) (Graph.bouquet () {()}) ≅ 𝟭 _) := by
  let G : Graph Unit Unit := Graph.bouquet () {()}
  let u (i : V(G)) : Unique (Σ j, Edges G i j) :=
    { default := ⟨i, (), by simp [G]⟩
      uniq := fun s => Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext rfl)) }
  let e (x : Discrete V(G) ⥤ C) (i : V(G)) :
      (⨁ fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) ≅ x.obj ⟨i⟩ :=
    { hom := biproduct.π (fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) default
      inv := biproduct.ι (fun s : Σ j, Edges G i j => x.obj ⟨s.1⟩) default
      hom_inv_id := biproduct.hom_ext' _ _ fun s => by
        obtain rfl := (u i).uniq s
        rw [biproduct.ι_π_self_assoc, Category.comp_id]
      inv_hom_id := biproduct.ι_π_self _ _ }
  exact ⟨NatIso.ofComponents (fun x => Discrete.natIso fun i => e x i.as) fun {x y} f => by
    ext ⟨i⟩
    exact biproduct.map_π (g := fun s : Σ j, Edges G i j => y.obj ⟨s.1⟩) (fun s => f.app ⟨s.1⟩) _⟩

/-- Property. For a simple graph the endofunctor sums over the neighbours of a vertex. -/
theorem nonempty_iso_graphFunctor_ofSimpleGraph {I : Type} (G : SimpleGraph I)
    [∀ i, Finite (Σ j, Edges (Graph.ofSimpleGraph G) i j)] [∀ i, Finite {j // G.Adj i j}]
    (x : Discrete V(Graph.ofSimpleGraph G) ⥤ C) (i : I) :
    Nonempty (((graphFunctor (Graph.ofSimpleGraph G)).obj x).obj ⟨⟨i, trivial⟩⟩ ≅
      ⨁ fun j : {j // G.Adj i j} => x.obj ⟨⟨j, trivial⟩⟩) := by
  let e : (Σ j, Edges (Graph.ofSimpleGraph G) ⟨i, trivial⟩ j) ≃ {j // G.Adj i j} :=
    { toFun s := ⟨s.1, by simpa [s.2.2.1] using s.2.2.2⟩
      invFun j := ⟨⟨j, trivial⟩, s(i, j), rfl, j.2⟩
      left_inv s := Sigma.ext rfl (heq_of_eq (Subtype.ext s.2.2.1.symm)) }
  exact ⟨biproduct.whiskerEquiv (g := fun j : {j // G.Adj i j} => x.obj ⟨⟨j, trivial⟩⟩) e
    fun _ => Iso.refl _⟩

/-- Link. The object of the category of linear endofunctors is the endofunctor of the graph. -/
theorem graphEndo_obj {I E : Type} (G : Graph I E) [∀ i, Finite (Σ j, Edges G i j)] (k : Type w)
    [CommRing k] [Linear k C] : (graphEndo G k C).obj = graphFunctor G :=
  rfl

end General

end Published2.GraphModule.FunctorSanity
