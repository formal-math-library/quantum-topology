import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Closed
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected


noncomputable section

open JacobiDiagram (HalfEdge)

abbrev LabeledJacobiDiagram (X : TangleSkeleton) (H : Type*) [AddCommGroup H] : Type _ :=
  JacobiDiagram X H

abbrev UniTrivalentSpace (R : Type*) [CommRing R] : Type _ :=
  JacobiSpace R (.twist 0) Unit

namespace UniTrivalentSpace

variable (R : Type*) [CommRing R]

def mk (D : JacobiDiagram (.twist 0) Unit) : UniTrivalentSpace R :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- The space `B_conn^(d)` of connected open diagrams of degree `d`: the span, modulo AS and IHX, of
the connected uni-trivalent graphs with `2d` vertices of which at least one is univalent.

Closed graphs are not among the generators. The theta graph, which is connected, of degree `1` and
without univalent vertex, has a nonzero class in `UniTrivalentSpace ℚ`, but this class is not in
`connectedPart ℚ 1`: with it `B_conn^(1)` would not be isomorphic to the one-dimensional space of
connected diagrams of degree `1` on the circle.

See more: ohtsuki-problems-invariants p.33
Convention: the source calls the generators connected uni-trivalent graphs, and we read each as having a univalent vertex, since without one the isomorphism with the connected diagrams on the circle, as we formalise it, fails; `R` is any commutative ring, in the source `ℚ`. -/
def connectedPart (d : ℕ) : Submodule R (UniTrivalentSpace R) :=
  Submodule.span R (mk R '' {D | D.HasOneComponent ∧ D.IsBoundaryConnected ∧ D.degree = d})

/-- The subspace `B_conn^(d,u)` of `B_conn^(d)` spanned by the connected uni-trivalent graphs of
degree `d` with `u` univalent vertices, and hence `2d - u` trivalent ones. It is zero for `u = 0`,
as the generators of `B_conn^(d)` have a univalent vertex.

See more: ohtsuki-problems-invariants p.34 -/
def connectedLegPart (d u : ℕ) : Submodule R (UniTrivalentSpace R) :=
  Submodule.span R
    (mk R '' {D | D.HasOneComponent ∧ D.IsBoundaryConnected ∧ D.degree = d ∧ D.legs.card = u})

def connectedLegDim (d u : ℕ) : ℕ :=
  Module.finrank ℚ (connectedLegPart ℚ d u)

end UniTrivalentSpace

def cubeTriangulation (m : ℕ) : AbstractSimplicialComplex (Finset (Fin m)) where
  faces := {c | c.Nonempty ∧ ∀ S ∈ c, ∀ T ∈ c, S ⊆ T ∨ T ⊆ S}
  isRelLowerSet_faces := fun _ ⟨hne, hc⟩ =>
    ⟨hne, fun _ hdc hdne => ⟨hdne, fun S hS T hT => hc S (hdc hS) T (hdc hT)⟩⟩
  singleton_mem S := ⟨Finset.singleton_nonempty S, fun T hT U hU => by
    rw [Finset.mem_singleton.1 hT, Finset.mem_singleton.1 hU]; exact Or.inl subset_rfl⟩

def cubeVertex {m : ℕ} {E : Type*} [AddCommMonoid E] (v : Fin m → E) (S : Finset (Fin m)) : E :=
  ∑ i ∈ S, v i

def cubeFaces (m k : ℕ) : Finset (Finset (Finset (Fin m))) :=
  Finset.univ.filter fun c => c.Nonempty ∧ (∀ S ∈ c, ∀ T ∈ c, S ⊆ T ∨ T ⊆ S) ∧ c.card = k + 1

def cubeBoundary (m : ℕ) : PreAbstractSimplicialComplex (Finset (Fin m)) where
  faces := {c | c ∈ (cubeTriangulation m).faces ∧ ∃ i, (∀ S ∈ c, i ∉ S) ∨ ∀ S ∈ c, i ∈ S}
  isRelLowerSet_faces := fun _ ⟨hc, i, hi⟩ =>
    ⟨hc.1, fun _ hdc hdne => ⟨(cubeTriangulation m).isRelLowerSet_faces hc |>.2 hdc hdne, i,
      hi.imp (fun h S hS => h S (hdc hS)) (fun h S hS => h S (hdc hS))⟩⟩

abbrev cubeChainGroup (R : Type*) [Semiring R] (m k : ℕ) : Type _ :=
  ↥(cubeFaces m k) →₀ R

def cubeBoundaryChains (R : Type*) [Semiring R] (m k : ℕ) : Submodule R (cubeChainGroup R m k) :=
  Finsupp.supported R R {c | c.1 ∈ (cubeBoundary m).faces}

namespace ConnectedGraphComplex

abbrev Chord (a : ℕ) : Type := {e : Sym2 (Fin a) // ¬ e.IsDiag}

def graph {a : ℕ} (x : Chord a → ℝ) : SimpleGraph (Fin a) :=
  SimpleGraph.fromEdgeSet {e | ∃ h : ¬ e.IsDiag, x ⟨e, h⟩ ≠ 0}

def IsCollapsed {a : ℕ} : stdSimplex ℝ (Chord a) ⊕ Unit → Prop
  | .inl x => ¬ (graph x.1).Connected
  | .inr _ => True

def setoid (a : ℕ) : Setoid (stdSimplex ℝ (Chord a) ⊕ Unit) where
  r x y := x = y ∨ IsCollapsed x ∧ IsCollapsed y
  iseqv := ⟨fun _ => .inl rfl, fun h => h.imp Eq.symm And.symm, fun h h' => by
    rcases h with rfl | h
    · exact h'
    · rcases h' with rfl | h'
      · exact .inr h
      · exact .inr ⟨h.1, h'.2⟩⟩

end ConnectedGraphComplex

def ConnectedGraphComplex (a : ℕ) : Type :=
  Quotient (ConnectedGraphComplex.setoid a)

namespace ConnectedGraphComplex

instance instTopologicalSpace (a : ℕ) : TopologicalSpace (ConnectedGraphComplex a) :=
  inferInstanceAs (TopologicalSpace (Quotient (setoid a)))

def mk {a : ℕ} (x : stdSimplex ℝ (Chord a)) : ConnectedGraphComplex a :=
  Quotient.mk (setoid a) (.inl x)

def basepoint (a : ℕ) : ConnectedGraphComplex a :=
  Quotient.mk (setoid a) (.inr ())

end ConnectedGraphComplex
