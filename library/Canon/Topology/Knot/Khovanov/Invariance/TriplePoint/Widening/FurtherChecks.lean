import Canon.Topology.Knot.Khovanov.Invariance.TriplePoint

namespace CategoryTheory.CommCube

open MonoidalCategory

universe u v w

variable {S : Type u} [Category.{w} S] [MonoidalCategory S] {I : Type v}

/-- The value of the internal tensor product `V ⊗ W` at `T ⊂ I` is `V(T) ⊗ W(T)`.
Source (as `tensor` cites): Khovanov, A functor-valued invariant of tangles,
§3.3, unnumbered.
Catalogue: qt-def-internal-and-external-tensor-products-of-cubes. -/
theorem tensor_obj (V W : CommCube I S) (T : Finset I) :
    (tensor V W).obj T = V.obj T ⊗ W.obj T :=
  rfl

/-- The map of the internal tensor product `V ⊗ W` along `A ⊂ B` is the tensor product of the maps
of `V` and of `W` along `A ⊂ B`.
Source (as `tensor` cites): Khovanov, A functor-valued invariant of tangles,
§3.3, unnumbered.
Catalogue: qt-def-internal-and-external-tensor-products-of-cubes. -/
theorem tensor_map (V W : CommCube I S) {A B : Finset I} (f : A ⟶ B) :
    (tensor V W).map f = V.map f ⊗ₘ W.map f :=
  rfl

end CategoryTheory.CommCube
