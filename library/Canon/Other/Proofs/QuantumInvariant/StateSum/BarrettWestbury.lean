import Canon.Other.Proofs.Category.QuantumDimension
import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Canon.Other.Proofs.QuantumInvariant.StateSum.Tetrahedron

/-!
# The state sum of Barrett and Westbury

The simplicial invariant of a labelled oriented singular 3-manifold and the weighted sum of these
invariants over all labellings.
-/

open CategoryTheory MonoidalCategory

namespace Canon

namespace StateSum

universe w v u t

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategory C]

variable {V : Type t} [DecidableEq V] [Fintype V] (M : OrientedSingularManifold V)
  (l : M.Simplex 1 → C)

/-- The state space of a labelled triangle, labelled on the edge opposite each vertex. -/
abbrev faceSpace (s : M.Simplex 2) : Type v :=
  triangleSpace (l (s.edge 1 2 (by decide))) (l (s.edge 0 2 (by decide)))
    (l (s.edge 0 1 (by decide)))

/-- The dual state space of a labelled triangle. -/
abbrev dualFaceSpace (s : M.Simplex 2) : Type v :=
  dualTriangleSpace (l (s.edge 1 2 (by decide))) (l (s.edge 0 2 (by decide)))
    (l (s.edge 0 1 (by decide)))

variable [IsFiniteSemisimpleSpherical k C]

/-- The value of the functional of an oriented labelled tetrahedron on a choice of states and
dual states of the triangles: faces with induced sign `-` take the states, faces with sign `+`
the dual states. -/
noncomputable def tetrahedronValue (x : ∀ s, faceSpace M l s) (y : ∀ s, dualFaceSpace M l s)
    (τ : M.Simplex 3) : k :=
  if M.sign τ = 1 then
    tetrahedronPos k (a := l (τ.edge 0 1 (by decide))) (b := l (τ.edge 0 2 (by decide)))
      (c := l (τ.edge 1 2 (by decide))) (d := l (τ.edge 2 3 (by decide)))
      (e := l (τ.edge 1 3 (by decide))) (f := l (τ.edge 0 3 (by decide)))
      (x (τ.face 1)) (x (τ.face 3)) (y (τ.face 0)) (y (τ.face 2))
  else
    tetrahedronNeg k (a := l (τ.edge 0 1 (by decide))) (b := l (τ.edge 0 2 (by decide)))
      (c := l (τ.edge 1 2 (by decide))) (d := l (τ.edge 2 3 (by decide)))
      (e := l (τ.edge 1 3 (by decide))) (f := l (τ.edge 0 3 (by decide)))
      (x (τ.face 0)) (x (τ.face 2)) (y (τ.face 1)) (y (τ.face 3))

/-- The simplicial invariant `Z(M, l)` of a labelled oriented singular 3-manifold: the tensor
product of the functionals of its tetrahedra, contracted over the triangles by the trace
pairings.

-/
noncomputable def simplicialInvariant : k :=
  pairingContraction (fun s : M.Simplex 2 =>
      homTracePairing k (l (s.edge 0 2 (by decide)))
        (l (s.edge 1 2 (by decide)) ⊗ l (s.edge 0 1 (by decide))))
    (fun _ => homTracePairing_flip_bijective k _ _)
    (fun x y => ∏ τ, tetrahedronValue k M l x y τ)

variable {ι : Type*} [Fintype ι]

/-- The sum of the squares of the dimensions of a family of objects. -/
noncomputable def familyDimension (J : ι → C) : k :=
  ∑ i, qdim k (J i) ^ 2

variable [DecidableEq ι]

/-- The dimension `K` of a finite semisimple spherical category: the sum of the squares of the
dimensions of the simple objects, one from each isomorphism class.

-/
@[nolint unusedArguments]
noncomputable def categoryDimension (J : ι → C) (_hJ : IsCompleteSimpleFamily k J) : k :=
  familyDimension k J

open Classical in
/-- The state sum of Barrett and Westbury of an oriented singular 3-manifold: `K⁻ᵛ` times the sum,
over all labellings of the edges by simple objects, one from each isomorphism class, of the
simplicial invariant times the product of the dimensions of the labels, where `v` is the number of
vertices, that is of 0-simplices.


-/
noncomputable def stateSum (J : ι → C) (hJ : IsCompleteSimpleFamily k J) : k :=
  (categoryDimension k J hJ)⁻¹ ^ Fintype.card (M.Simplex 0) *
    ∑ j : M.Simplex 1 → ι, simplicialInvariant k M (fun e => J (j e)) *
      ∏ e, qdim k (J (j e))

end StateSum

end Canon
