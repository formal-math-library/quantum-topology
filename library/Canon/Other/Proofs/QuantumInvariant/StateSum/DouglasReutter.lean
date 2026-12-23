import Canon.Other.Proofs.Category.DeloopingTwoCategory
import Canon.Other.Proofs.QuantumInvariant.StateSum.CraneYetter

/-!
# The state sum of Douglas and Reutter for a ribbon category

Viewed through its braiding, a ribbon fusion category `C` is a spherical prefusion 2-category with
one object, whose 1-morphisms are the objects of `C`: composition and product of 1-morphisms are
both the tensor product, `f ∘ g` being `f ⊗ g`, and the interchanger is the braiding. As the unit
of `C` is simple, this delooping is also the unfolded 2-category of `C`.

A state labels the edges by the object of the 2-category and the triangles by simple 1-morphisms
of it. Each tetrahedron carries the space of
2-morphisms between the composites of its two pairs of faces and the space in the other
direction, and the product of the symbols of the 4-simplices is contracted with the copairings of
these spaces.

## Main definitions

* `Canon.StateSum.tenJPos`, `Canon.StateSum.tenJNeg`: the symbols of the two oriented 4-simplices.
* `Canon.StateSum.tenJAction`: the action of the canonical associated state of a state.
* `Canon.ribbonDouglasReutterStateSum`: the state sum.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

namespace StateSum

universe w v u t i

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C]

section Symbol

variable {a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : C}

/-- The 10j symbol of a positively oriented 4-simplex `01234` in the delooping of a ribbon
category: the trace of the endomorphism of `034 ⊗ (023 ⊗ 012)` composed of the associator vectors
of `0123`, `0134` and `1234`, that of `0124` in the other direction, the interchanger of `012` and
`234`, which is their braiding, and that of `0234` in the other direction. A composite `f ∘ g` of
1-morphisms is the object `f ⊗ g`. -/
noncomputable def tenJPos (p0123 : a023 ⊗ a012 ⟶ a013 ⊗ a123)
    (p0134 : a034 ⊗ a013 ⟶ a014 ⊗ a134) (p1234 : a134 ⊗ a123 ⟶ a124 ⊗ a234)
    (m0124 : a014 ⊗ a124 ⟶ a024 ⊗ a012) (m0234 : a024 ⊗ a234 ⟶ a034 ⊗ a023) : k :=
  endScalar k (catTrace (a034 ◁ p0123 ≫ (α_ a034 a013 a123).inv ≫ p0134 ▷ a123 ≫
    (α_ a014 a134 a123).hom ≫ a014 ◁ p1234 ≫ (α_ a014 a124 a234).inv ≫ m0124 ▷ a234 ≫
    (α_ a024 a012 a234).hom ≫ a024 ◁ (β_ a012 a234).hom ≫ (α_ a024 a234 a012).inv ≫
    m0234 ▷ a012 ≫ (α_ a034 a023 a012).hom))

/-- The 10j symbol of a negatively oriented 4-simplex `01234` in the delooping of a ribbon
category: the trace of the composite in the opposite order, each tetrahedron with the vector of
the other direction and the interchanger inverted, so the inverse braiding. -/
noncomputable def tenJNeg (p0234 : a034 ⊗ a023 ⟶ a024 ⊗ a234)
    (p0124 : a024 ⊗ a012 ⟶ a014 ⊗ a124) (m1234 : a124 ⊗ a234 ⟶ a134 ⊗ a123)
    (m0134 : a014 ⊗ a134 ⟶ a034 ⊗ a013) (m0123 : a013 ⊗ a123 ⟶ a023 ⊗ a012) : k :=
  endScalar k (catTrace ((α_ a034 a023 a012).inv ≫ p0234 ▷ a012 ≫ (α_ a024 a234 a012).hom ≫
    a024 ◁ (β_ a012 a234).inv ≫ (α_ a024 a012 a234).inv ≫ p0124 ▷ a234 ≫
    (α_ a014 a124 a234).hom ≫ a014 ◁ m1234 ≫ (α_ a014 a134 a123).inv ≫ m0134 ▷ a123 ≫
    (α_ a034 a013 a123).hom ≫ a034 ◁ m0123))

end Symbol

variable {ι : Type i} (J : ι → C) {V : Type t} [DecidableEq V] [Fintype V]
  (M : OrientedCombinatorialFourManifold V) (Γ : M.Simplex 2 → ι)

/-- The positive associator state space of a tetrahedron `0123`: the 2-morphisms from the
composite of `023` and `012` to that of `013` and `123`. -/
abbrev PosAssociatorSpace (τ : M.Simplex 3) : Type v :=
  J (Γ (τ.triangle 0 2 3 (by decide))) ⊗ J (Γ (τ.triangle 0 1 2 (by decide))) ⟶
    J (Γ (τ.triangle 0 1 3 (by decide))) ⊗ J (Γ (τ.triangle 1 2 3 (by decide)))

/-- The negative associator state space of a tetrahedron `0123`: the 2-morphisms in the other
direction. -/
abbrev NegAssociatorSpace (τ : M.Simplex 3) : Type v :=
  J (Γ (τ.triangle 0 1 3 (by decide))) ⊗ J (Γ (τ.triangle 1 2 3 (by decide))) ⟶
    J (Γ (τ.triangle 0 2 3 (by decide))) ⊗ J (Γ (τ.triangle 0 1 2 (by decide)))

/-- The 10j symbol of one 4-simplex of a state on given associator vectors of the tetrahedra. -/
noncomputable def tenJValue (x : ∀ τ, PosAssociatorSpace J M Γ τ)
    (y : ∀ τ, NegAssociatorSpace J M Γ τ) (μ : M.Simplex 4) : k :=
  if M.sign μ = 1 then
    tenJPos k
      (a012 := J (Γ (μ.triangle 0 1 2 (by decide)))) (a013 := J (Γ (μ.triangle 0 1 3 (by decide))))
      (a014 := J (Γ (μ.triangle 0 1 4 (by decide)))) (a023 := J (Γ (μ.triangle 0 2 3 (by decide))))
      (a024 := J (Γ (μ.triangle 0 2 4 (by decide)))) (a034 := J (Γ (μ.triangle 0 3 4 (by decide))))
      (a123 := J (Γ (μ.triangle 1 2 3 (by decide)))) (a124 := J (Γ (μ.triangle 1 2 4 (by decide))))
      (a134 := J (Γ (μ.triangle 1 3 4 (by decide)))) (a234 := J (Γ (μ.triangle 2 3 4 (by decide))))
      (x (μ.face 4)) (x (μ.face 2)) (x (μ.face 0)) (y (μ.face 3)) (y (μ.face 1))
  else
    tenJNeg k
      (a012 := J (Γ (μ.triangle 0 1 2 (by decide)))) (a013 := J (Γ (μ.triangle 0 1 3 (by decide))))
      (a014 := J (Γ (μ.triangle 0 1 4 (by decide)))) (a023 := J (Γ (μ.triangle 0 2 3 (by decide))))
      (a024 := J (Γ (μ.triangle 0 2 4 (by decide)))) (a034 := J (Γ (μ.triangle 0 3 4 (by decide))))
      (a123 := J (Γ (μ.triangle 1 2 3 (by decide)))) (a124 := J (Γ (μ.triangle 1 2 4 (by decide))))
      (a134 := J (Γ (μ.triangle 1 3 4 (by decide)))) (a234 := J (Γ (μ.triangle 2 3 4 (by decide))))
      (x (μ.face 1)) (x (μ.face 3)) (y (μ.face 0)) (y (μ.face 2)) (y (μ.face 4))

/-- The 10j action of the canonical associated state of a state: the product of the symbols of
all 4-simplices, contracted at each tetrahedron with the copairing of its two associator spaces
under the trace pairing. A state of the delooping is given by the labels of the triangles, all
edges carrying the one object; the copairing is a sum over a basis and its dual basis. -/
noncomputable def tenJAction : k :=
  pairingContraction
    (fun τ : M.Simplex 3 =>
      homTracePairing k
        (J (Γ (τ.triangle 0 2 3 (by decide))) ⊗ J (Γ (τ.triangle 0 1 2 (by decide))))
        (J (Γ (τ.triangle 0 1 3 (by decide))) ⊗ J (Γ (τ.triangle 1 2 3 (by decide)))))
    (fun _ => homTracePairing_flip_bijective k _ _)
    (fun x y => ∏ μ, tenJValue k J M Γ x y μ)

variable [Fintype ι]

open Classical in
/-- The normalisation of a state: at each vertex the inverse dimension of the 2-category, which
is the sum over its one component of the inverse dimension of the endomorphism category; at each
edge the inverse of the product of the dimension of the object, that of its endomorphism category
and the number of objects in its component; at each triangle the dimension of the label. -/
noncomputable def stateFactor (E : M.Simplex 1 → Unit) : k :=
  letI := deloopingTwoCategory C
  (∏ _v : M.Simplex 0, ((familyDimension k J)⁻¹)⁻¹) *
    (∏ e : M.Simplex 1, (qdim k (C := C) (𝟙 (E e)) * familyDimension k J *
      Fintype.card Unit)⁻¹) *
    ∏ σ, qdim k (J (Γ σ))

open Classical in
/-- The state sum in given representatives of the simple objects: over all states, the
normalisation times the action. -/
noncomputable def douglasReutterSum : k :=
  ∑ E : M.Simplex 1 → Unit, ∑ Γ : M.Simplex 2 → ι,
    stateFactor k J M Γ E * tenJAction k J M Γ

end StateSum

section Invariant

universe w v u t i

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  {V : Type t} [DecidableEq V] [Fintype V] {ι : Type i} [Fintype ι]

open StateSum in
/-- The Crane–Yetter–Kauffman case of the Douglas–Reutter invariant: the state sum of the unfolded
spherical prefusion 2-category of a ribbon fusion category, which, the unit being simple, is the
delooping `deloopingTwoCategory C` with the monoidal structure of the braiding and the spherical
structure of the ribbon. It is taken on an ordered oriented combinatorial 4-manifold, with the
simplicial skeleton given by the object and representatives `J` of its simple 1-morphisms. It sums
over the skeletal states the inverse dimension of the 2-category at the vertices, the inverse
dimensions at the edges, the dimensions of the labels of the triangles and the 10j action
`StateSum.tenJAction` of the associated state.


-/
@[nolint unusedArguments]
noncomputable def ribbonDouglasReutterStateSum [CharZero k] [DecidableEq ι]
    (J : letI := deloopingTwoCategory C; ι → (() ⟶ ()))
    (_hJ : IsCompleteSimpleFamily k (C := C) J) (M : OrientedCombinatorialFourManifold V) : k :=
  haveI := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  douglasReutterSum (C := C) k J M

end Invariant

end Canon
