import Canon.CraneYetter.InvariantValue

/-!
# Fusion spaces and the 15j symbols of basis vectors

In the state sum of Crane, Kauffman and Yetter for a ribbon fusion category, the triangles of a
triangulation with ordered vertices carry simple objects. An oriented tetrahedron then has a fusion
space, a space of morphisms between the objects on its four faces, and a 4-simplex has a number for
every choice of basis vectors in the fusion spaces of its five tetrahedra, its 15j symbol.

## Main definitions

* `Published2.CraneYetter.fusionSpace k S l τ ε`: the fusion space of a tetrahedron `τ` with the
  orientation `ε`.
* `Published2.CraneYetter.fifteenJ k θ S B l b σ ε`: the 15j symbol of a 4-simplex `σ` with the
  orientation `ε`.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex

universe w v u

namespace Published2.CraneYetter

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {V : Type*} [LinearOrder V] {K : PreAbstractSimplicialComplex V} {I : Type*}

/-- The **fusion space** of a tetrahedron `τ` with vertices `a < b < c < d` whose triangles carry
the labels `l`, for objects `S i` on the labels. For the orientation `ε = 1`, that of the order of
the vertices, it is the space of morphisms from the objects of the triangles `abc` and `acd`, in
this order, to those of `abd` and `bcd`. For the opposite orientation `ε = -1` it is the space of
morphisms in the opposite direction.

See more: barenz-barrett-dichromatic-state-sum p.38
See more: standard textbooks
Convention: the Hom space is `Hom(abc ⊗ acd, abd ⊗ bcd)`, from the two faces of sign `-1` in the boundary of the tetrahedron to those of sign `1`; the first source moves all four objects to one side by duals. -/
noncomputable def fusionSpace (S : I → C) (l : K.OrdTriangle → I) (τ : K.OrdTetrahedron)
    (ε : ℤˣ) : ModuleCat.{v} k :=
  if ε = 1 then ModuleCat.of k (S (l τ.face3) ⊗ S (l τ.face1) ⟶ S (l τ.face2) ⊗ S (l τ.face0))
  else ModuleCat.of k (S (l τ.face2) ⊗ S (l τ.face0) ⟶ S (l τ.face3) ⊗ S (l τ.face1))

variable [BraidedCategory C] [RightRigidCategory C]

/-- The **15j symbol** of a 4-simplex `σ` in the state `(l, b)`, for a ribbon structure `θ`,
objects `S i` on the labels and bases `B l τ` of the fusion spaces of the tetrahedra `τ` with the
orientation of the vertex order. The state labels the triangles and picks a vector of the basis at
every tetrahedron. The symbol is the value of the closed network dual to the boundary of `σ`, with
a strand for each of the ten triangles, coloured by the object of its label, and a coupon for each
of the five tetrahedra. With `ε = 1` the vertex order of `σ` gives its orientation, with `ε = -1`
the opposite one. A coupon carries the basis vector of the state when `σ` induces on the
tetrahedron the orientation of the vertex order, and otherwise the vector of the dual basis for the
trace.

See more: barenz-barrett-dichromatic-state-sum p.38
See more: standard textbooks
Convention: the network and its crossings are those of Crane, Kauffman and Yetter, `123` passing over `034` and `134`, mirrored for `ε = -1`; a dual vector or a scalar that does not exist is `0`, which does not occur in a ribbon fusion category whose simple objects have the scalars as endomorphisms. -/
noncomputable def fifteenJ (θ : 𝟭 C ≅ 𝟭 C) (S : I → C)
    {ι : (K.OrdTriangle → I) → K.OrdTetrahedron → Type*}
    (B : ∀ l τ, Module.Basis (ι l τ) k (CraneYetter.IsInvariantValue.FusionSpace S l τ))
    (l : K.OrdTriangle → I) (b : ∀ τ, ι l τ) (σ : K.OrdFourSimplex) (ε : ℤˣ) : k :=
  CraneYetter.IsInvariantValue.symbol k θ S B l b σ (ε = 1)

end Published2.CraneYetter
