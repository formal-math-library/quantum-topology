import Canon.StringNet.Cylinder

/-!
# The cylinder projector of a combinatorial surface

Let `N` be a combinatorial surface: a closed oriented surface with a cell decomposition,
recorded as a combinatorial map. For a spherical fusion category over an algebraically closed
field of characteristic zero the Turaev–Viro state sum of the cylinder `N × I`, read as a
cobordism from `N` to `N`, is an operator `A_N` on the state space `H(N)`. It is a projector,
and its image is the Turaev–Viro space of the surface.

## Main definitions

* `StringNet.cylinderProjector`: the operator `A_N = Z_TV(N × I)` on the state space of a
  combinatorial map.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

/-- The cylinder operator `A_N = Z_TV(N × I)` of a combinatorial surface `N`, for a spherical
fusion category `C` over an algebraically closed field `k` of characteristic zero: the linear
map from the state space `H(N)` to itself that the Turaev–Viro state sum assigns to the
cylinder `N × I`, a cobordism from `N` to `N`. The surface with its cell decomposition is the
combinatorial map `M`; its state space is written with the orientation `o` of the edges and a
first side `base.1 f` of every face `f`. The state sum is taken with the fixed square roots `r`
of the dimensions of the simple objects: the square root of the dimension of the unit object is
`1`, and a simple object and its dual have the same square root. The cylinder has the product
decomposition, whose restriction to each end is the decomposition `M`. The operator is a
projector. It is the state sum `StringNet.cylinderStateSum` of the cylinder, taken under the
standing hypotheses of the source: a spherical category, characteristic zero and the
normalised square roots.

See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: the cylinder has the product decomposition, a prism over every 2-cell; by Theorem 4.4 (2) of the source the operator does not depend on that choice. The source's fixed square roots of the dimensions are the argument `r`; `k` is its standing field, algebraically closed of characteristic zero. -/
noncomputable def cylinderProjector (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    stateSpace k C M o base →ₗ[k] stateSpace k C M o base :=
  cylinderStateSum k M o base ⟨r.1, r.2.1, r.2.2.2⟩

end StringNet
