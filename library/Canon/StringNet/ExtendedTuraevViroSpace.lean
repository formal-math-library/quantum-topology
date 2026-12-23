import Canon.TuraevViro.Extended.Projector

/-!
# The Turaev–Viro space of an extended surface

An extended surface is a closed oriented surface with embedded discs coloured by objects of the
Drinfeld centre of a spherical fusion category `C`. For a cell decomposition in which the
embedded discs are 2-cells, the Turaev–Viro state sum assigns to the cylinder over the surface
an operator `A` on the state space `H(N)` of the decomposition, the cylinder projector. The
vector space that the extended Turaev–Viro theory assigns to the surface is the image of `A`.

## Main definitions

* `StringNet.extendedTuraevViroSpace`: the Turaev–Viro space `Z_TV(N)` of an extended surface,
  the image of the cylinder projector, as a subspace of the state space.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

/-- The Turaev–Viro state space `Z_TV(N)` of an extended surface `N`, for a spherical fusion
category `C`: the image `Im(A) = {A v : v ∈ H(N)}` of the cylinder projector `A = Z_TV(N × I)`,
the operator that the Turaev–Viro state sum assigns to the cylinder over `N`, a subspace of the
state space `H(N) = H(N, {Y_α})`. The surface with its cell decomposition is the combinatorial
map `M`, with the orientation `o` of its edges and a first side `base.1 f` of every face `f`; a
face `f` with `Y f = some y` is an embedded disc coloured by the object `y` of the Drinfeld
centre, and `r` is the choice of square roots of the dimensions of the simple objects that
enters the state sum.

See more: kirillov-balsam-turaev-viro-extended-tqft p.30
See more: kirillov-balsam-turaev-viro-extended-tqft p.31
Convention: `Y f = none` is an ordinary 2-cell; the square roots `r` of the dimensions are an argument; `k` is the source's standing field, algebraically closed of characteristic zero. -/
noncomputable def extendedTuraevViroSpace (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Y : F → Option (Center C))
    (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}) :
    Submodule k (extendedStateSpace k C M o base Y) :=
  LinearMap.range (TuraevViro.cylinderOperator k M o base Y r)

end StringNet
