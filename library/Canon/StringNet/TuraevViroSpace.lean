import Canon.StringNet.Cylinder

/-!
# The Turaev–Viro space of a cell decomposition

Let `M` be a combinatorial map, the combinatorial form of a cell decomposition of a closed
oriented surface `N`, and let `C` be a spherical fusion category; the ground field is
algebraically closed and has characteristic zero. The Turaev–Viro state sum assigns to the
cylinder `N × [0, 1]` an operator `A_N` on the state space `H(N)` of the decomposition. This
operator is a projector, and the vector space that the Turaev–Viro theory assigns to `N` is its
image.

## Main definitions

* `StringNet.turaevViroSpace`: the Turaev–Viro space `Z_TV(N)`, the image of the state-sum
  operator of the cylinder, as a subspace of the state space.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

/-- The Turaev–Viro vector space `Z_TV(N)` of the surface `N` of the combinatorial map `M`, for
a spherical fusion category `C`: the image `Im(A_N)` of the operator `A_N = Z_TV(N × [0, 1])`
that the state sum assigns to the cylinder over `N`, a subspace of the state space `H(N)` of
`M`. The state space is written with the orientation `o` of the edges and a first side
`base.1 f` of every face `f`, and `r` is the choice of square roots of the dimensions of the
simple objects that enters the state sum, with the root `1` for the unit object and the same
root for dual objects. The operator `A_N` is a projector, and the subspace consists of the
vectors that `A_N` fixes.

See more: kirillov-balsam-turaev-viro-extended-tqft p.18
Convention: the square roots `r`, fixed once in the source with `√d_1 = 1` and `√d_{i*} = √d_i`, are an argument; another such choice moves the subspace by signs on the summands. `o` and `base` are those of `StringNet.stateSpace`; `k` is the source's standing field, algebraically closed of characteristic zero. -/
noncomputable def turaevViroSpace (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSpherical C] [IsFusion k C]
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f})
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      r (SimpleClass.unit k C) = 1 ∧ ∀ i, r (SimpleClass.dual k i) = r i}) :
    Submodule k (stateSpace k C M o base) :=
  LinearMap.range (cylinderStateSum k M o base ⟨r.1, r.2.1, r.2.2.2⟩)

end StringNet
