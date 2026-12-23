import Canon.TensorCat.Modular

/-!
# Modular tensor categories

A pre-modular category, a braided fusion category with a ribbon structure, is a modular tensor
category when its S-matrix is invertible.  The S-matrix `TensorCat.sMatrix k θ` is indexed by
the isomorphism classes of simple objects and has the entries
`s_{X,Y} = Tr(c_{Y,X} ∘ c_{X,Y})`; pre-modular categories are those of
`TensorCat.IsPremodular k θ`.

## Main definition

* `TensorCat.IsModularTensorCategory k θ`: the braided category `C` with the twist `θ` is a
  modular tensor category over `k`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

open Classical in
/-- A braided monoidal `k`-linear category `C` with duals and an automorphism `θ` of the
identity functor is a modular tensor category when it is pre-modular, that is, `C` is a fusion
category over `k` and `θ` is a ribbon structure, and its S-matrix `S = (s_{X,Y})`, with
`s_{X,Y} = Tr(c_{Y,X} ∘ c_{X,Y})` for `X`, `Y` running over the isomorphism classes of simple
objects, is invertible: the classes are finitely many and `S` is a unit of the ring of square
matrices over `k` indexed by them.

Convention: the field `k` is arbitrary; the source takes it algebraically closed of characteristic zero.

See more: egno-tensor-categories p.241
See more: dgno-braided-fusion-i p.15
See more: egno-tensor-categories p.241 -/
def IsModularTensorCategory (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
    (θ : 𝟭 C ≅ 𝟭 C) : Prop :=
  IsPremodular k θ ∧ ∃ _ : Fintype (SimpleClass C), IsUnit (sMatrix k θ)

end TensorCat
