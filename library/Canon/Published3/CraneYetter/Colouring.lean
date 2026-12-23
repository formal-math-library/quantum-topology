import Canon.CraneYetter.FifteenJ

/-!
# Colourings of the Crane–Yetter state sum

The state sum of Crane, Kauffman and Yetter of an ordered triangulation of an oriented 4-manifold
runs over the colourings of its triangles and tetrahedra by simple objects and of its tetrahedra by
vectors of bases of coupling spaces. The amplitudes use these vectors and the dual ones.

## Main definitions

* `Published3.splitting k b i`: the vector dual to a vector of a basis of `X ⟶ S`.
* `Published3.CSBColouring K I ι`: the colourings of an ordered complex.
-/

universe w v u

open CategoryTheory

namespace Published3

/-- The splitting `b̄ᵢ : S ⟶ X` of the vector `bᵢ` of a basis of the morphisms `X ⟶ S` to a simple
object `S`: the vector of the dual basis for the composition pairing, with `bᵢ ∘ b̄ᵢ = id_S` and
`bⱼ ∘ b̄ᵢ = 0` for `j ≠ i`.

Convention: any object `S` is allowed; the value is `0` when the equations do not have exactly one solution, which does not happen for a simple object of a semisimple category.

See more: crane-kauffman-yetter-state-sum p.17 -/
noncomputable def splitting (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] {X S : C} {ι : Type*} (b : Module.Basis ι k (X ⟶ S)) (i : ι) : S ⟶ X :=
  CraneYetter.fifteenJ.splitting k b i

/-- The CSB-colourings of a complex `K` with ordered vertices: a label on every triangle and on
every tetrahedron, and on every tetrahedron `τ` with the vertices `a < b < c < d` a vector of the
basis for the labels of `bcd`, `abd` and `τ` and a vector of the basis for the labels of `acd`,
`abc` and `τ`.

Convention: the labels form any type `I`, in the source the chosen simple objects; a vector of the basis of the morphisms `a ⊗ b ⟶ c` is given by its index, an element of `ι a b c`.

See more: crane-kauffman-yetter-state-sum p.20 -/
abbrev CSBColouring {V : Type*} [LinearOrder V] (K : PreAbstractSimplicialComplex V) (I : Type*)
    (ι : I → I → I → Type*) : Type _ :=
  CraneYetter.Colouring K I ι

end Published3
