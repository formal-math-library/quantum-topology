/-
The sum over the colourings of a link diagram, and the surgery formula of Reshetikhin and Turaev.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.Published3.Tangle.Evaluation
import Canon.Published3.Tangle.LinkingMatrix
import Canon.TensorCat.GaussSum

/-!
# The surgery formula on link diagrams

Let `C` be a modular category over a field `k`, with the twist `θ`.  Every link diagram whose
components are coloured by objects of `C` has a value in `k`.  The surgery formula of Reshetikhin
and Turaev adds these values over all colourings by simple objects, each multiplied by the
dimensions of the colours, and normalises the sum, so that the result depends only on the 3-manifold
obtained from the 3-sphere by surgery along the link with the framing of the plane.

The diagrams are sliced diagrams without ends and without coupons.  Their strands are coloured by
the names `ι` of the components of the link.

## Main definitions

* `Published3.colouringSum`: the weighted sum over all colourings.
* `Published3.reshetikhinTuraevFormula`: the value of the surgery formula.
-/

universe u v w w'

namespace Published3

open CategoryTheory MonoidalCategory

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)
  {ι : Type w} [Fintype ι] {K : Type w'} [IsEmpty K] {bot top : K → List (TangleEnd ι)}

/-- The sum `{L} = ∑_λ (∏_c dim λ(c)) F(L, λ)` over all colourings `λ` of the components of the link
`L`, which is given by a diagram and has the framing of the plane.  A colouring assigns to each
component `c` an isomorphism class `λ(c)` of simple objects, `dim λ(c)` is the quantum dimension of
this class, and `F(L, λ)` is the value of the coloured diagram.

See more: crane-kauffman-yetter-state-sum p.32
See more: muger-subfactors-categories-ii p.50
See more: ohtsuki-problems-invariants p.139
Convention: `ι` are the names of the components, one for each, and colour the strands; `θ` is any automorphism of the identity functor of a braided category with duals, in the second source the twist of a modular category; the sum is `0` when infinitely many colourings contribute. -/
noncomputable def colouringSum (L : SlicedTangle bot top [] []) : k :=
  ∑ᶠ col : ι → TensorCat.SimpleClass C,
    (∏ c, TensorCat.ribbonScalarDim k θ (col c).out) *
      TensorCat.endScalar k (X := 𝟙_ C) (L.evaluation θ (fun c => (col c).out) isEmptyElim)

/-- The **surgery formula of Reshetikhin and Turaev**, `Δ ^ σ * D ^ (-σ - m - 1) * {L}`, for the
link `L` with `m` components given by a diagram, with the framing of the plane.  Here `{L}` is the
sum over all colourings, `σ` is the signature of the linking matrix of `L`, `Δ = ∑_i θ_i⁻¹ (dim i)²`
is a Gauss sum of the modular category, and `D` is a square root of its dimension.

See more: ohtsuki-problems-invariants p.139
See more: muger-subfactors-categories-ii p.50
See more: ohtsuki-problems-invariants p.139
Convention: `ι` are the names of the components; `D` is any scalar, in the second source one with `D ^ 2 = ∑_i (dim i)²`; `θ` is any automorphism of the identity functor of a braided category with duals, there the twist of a modular category; the Gauss sum is `0` when `C` is not pre-modular. -/
noncomputable def reshetikhinTuraevFormula [DecidableEq ι] (D : k)
    (L : SlicedTangle bot top [] []) : k :=
  let σ := (L.linkingMatrix.map (Int.cast : ℤ → ℝ)).signature
  TensorCat.gaussSum k θ (-1) ^ σ * D ^ (-σ - Fintype.card ι - 1) * colouringSum k θ L

end Published3
